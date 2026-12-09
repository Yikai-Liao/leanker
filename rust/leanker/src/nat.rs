// SPDX-License-Identifier: BSD-2-Clause

//! Arbitrary-precision natural number literals (`NatLit`) matching Lean 4's
//! kernel `Nat` semantics with zero external bignum crate dependencies.

use std::cmp::Ordering;
use std::sync::Arc;

const MAX_ALLOC_BITS: u64 = 1 << 26; // 1 MiB bit cap prevents shift/pow DoS while keeping semantics sound

/// Compact small-optimized natural number (`u64` inline, base-$2^{32}$ limbs on overflow).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NatLit {
    /// Fits in 64 bits (`99.99%` of kernel literals).
    Small(u64),
    /// Canonical little-endian base-$2^{32}$ limbs with `limbs.len() >= 3` and `last != 0`.
    Big(Arc<[u32]>),
}

impl NatLit {
    /// Constant `0`.
    pub const ZERO: Self = Self::Small(0);
    /// Constant `1`.
    pub const ONE: Self = Self::Small(1);

    /// Parses a base-10 ASCII digit string into a [`NatLit`].
    pub fn from_decimal_str(s: &str) -> Option<Self> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        if let Ok(v) = s.parse::<u64>() {
            return Some(Self::Small(v));
        }
        let mut limbs: Vec<u32> = Vec::new();
        for b in s.bytes() {
            let digit = (b - b'0') as u64;
            let mut carry = digit;
            for limb in &mut limbs {
                let prod = (*limb as u64) * 10 + carry;
                *limb = prod as u32;
                carry = prod >> 32;
            }
            if carry != 0 {
                limbs.push(carry as u32);
            }
        }
        Some(Self::from_limbs(limbs))
    }

    fn from_limbs(mut limbs: Vec<u32>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        match limbs.len() {
            0 => Self::Small(0),
            1 => Self::Small(limbs[0] as u64),
            2 => Self::Small((limbs[0] as u64) | ((limbs[1] as u64) << 32)),
            _ => Self::Big(limbs.into()),
        }
    }

    fn to_limbs(&self) -> Vec<u32> {
        match self {
            Self::Small(0) => Vec::new(),
            Self::Small(v) => {
                let lo = *v as u32;
                let hi = (*v >> 32) as u32;
                if hi == 0 { vec![lo] } else { vec![lo, hi] }
            }
            Self::Big(limbs) => limbs.to_vec(),
        }
    }

    /// Returns `true` if equal to `0`.
    #[inline(always)]
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    /// Converts to `u64` if `<= u64::MAX`.
    #[inline(always)]
    pub fn as_u64(&self) -> Option<u64> {
        match self {
            Self::Small(v) => Some(*v),
            Self::Big(_) => None,
        }
    }

    fn bit_len(&self) -> u64 {
        match self {
            Self::Small(0) => 0,
            Self::Small(v) => 64 - v.leading_zeros() as u64,
            Self::Big(limbs) => {
                let top = *limbs.last().unwrap_or(&0);
                ((limbs.len() - 1) as u64) * 32 + (32 - top.leading_zeros() as u64)
            }
        }
    }

    /// Exact total ordering on $\mathbb{N}$.
    pub fn cmp_nat(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a.cmp(b),
            (Self::Small(_), Self::Big(_)) => Ordering::Less,
            (Self::Big(_), Self::Small(_)) => Ordering::Greater,
            (Self::Big(a), Self::Big(b)) => {
                if a.len() != b.len() {
                    return a.len().cmp(&b.len());
                }
                for (x, y) in a.iter().rev().zip(b.iter().rev()) {
                    if x != y {
                        return x.cmp(y);
                    }
                }
                Ordering::Equal
            }
        }
    }

    /// Successor `n + 1`.
    pub fn succ(&self) -> Self {
        self.add(&Self::ONE)
    }

    /// Predecessor `n - 1` when `n > 0`.
    pub fn pred_checked(&self) -> Option<Self> {
        if self.is_zero() {
            None
        } else {
            Some(self.sub(&Self::ONE))
        }
    }

    /// Addition `a + b`.
    pub fn add(&self, rhs: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, rhs)
            && let Some(s) = a.checked_add(*b)
        {
            return Self::Small(s);
        }
        let a = self.to_limbs();
        let b = rhs.to_limbs();
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let sum = a.get(i).copied().unwrap_or(0) as u64
                + b.get(i).copied().unwrap_or(0) as u64
                + carry;
            out.push(sum as u32);
            carry = sum >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        Self::from_limbs(out)
    }

    /// Truncating subtraction `a - b` (`0` when `a <= b`, matching `Nat.sub`).
    pub fn sub(&self, rhs: &Self) -> Self {
        if self.cmp_nat(rhs) != Ordering::Greater {
            return Self::ZERO;
        }
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            return Self::Small(a - b);
        }
        let a = self.to_limbs();
        let b = rhs.to_limbs();
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for (i, &ai) in a.iter().enumerate() {
            let diff = (ai as i64) - (b.get(i).copied().unwrap_or(0) as i64) - borrow;
            if diff < 0 {
                out.push((diff + (1i64 << 32)) as u32);
                borrow = 1;
            } else {
                out.push(diff as u32);
                borrow = 0;
            }
        }
        Self::from_limbs(out)
    }

    /// Multiplication `a * b`.
    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        if let (Self::Small(a), Self::Small(b)) = (self, rhs)
            && let Some(p) = a.checked_mul(*b)
        {
            return Self::Small(p);
        }
        let a = self.to_limbs();
        let b = rhs.to_limbs();
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, &ai) in a.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &bj) in b.iter().enumerate() {
                let prod = (ai as u64) * (bj as u64) + (out[i + j] as u64) + carry;
                out[i + j] = prod as u32;
                carry = prod >> 32;
            }
            out[i + b.len()] = carry as u32;
        }
        Self::from_limbs(out)
    }

    /// Division and remainder `(q, r)` with `a / 0 = 0` and `a % 0 = a` per Lean `Nat`.
    /// Uses single-pass `u128` division for 64-bit divisors and in-place base-$2^{32}$
    /// Knuth Algorithm D for multi-limb divisors (zero per-bit heap allocations).
    pub fn div_rem(&self, rhs: &Self) -> (Self, Self) {
        if rhs.is_zero() {
            return (Self::ZERO, self.clone());
        }
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            return (Self::Small(a / b), Self::Small(a % b));
        }
        match self.cmp_nat(rhs) {
            Ordering::Less => return (Self::ZERO, self.clone()),
            Ordering::Equal => return (Self::ONE, Self::ZERO),
            Ordering::Greater => {}
        }
        let u_raw = self.to_limbs();
        if let Self::Small(d) = *rhs
            && d <= u32::MAX as u64
        {
            let div = d;
            let mut q = vec![0u32; u_raw.len()];
            let mut rem = 0u64;
            for i in (0..u_raw.len()).rev() {
                let cur = (rem << 32) | (u_raw[i] as u64);
                q[i] = (cur / div) as u32;
                rem = cur % div;
            }
            return (Self::from_limbs(q), Self::Small(rem));
        }

        // Knuth Algorithm D in base B = 2^32 (n >= 2)
        let v_raw = rhs.to_limbs();
        let n = v_raw.len();
        debug_assert!(n >= 2 && u_raw.len() >= n);
        let m = u_raw.len() - n;
        let shift = v_raw[n - 1].leading_zeros();

        let mut v = vec![0u32; n];
        if shift == 0 {
            v.copy_from_slice(&v_raw);
        } else {
            let mut carry = 0u32;
            for i in 0..n {
                v[i] = (v_raw[i] << shift) | carry;
                carry = v_raw[i] >> (32 - shift);
            }
        }

        let mut u = vec![0u32; u_raw.len() + 1];
        if shift == 0 {
            u[..u_raw.len()].copy_from_slice(&u_raw);
        } else {
            let mut carry = 0u32;
            for i in 0..u_raw.len() {
                u[i] = (u_raw[i] << shift) | carry;
                carry = u_raw[i] >> (32 - shift);
            }
            u[u_raw.len()] = carry;
        }

        let mut q = vec![0u32; m + 1];
        let vn1 = v[n - 1] as u64;
        let vn2 = v[n - 2] as u64;
        const BASE: u64 = 1u64 << 32;

        for j in (0..=m).rev() {
            let dividend = ((u[j + n] as u64) << 32) | (u[j + n - 1] as u64);
            let mut qhat = dividend / vn1;
            let mut rhat = dividend % vn1;
            while qhat >= BASE || (qhat * vn2 > (rhat << 32) + (u[j + n - 2] as u64)) {
                qhat -= 1;
                rhat += vn1;
                if rhat >= BASE {
                    break;
                }
            }

            // Multiply and subtract: u[j..=j+n] -= qhat * v[0..n]
            let mut borrow = 0i64;
            for i in 0..n {
                let p = qhat * (v[i] as u64);
                let sub = (u[j + i] as i64) - ((p & 0xFFFF_FFFF) as i64) - borrow;
                u[j + i] = sub as u32;
                borrow = ((p >> 32) as i64) - (sub >> 32);
            }
            let sub_top = (u[j + n] as i64) - borrow;
            u[j + n] = sub_top as u32;

            if sub_top < 0 {
                qhat -= 1;
                let mut carry = 0u64;
                for i in 0..n {
                    let sum = (u[j + i] as u64) + (v[i] as u64) + carry;
                    u[j + i] = sum as u32;
                    carry = sum >> 32;
                }
                u[j + n] = u[j + n].wrapping_add(carry as u32);
            }
            q[j] = qhat as u32;
        }

        // Unnormalize remainder u[0..n]
        let mut r = vec![0u32; n];
        if shift == 0 {
            r.copy_from_slice(&u[..n]);
        } else {
            for i in 0..n {
                let lo = u[i] >> shift;
                let hi = if i + 1 < n {
                    u[i + 1] << (32 - shift)
                } else {
                    0
                };
                r[i] = lo | hi;
            }
        }
        (Self::from_limbs(q), Self::from_limbs(r))
    }

    fn shl_small(&self, bits: u32) -> Self {
        if self.is_zero() || bits == 0 {
            return self.clone();
        }
        if let Self::Small(v) = self
            && bits < 64
            && (*v >> (64 - bits)) == 0
        {
            return Self::Small(*v << bits);
        }
        let a = self.to_limbs();
        let word_shift = (bits / 32) as usize;
        let bit_shift = bits % 32;
        let mut out = vec![0u32; a.len() + word_shift + 1];
        if bit_shift == 0 {
            out[word_shift..word_shift + a.len()].copy_from_slice(&a);
        } else {
            let mut carry = 0u32;
            for (i, &w) in a.iter().enumerate() {
                out[word_shift + i] = (w << bit_shift) | carry;
                carry = w >> (32 - bit_shift);
            }
            out[word_shift + a.len()] = carry;
        }
        Self::from_limbs(out)
    }

    /// Left shift `a <<< b`. Notice `0 <<< huge == 0` unconditionally (`nat-shift-huge`),
    /// whereas `a > 0` with astronomical `b` returns `None` (stays stuck without OOM).
    pub fn shl(&self, rhs: &Self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let shift = rhs.as_u64()?;
        if shift > MAX_ALLOC_BITS || self.bit_len().saturating_add(shift) > MAX_ALLOC_BITS {
            return None;
        }
        Some(self.shl_small(shift as u32))
    }

    /// Right shift `a >>> b` (`0` whenever `b >= bit_len(a)`).
    pub fn shr(&self, rhs: &Self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        let Some(shift) = rhs.as_u64() else {
            return Self::ZERO;
        };
        if shift >= self.bit_len() {
            return Self::ZERO;
        }
        if let Self::Small(v) = self {
            return Self::Small(*v >> shift);
        }
        let a = self.to_limbs();
        let word_shift = (shift / 32) as usize;
        let bit_shift = (shift % 32) as u32;
        let mut out = vec![0u32; a.len() - word_shift];
        if bit_shift == 0 {
            out.copy_from_slice(&a[word_shift..]);
        } else {
            for i in 0..out.len() {
                let lo = a[word_shift + i] >> bit_shift;
                let hi = a
                    .get(word_shift + i + 1)
                    .map_or(0, |&w| w << (32 - bit_shift));
                out[i] = lo | hi;
            }
        }
        Self::from_limbs(out)
    }

    /// Exponentiation `a ^ b` (`_ ^ 0 = 1`; guarded against >1 MiB bit explosion).
    pub fn pow(&self, exp: &Self) -> Option<Self> {
        if exp.is_zero() {
            return Some(Self::ONE);
        }
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        if *self == Self::ONE {
            return Some(Self::ONE);
        }
        let mut e = exp.as_u64()?;
        if (self.bit_len().saturating_sub(1)).saturating_mul(e) > MAX_ALLOC_BITS {
            return None;
        }
        let mut base = self.clone();
        let mut acc = Self::ONE;
        while e > 0 {
            if (e & 1) != 0 {
                acc = acc.mul(&base);
            }
            e >>= 1;
            if e > 0 {
                base = base.mul(&base);
            }
        }
        Some(acc)
    }

    /// Euclidean GCD `Nat.gcd a b`.
    pub fn gcd(&self, rhs: &Self) -> Self {
        let mut a = self.clone();
        let mut b = rhs.clone();
        while !b.is_zero() {
            let (_, r) = a.div_rem(&b);
            a = b;
            b = r;
        }
        a
    }

    /// Bitwise operation over `u32` limbs (`land`, `lor`, `xor`).
    pub fn bitwise(&self, rhs: &Self, op: fn(u32, u32) -> u32) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            let lo = op(*a as u32, *b as u32) as u64;
            let hi = op((*a >> 32) as u32, (*b >> 32) as u32) as u64;
            return Self::Small(lo | (hi << 32));
        }
        let a = self.to_limbs();
        let b = rhs.to_limbs();
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            out.push(op(
                a.get(i).copied().unwrap_or(0),
                b.get(i).copied().unwrap_or(0),
            ));
        }
        Self::from_limbs(out)
    }
}

// SPDX-License-Identifier: BSD-2-Clause

//! Arbitrary-precision natural numbers (`NatLit`) over 64-bit limbs with in-place scratch Karatsuba.

use std::cell::Cell;
use std::cmp::Ordering;
use std::sync::Arc;

thread_local! {
    static MUL_SCRATCH: Cell<Vec<u64>> = const { Cell::new(Vec::new()) };
}

const MAX_ALLOC_BITS: u64 = 1 << 26;
const KARATSUBA_CUTOFF: usize = 16;

/// An arbitrary-precision natural number.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NatLit {
    /// A value stored in one limb.
    Small(u64),
    /// A value stored in little-endian limbs.
    Big(Arc<Vec<u64>>),
}

impl NatLit {
    /// Zero.
    pub const ZERO: Self = Self::Small(0);
    /// One.
    pub const ONE: Self = Self::Small(1);

    /// Constructs a value from little-endian 32-bit limbs.
    pub fn from_u32_limbs(limbs: &[u32]) -> Self {
        Self::from_limbs(
            limbs
                .chunks(2)
                .map(|c| (c[0] as u64) | ((c.get(1).copied().unwrap_or(0) as u64) << 32))
                .collect(),
        )
    }

    /// Parses an unsigned decimal value.
    pub fn from_decimal_str(s: &str) -> Option<Self> {
        if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
            return None;
        }
        if let Ok(v) = s.parse::<u64>() {
            return Some(Self::Small(v));
        }
        let mut limbs = Vec::with_capacity(s.len() / 19 + 2);
        for chunk in s.as_bytes().chunks(19) {
            let val = chunk
                .iter()
                .fold(0u64, |acc, &b| acc * 10 + (b - b'0') as u64);
            let (mul, mut c) = (10u128.pow(chunk.len() as u32), val as u128);
            for w in &mut limbs {
                let p = (*w as u128) * mul + c;
                (*w, c) = (p as u64, p >> 64);
            }
            if c != 0 {
                limbs.push(c as u64);
            }
        }
        Some(Self::from_limbs(limbs))
    }

    fn from_limbs(mut limbs: Vec<u64>) -> Self {
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        match limbs.len() {
            0 => Self::Small(0),
            1 => Self::Small(limbs[0]),
            _ => Self::Big(Arc::new(limbs)),
        }
    }

    fn as_limbs<'a>(&'a self, scratch: &'a mut [u64; 1]) -> &'a [u64] {
        match self {
            Self::Small(0) => &[],
            Self::Small(v) => {
                scratch[0] = *v;
                scratch
            }
            Self::Big(b) => b,
        }
    }

    /// Returns whether the value is zero.
    pub fn is_zero(&self) -> bool {
        matches!(self, Self::Small(0))
    }

    /// Returns the value when it fits in a `u64`.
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
            Self::Big(b) => {
                ((b.len() - 1) as u64) * 64 + 64 - b[b.len() - 1].leading_zeros() as u64
            }
        }
    }

    /// Compares natural numbers.
    pub fn cmp_nat(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Small(a), Self::Small(b)) => a.cmp(b),
            (Self::Small(_), Self::Big(_)) => Ordering::Less,
            (Self::Big(_), Self::Small(_)) => Ordering::Greater,
            (Self::Big(a), Self::Big(b)) => a
                .len()
                .cmp(&b.len())
                .then_with(|| a.iter().rev().cmp(b.iter().rev())),
        }
    }

    /// Returns the successor.
    pub fn succ(&self) -> Self {
        match self {
            Self::Small(v) if *v < u64::MAX => Self::Small(*v + 1),
            _ => self.add(&Self::ONE),
        }
    }

    /// Returns the predecessor, or `None` for zero.
    pub fn pred_checked(&self) -> Option<Self> {
        match self {
            Self::Small(0) => None,
            Self::Small(v) => Some(Self::Small(*v - 1)),
            Self::Big(_) => Some(self.sub(&Self::ONE)),
        }
    }

    /// Returns the sum.
    pub fn add(&self, rhs: &Self) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            let s = (*a as u128) + (*b as u128);
            return if s <= u64::MAX as u128 {
                Self::Small(s as u64)
            } else {
                Self::Big(Arc::new(vec![s as u64, 1]))
            };
        }
        let (mut sa, mut sb) = ([0], [0]);
        let (a, b) = (self.as_limbs(&mut sa), rhs.as_limbs(&mut sb));
        let mut out = vec![0u64; a.len().max(b.len()) + 1];
        let len = add_into(a, b, &mut out);
        out.truncate(len);
        Self::from_limbs(out)
    }

    /// Returns the difference, saturating at zero.
    pub fn sub(&self, rhs: &Self) -> Self {
        if self.cmp_nat(rhs) != Ordering::Greater {
            return Self::ZERO;
        }
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            return Self::Small(a - b);
        }
        let (mut sa, mut sb) = ([0], [0]);
        let mut out = self.as_limbs(&mut sa).to_vec();
        sub_assign(&mut out, rhs.as_limbs(&mut sb));
        Self::from_limbs(out)
    }

    /// Returns the product.
    pub fn mul(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        if *self == Self::ONE {
            return rhs.clone();
        }
        if *rhs == Self::ONE {
            return self.clone();
        }
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            let p = (*a as u128) * (*b as u128);
            return if p <= u64::MAX as u128 {
                Self::Small(p as u64)
            } else {
                Self::Big(Arc::new(vec![p as u64, (p >> 64) as u64]))
            };
        }
        let (mut sa, mut sb) = ([0], [0]);
        let (a, b) = (self.as_limbs(&mut sa), rhs.as_limbs(&mut sb));
        if a.len() == 1 || b.len() == 1 {
            let (big, k) = if a.len() == 1 {
                (b, a[0] as u128)
            } else {
                (a, b[0] as u128)
            };
            let (mut out, mut c) = (Vec::with_capacity(big.len() + 1), 0u128);
            for &w in big {
                let p = (w as u128) * k + c;
                out.push(p as u64);
                c = p >> 64;
            }
            if c != 0 {
                out.push(c as u64);
            }
            return Self::from_limbs(out);
        }
        let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
        let mut out = vec![0u64; long.len() + short.len()];
        if short.len() < KARATSUBA_CUTOFF {
            mul_base(long, short, &mut out);
        } else {
            let need = 6 * long.len() + 256;
            let mut scratch = MUL_SCRATCH.with(|c| c.take());
            if scratch.len() < need {
                scratch.resize(need, 0);
            }
            mul_into(long, short, &mut out, &mut scratch[..need]);
            if scratch.capacity() <= 262_144 {
                MUL_SCRATCH.with(|c| c.set(scratch));
            }
        }
        Self::from_limbs(out)
    }

    /// Returns the quotient and remainder, with zero division returning zero and the dividend.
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
        if let (Self::Big(u), Self::Small(d)) = (self, rhs) {
            let (d128, mut q, mut rem) = (*d as u128, vec![0u64; u.len()], 0u128);
            for i in (0..u.len()).rev() {
                let cur = (rem << 64) | (u[i] as u128);
                (q[i], rem) = ((cur / d128) as u64, cur % d128);
            }
            return (Self::from_limbs(q), Self::Small(rem as u64));
        }
        let (mut sa, mut sb) = ([0], [0]);
        let (ur, vr) = (
            to_u32(self.as_limbs(&mut sa)),
            to_u32(rhs.as_limbs(&mut sb)),
        );
        let (n, m, shift) = (
            vr.len(),
            ur.len() - vr.len(),
            vr.last().unwrap().leading_zeros(),
        );
        let norm = |src: &[u32], extra: bool| {
            let mut dst = vec![0u32; src.len() + usize::from(extra)];
            if shift == 0 {
                dst[..src.len()].copy_from_slice(src);
            } else {
                let mut c = 0u32;
                for (i, &w) in src.iter().enumerate() {
                    (dst[i], c) = ((w << shift) | c, w >> (32 - shift));
                }
                if extra {
                    dst[src.len()] = c;
                }
            }
            dst
        };
        let (v, mut u, mut q) = (norm(&vr, false), norm(&ur, true), vec![0u32; m + 1]);
        let (vn1, vn2) = (v[n - 1] as u64, v[n - 2] as u64);
        const B: u64 = 1u64 << 32;
        for j in (0..=m).rev() {
            let divd = ((u[j + n] as u64) << 32) | (u[j + n - 1] as u64);
            let (mut qhat, mut rhat) = (divd / vn1, divd % vn1);
            while qhat >= B || qhat * vn2 > (rhat << 32) + (u[j + n - 2] as u64) {
                (qhat, rhat) = (qhat - 1, rhat + vn1);
                if rhat >= B {
                    break;
                }
            }
            let mut borrow = 0i64;
            for i in 0..n {
                let p = qhat * (v[i] as u64);
                let s = (u[j + i] as i64) - ((p & 0xFFFF_FFFF) as i64) - borrow;
                (u[j + i], borrow) = (s as u32, ((p >> 32) as i64) - (s >> 32));
            }
            let top = (u[j + n] as i64) - borrow;
            u[j + n] = top as u32;
            if top < 0 {
                qhat -= 1;
                let mut c = 0u64;
                for i in 0..n {
                    let s = (u[j + i] as u64) + (v[i] as u64) + c;
                    (u[j + i], c) = (s as u32, s >> 32);
                }
                u[j + n] = u[j + n].wrapping_add(c as u32);
            }
            q[j] = qhat as u32;
        }
        if shift != 0 {
            for i in 0..n {
                u[i] = (u[i] >> shift)
                    | if i + 1 < n {
                        u[i + 1] << (32 - shift)
                    } else {
                        0
                    };
            }
        }
        (Self::from_u32_limbs(&q), Self::from_u32_limbs(&u[..n]))
    }

    /// Shifts left, subject to the allocation limit.
    pub fn shl(&self, rhs: &Self) -> Option<Self> {
        if self.is_zero() {
            return Some(Self::ZERO);
        }
        let shift = rhs.as_u64()?;
        if shift > MAX_ALLOC_BITS || self.bit_len().saturating_add(shift) > MAX_ALLOC_BITS {
            return None;
        }
        if shift == 0 {
            return Some(self.clone());
        }
        if let Self::Small(v) = self
            && shift < 64
            && (*v >> (64 - shift)) == 0
        {
            return Some(Self::Small(*v << shift));
        }
        let mut sa = [0];
        let a = self.as_limbs(&mut sa);
        let (ws, bs) = ((shift / 64) as usize, (shift % 64) as u32);
        let mut out = vec![0u64; a.len() + ws + 1];
        if bs == 0 {
            out[ws..ws + a.len()].copy_from_slice(a);
        } else {
            let mut c = 0u64;
            for (i, &w) in a.iter().enumerate() {
                (out[ws + i], c) = ((w << bs) | c, w >> (64 - bs));
            }
            out[ws + a.len()] = c;
        }
        Some(Self::from_limbs(out))
    }

    pub(crate) fn shr_u64(&self, shift: u64) -> u64 {
        if self.is_zero() || shift >= self.bit_len() {
            return 0;
        }
        if let Self::Small(v) = self {
            return *v >> shift;
        }
        let mut sa = [0];
        let a = self.as_limbs(&mut sa);
        let (ws, bs) = ((shift / 64) as usize, (shift % 64) as u32);
        if bs == 0 {
            a[ws]
        } else {
            (a[ws] >> bs) | a.get(ws + 1).map_or(0, |&w| w << (64 - bs))
        }
    }

    /// Shifts right.
    pub fn shr(&self, rhs: &Self) -> Self {
        let Some(shift) = rhs.as_u64() else {
            return Self::ZERO;
        };
        if self.is_zero() || shift >= self.bit_len() {
            return Self::ZERO;
        }
        if let Self::Small(v) = self {
            return Self::Small(*v >> shift);
        }
        let mut sa = [0];
        let a = self.as_limbs(&mut sa);
        let (ws, bs) = ((shift / 64) as usize, (shift % 64) as u32);
        let mut out = vec![0u64; a.len() - ws];
        if bs == 0 {
            out.copy_from_slice(&a[ws..]);
        } else {
            for i in 0..out.len() {
                out[i] = (a[ws + i] >> bs) | a.get(ws + i + 1).map_or(0, |&w| w << (64 - bs));
            }
        }
        Self::from_limbs(out)
    }

    /// Raises the value to a power, subject to the allocation limit.
    pub fn pow(&self, exp: &Self) -> Option<Self> {
        if exp.is_zero() {
            return Some(Self::ONE);
        }
        if self.is_zero() || *self == Self::ONE {
            return Some(self.clone());
        }
        let mut e = exp.as_u64()?;
        if self.bit_len().saturating_sub(1).saturating_mul(e) > MAX_ALLOC_BITS {
            return None;
        }
        let (mut base, mut acc) = (self.clone(), Self::ONE);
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

    /// Returns the greatest common divisor.
    pub fn gcd(&self, rhs: &Self) -> Self {
        let (mut a, mut b) = (self.clone(), rhs.clone());
        while !b.is_zero() {
            let r = a.div_rem(&b).1;
            (a, b) = (b, r);
        }
        a
    }

    /// Applies a limb-wise bitwise operation.
    #[inline]
    pub fn bitwise(&self, rhs: &Self, op: impl Fn(u64, u64) -> u64) -> Self {
        if let (Self::Small(a), Self::Small(b)) = (self, rhs) {
            return Self::Small(op(*a, *b));
        }
        let (mut sa, mut sb) = ([0], [0]);
        let (a, b) = (self.as_limbs(&mut sa), rhs.as_limbs(&mut sb));
        if op(1, 0) == 0 && op(0, 1) == 0 {
            let mut top = a.len().min(b.len());
            while top > 0 && op(a[top - 1], b[top - 1]) == 0 {
                top -= 1;
            }
            return match top {
                0 => Self::ZERO,
                1 => Self::Small(op(a[0], b[0])),
                _ => Self::Big(Arc::new(
                    a[..top]
                        .iter()
                        .zip(&b[..top])
                        .map(|(&x, &y)| op(x, y))
                        .collect(),
                )),
            };
        }
        let (long, short, flip) = if a.len() >= b.len() {
            (a, b, false)
        } else {
            (b, a, true)
        };
        let mut out = long.to_vec();
        let tz = if op(1, 0) == 1 && op(0, 1) == 1 && op(0, 0) == 0 {
            short.iter().position(|&w| w != 0).unwrap_or(short.len())
        } else {
            0
        };
        for (dst, &sw) in out[tz..short.len()].iter_mut().zip(&short[tz..]) {
            *dst = if flip { op(sw, *dst) } else { op(*dst, sw) };
        }
        Self::from_limbs(out)
    }
}

fn trim(mut s: &[u64]) -> &[u64] {
    while s.last() == Some(&0) {
        s = &s[..s.len() - 1];
    }
    s
}

fn add_into(a: &[u64], b: &[u64], out: &mut [u64]) -> usize {
    let (a, b) = (trim(a), trim(b));
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if b.is_empty() {
        out[..a.len()].copy_from_slice(a);
        return a.len();
    }
    let tz = b.iter().position(|&w| w != 0).unwrap_or(b.len());
    out[..tz].copy_from_slice(&a[..tz]);
    let mut c = 0u128;
    for i in tz..b.len() {
        let s = (a[i] as u128) + (b[i] as u128) + c;
        (out[i], c) = (s as u64, s >> 64);
    }
    let mut i = b.len();
    while i < a.len() && c != 0 {
        let s = (a[i] as u128) + c;
        (out[i], c, i) = (s as u64, s >> 64, i + 1);
    }
    if i < a.len() {
        out[i..a.len()].copy_from_slice(&a[i..]);
        a.len()
    } else if c != 0 {
        out[i] = c as u64;
        i + 1
    } else {
        i
    }
}

fn sub_assign(a: &mut [u64], b: &[u64]) {
    let (bt, mut borrow) = (trim(b), false);
    for (ai, &bi) in a.iter_mut().zip(bt) {
        let (d1, o1) = ai.overflowing_sub(bi);
        let (d2, o2) = d1.overflowing_sub(u64::from(borrow));
        (*ai, borrow) = (d2, o1 || o2);
    }
    for ai in a.iter_mut().skip(bt.len()) {
        if !borrow {
            break;
        }
        (*ai, borrow) = ai.overflowing_sub(1);
    }
}

fn mul_base(a: &[u64], b: &[u64], out: &mut [u64]) {
    out.fill(0);
    for (i, &ai) in a.iter().enumerate() {
        if ai == 0 {
            continue;
        }
        let (mut c, ai128) = (0u128, ai as u128);
        for (j, &bj) in b.iter().enumerate() {
            let p = ai128 * (bj as u128) + (out[i + j] as u128) + c;
            (out[i + j], c) = (p as u64, p >> 64);
        }
        out[i + b.len()] = c as u64;
    }
}

fn mul_into(a_in: &[u64], b_in: &[u64], out: &mut [u64], scratch: &mut [u64]) {
    out.fill(0);
    let (a, b) = (trim(a_in), trim(b_in));
    if a.is_empty() || b.is_empty() {
        return;
    }
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if b.len() < KARATSUBA_CUTOFF {
        mul_base(a, b, &mut out[..a.len() + b.len()]);
        return;
    }
    let m = a.len() / 2;
    let ((a0, a1), (b0, b1)) = (a.split_at(m), b.split_at(m.min(b.len())));
    let z0_end = m + b0.len();
    mul_into(a0, b0, &mut out[..z0_end], scratch);
    let z2_len = if b1.is_empty() {
        0
    } else {
        a1.len() + b1.len()
    };
    if z2_len > 0 {
        mul_into(a1, b1, &mut out[2 * m..2 * m + z2_len], scratch);
    }
    let (sa_cap, sb_cap) = (m.max(a1.len()) + 1, b0.len().max(b1.len()) + 1);
    let (sa_buf, rest1) = scratch.split_at_mut(sa_cap);
    let (sb_buf, rest2) = rest1.split_at_mut(sb_cap);
    let (sa_len, sb_len) = (add_into(a0, a1, sa_buf), add_into(b0, b1, sb_buf));
    let (z1_buf, next_scratch) = rest2.split_at_mut(sa_len + sb_len);
    mul_into(&sa_buf[..sa_len], &sb_buf[..sb_len], z1_buf, next_scratch);
    sub_assign(z1_buf, &out[..z0_end]);
    if z2_len > 0 {
        sub_assign(z1_buf, &out[2 * m..2 * m + z2_len]);
    }
    let (mut c, z1_t) = (0u128, trim(z1_buf));
    for (i, &w) in z1_t.iter().enumerate() {
        let s = (out[m + i] as u128) + (w as u128) + c;
        (out[m + i], c) = (s as u64, s >> 64);
    }
    let mut k = m + z1_t.len();
    while c != 0 {
        let s = (out[k] as u128) + c;
        (out[k], c, k) = (s as u64, s >> 64, k + 1);
    }
}

fn to_u32(s: &[u64]) -> Vec<u32> {
    let mut out = Vec::with_capacity(s.len() * 2);
    for &w in s {
        out.extend([w as u32, (w >> 32) as u32]);
    }
    while out.last() == Some(&0) {
        out.pop();
    }
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum NatOp {
    Add,
    Sub,
    Mul,
    Pow,
    Div,
    Mod,
    Gcd,
    Land,
    Lor,
    Xor,
    Shl,
    Shr,
    Beq,
    Ble,
}

impl NatLit {
    pub(crate) fn eval_binop(&self, op: NatOp, rhs: &Self) -> Option<Result<Self, bool>> {
        if let (&Self::Small(a), &Self::Small(b)) = (self, rhs) {
            match op {
                NatOp::Beq => return Some(Err(a == b)),
                NatOp::Ble => return Some(Err(a <= b)),
                NatOp::Add => {
                    if let Some(u) = a.checked_add(b) {
                        return Some(Ok(Self::Small(u)));
                    }
                }
                NatOp::Sub => return Some(Ok(Self::Small(a.saturating_sub(b)))),
                NatOp::Mul => {
                    if let Some(u) = a.checked_mul(b) {
                        return Some(Ok(Self::Small(u)));
                    }
                }
                NatOp::Div => return Some(Ok(Self::Small(a.checked_div(b).unwrap_or(0)))),
                NatOp::Mod => return Some(Ok(Self::Small(a.checked_rem(b).unwrap_or(a)))),
                NatOp::Land => return Some(Ok(Self::Small(a & b))),
                NatOp::Lor => return Some(Ok(Self::Small(a | b))),
                NatOp::Xor => return Some(Ok(Self::Small(a ^ b))),
                NatOp::Shr => return Some(Ok(Self::Small(if b >= 64 { 0 } else { a >> b }))),
                _ => {}
            }
        }
        Some(match op {
            NatOp::Beq => Err(self == rhs),
            NatOp::Ble => Err(self.cmp_nat(rhs) != Ordering::Greater),
            NatOp::Add => Ok(self.add(rhs)),
            NatOp::Sub => Ok(self.sub(rhs)),
            NatOp::Mul => Ok(self.mul(rhs)),
            NatOp::Pow => Ok(self.pow(rhs)?),
            NatOp::Div => Ok(self.div_rem(rhs).0),
            NatOp::Mod => Ok(self.div_rem(rhs).1),
            NatOp::Gcd => Ok(self.gcd(rhs)),
            NatOp::Land => Ok(self.bitwise(rhs, |a, b| a & b)),
            NatOp::Lor => Ok(self.bitwise(rhs, |a, b| a | b)),
            NatOp::Xor => Ok(self.bitwise(rhs, |a, b| a ^ b)),
            NatOp::Shl => Ok(self.shl(rhs)?),
            NatOp::Shr => Ok(self.shr(rhs)),
        })
    }

    #[inline]
    pub(crate) fn eval_pool_succ(x: Result<u64, u32>, pool: &[Self]) -> Result<u64, Self> {
        match x {
            Ok(n) => n.checked_add(1).ok_or_else(|| Self::Small(n).succ()),
            Err(ni) => Err(pool[ni as usize].succ()),
        }
    }

    #[inline]
    pub(crate) fn eval_pool_shr_land(
        x: Result<u64, u32>,
        sh: u64,
        mask: u64,
        pool: &[Self],
    ) -> Option<u64> {
        match x {
            Err(bni) => Some(pool[bni as usize].shr_u64(sh) & mask),
            Ok(_) => None,
        }
    }

    #[inline]
    pub(crate) fn eval_pool_bin(
        op: NatOp,
        lhs: Result<u64, u32>,
        rhs: Result<u64, u32>,
        pool: &[Self],
    ) -> Option<Result<Self, bool>> {
        let (sl, sr);
        let ll = match lhs {
            Ok(n) => {
                sl = Self::Small(n);
                &sl
            }
            Err(ni) => &pool[ni as usize],
        };
        let rl = match rhs {
            Ok(n) => {
                sr = Self::Small(n);
                &sr
            }
            Err(ni) => &pool[ni as usize],
        };
        ll.eval_binop(op, rl)
    }
}

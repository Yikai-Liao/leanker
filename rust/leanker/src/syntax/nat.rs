// SPDX-License-Identifier: BSD-2-Clause

//! Arbitrary-precision natural number literals (`NatLit`) and Lean 4 kernel arithmetic (`NatOp`).
//!
//! Stratum: `S0 syntax` (Soundness TCB).
//! Authority & invariants:
//! - Canonical value uniqueness: [`NatLit`] seals its private representation so values `< 2^64`
//!   are always `NatRepr::Small(u64)` and values `>= 2^64` are `NatRepr::Big(Box<[u64]>)` with
//!   `len >= 2` and non-zero most-significant limb, making derived `PartialEq` and `Hash`
//!   provably bijective with mathematical equality across the entire crate.
//! - Allocation totality: `nat_pow` and `nat_shl` enforce `MAX_ALLOC_BITS` (`2^26` bits = 8 MiB)
//!   and return `None` when exceeded so adversarial `2 ^ (2 ^ 60)` terms remain unreduced neutrals.
//! - Pure Paradigm P3: zero `thread_local!`, zero `Cell`, zero `Arc`; `NatLit` carries only
//!   `const fn` constructors and scalar projections while all operations are stateless functions.

use std::cmp::Ordering;

// SOUNDNESS: Caps single-literal materialization during kernel `Nat.pow` / `Nat.shiftLeft`
// reduction to 8 MiB (2^26 bits), matching Lean 4's anti-OOM kernel reduction guard.
const MAX_ALLOC_BITS: u64 = 1 << 26;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum NatRepr {
    Small(u64),
    Big(Box<[u64]>),
}

/// Canonical arbitrary-precision natural number literal in `S0 syntax`.
///
/// INVARIANT: `NatRepr::Big(limbs)` is sealed private and always satisfies `limbs.len() >= 2`
/// and `*limbs.last() != Some(&0)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NatLit(NatRepr);

impl NatLit {
    /// Additive identity (`0`).
    pub const ZERO: Self = Self::from_u64(0);
    /// Multiplicative identity (`1`).
    pub const ONE: Self = Self::from_u64(1);

    /// Constructs a canonical single-limb natural number literal (`0..=u64::MAX`).
    #[inline]
    pub const fn from_u64(v: u64) -> Self {
        Self(NatRepr::Small(v))
    }

    /// Returns `true` iff this literal equals `0`.
    #[inline]
    pub const fn is_zero(&self) -> bool {
        matches!(self.0, NatRepr::Small(0))
    }

    /// Projects this literal to `u64` when `< 2^64`.
    #[inline]
    pub const fn as_u64(&self) -> Option<u64> {
        match self.0 {
            NatRepr::Small(v) => Some(v),
            NatRepr::Big(_) => None,
        }
    }
}

/// Lean 4 kernel-reducible binary `Nat` primitive operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NatOp {
    /// Kernel `Nat.add` (`lhs + rhs`).
    Add,
    /// Kernel `Nat.sub` (`max(0, lhs - rhs)`).
    Sub,
    /// Kernel `Nat.mul` (`lhs * rhs`).
    Mul,
    /// Kernel `Nat.pow` (`lhs ^ rhs`, bounded by `MAX_ALLOC_BITS`).
    Pow,
    /// Kernel `Nat.div` (`lhs / rhs`, with `lhs / 0 = 0`).
    Div,
    /// Kernel `Nat.mod` (`lhs % rhs`, with `lhs % 0 = lhs`).
    Mod,
    /// Kernel `Nat.gcd` (Euclidean greatest common divisor).
    Gcd,
    /// Kernel `Nat.land` (bitwise AND).
    Land,
    /// Kernel `Nat.lor` (bitwise OR).
    Lor,
    /// Kernel `Nat.xor` (bitwise XOR).
    Xor,
    /// Kernel `Nat.shiftLeft` (`lhs << rhs`, bounded by `MAX_ALLOC_BITS`).
    Shl,
    /// Kernel `Nat.shiftRight` (`lhs >> rhs`).
    Shr,
    /// Kernel `Nat.beq` (`lhs == rhs`).
    Beq,
    /// Kernel `Nat.ble` (`lhs <= rhs`).
    Ble,
}

#[inline]
fn canon_limbs(mut limbs: Vec<u64>) -> NatLit {
    // INVARIANT: Strip all trailing zero high limbs before choosing Small vs Big so
    // equal naturals never diverge between `Small(v)` and `Big([v, 0])`.
    while limbs.last() == Some(&0) {
        limbs.pop();
    }
    match limbs.len() {
        0 => NatLit::ZERO,
        1 => NatLit::from_u64(limbs[0]),
        _ => NatLit(NatRepr::Big(limbs.into_boxed_slice())),
    }
}

#[inline]
fn view_limbs<'a>(n: &'a NatLit, scratch: &'a mut [u64; 1]) -> &'a [u64] {
    match &n.0 {
        NatRepr::Small(0) => &[],
        NatRepr::Small(v) => {
            scratch[0] = *v;
            scratch
        }
        NatRepr::Big(b) => b,
    }
}

#[inline]
fn bit_len(n: &NatLit) -> u64 {
    match &n.0 {
        NatRepr::Small(0) => 0,
        NatRepr::Small(v) => 64 - u64::from(v.leading_zeros()),
        NatRepr::Big(b) => {
            ((b.len() - 1) as u64) * 64 + 64 - u64::from(b[b.len() - 1].leading_zeros())
        }
    }
}

/// Constructs a canonical [`NatLit`] from little-endian 32-bit limbs (`.olean` MPZ wire layout).
pub fn nat_from_u32_limbs(limbs: &[u32]) -> NatLit {
    canon_limbs(
        limbs
            .chunks(2)
            .map(|c| u64::from(c[0]) | (u64::from(c.get(1).copied().unwrap_or(0)) << 32))
            .collect(),
    )
}

/// Parses an unsigned ASCII decimal string into a canonical [`NatLit`].
pub fn parse_decimal_nat(s: &str) -> Option<NatLit> {
    if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
        return None;
    }
    if let Ok(v) = s.parse::<u64>() {
        return Some(NatLit::from_u64(v));
    }
    let mut limbs = Vec::with_capacity(s.len() / 19 + 2);
    for chunk in s.as_bytes().chunks(19) {
        let val = chunk
            .iter()
            .fold(0u64, |acc, &b| acc * 10 + u64::from(b - b'0'));
        let (mul, mut carry) = (10u128.pow(chunk.len() as u32), u128::from(val));
        for w in &mut limbs {
            let p = u128::from(*w) * mul + carry;
            (*w, carry) = (p as u64, p >> 64);
        }
        if carry != 0 {
            limbs.push(carry as u64);
        }
    }
    Some(canon_limbs(limbs))
}

/// Compares two canonical natural literals in total mathematical order.
#[inline]
pub fn nat_cmp(lhs: &NatLit, rhs: &NatLit) -> Ordering {
    match (&lhs.0, &rhs.0) {
        (NatRepr::Small(a), NatRepr::Small(b)) => a.cmp(b),
        (NatRepr::Small(_), NatRepr::Big(_)) => Ordering::Less,
        (NatRepr::Big(_), NatRepr::Small(_)) => Ordering::Greater,
        (NatRepr::Big(a), NatRepr::Big(b)) => a
            .len()
            .cmp(&b.len())
            .then_with(|| a.iter().rev().cmp(b.iter().rev())),
    }
}

/// Computes `n + 1`.
#[inline]
pub fn nat_succ(n: &NatLit) -> NatLit {
    match n.0 {
        NatRepr::Small(v) if v < u64::MAX => NatLit::from_u64(v + 1),
        _ => nat_add(n, &NatLit::ONE),
    }
}

/// Computes exact `n - 1` when `n > 0`, or returns `None` at `0` (for `Nat.succ` pattern inversion).
#[inline]
pub fn nat_pred(n: &NatLit) -> Option<NatLit> {
    match n.0 {
        NatRepr::Small(0) => None,
        NatRepr::Small(v) => Some(NatLit::from_u64(v - 1)),
        NatRepr::Big(_) => Some(nat_sub(n, &NatLit::ONE)),
    }
}

/// Computes `lhs + rhs`.
pub fn nat_add(lhs: &NatLit, rhs: &NatLit) -> NatLit {
    if let (NatRepr::Small(a), NatRepr::Small(b)) = (&lhs.0, &rhs.0) {
        let s = u128::from(*a) + u128::from(*b);
        return if s <= u128::from(u64::MAX) {
            NatLit::from_u64(s as u64)
        } else {
            NatLit(NatRepr::Big(Box::new([s as u64, 1])))
        };
    }
    let (mut sa, mut sb) = ([0], [0]);
    let (a, b) = (view_limbs(lhs, &mut sa), view_limbs(rhs, &mut sb));
    let (long, short) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    let (mut out, mut carry) = (Vec::with_capacity(long.len() + 1), 0u128);
    for (i, &lw) in long.iter().enumerate() {
        let sw = short.get(i).copied().unwrap_or(0);
        let s = u128::from(lw) + u128::from(sw) + carry;
        out.push(s as u64);
        carry = s >> 64;
    }
    if carry != 0 {
        out.push(carry as u64);
    }
    canon_limbs(out)
}

/// Computes Lean 4 truncating natural subtraction `max(0, lhs - rhs)`.
pub fn nat_sub(lhs: &NatLit, rhs: &NatLit) -> NatLit {
    if nat_cmp(lhs, rhs) != Ordering::Greater {
        return NatLit::ZERO;
    }
    if let (NatRepr::Small(a), NatRepr::Small(b)) = (&lhs.0, &rhs.0) {
        return NatLit::from_u64(a - b);
    }
    let (mut sa, mut sb) = ([0], [0]);
    let (mut out, b) = (view_limbs(lhs, &mut sa).to_vec(), view_limbs(rhs, &mut sb));
    let mut borrow = false;
    for (i, ai) in out.iter_mut().enumerate() {
        let bi = b.get(i).copied().unwrap_or(0);
        if bi == 0 && !borrow {
            continue;
        }
        let (d1, o1) = ai.overflowing_sub(bi);
        let (d2, o2) = d1.overflowing_sub(u64::from(borrow));
        (*ai, borrow) = (d2, o1 || o2);
    }
    canon_limbs(out)
}

/// Computes `lhs * rhs` via `u128` limb multiply-accumulate (with bounded Karatsuba above 32 limbs).
pub fn nat_mul(lhs: &NatLit, rhs: &NatLit) -> NatLit {
    if lhs.is_zero() || rhs.is_zero() {
        return NatLit::ZERO;
    }
    if *lhs == NatLit::ONE {
        return rhs.clone();
    }
    if *rhs == NatLit::ONE {
        return lhs.clone();
    }
    if let (NatRepr::Small(a), NatRepr::Small(b)) = (&lhs.0, &rhs.0) {
        let p = u128::from(*a) * u128::from(*b);
        return if p <= u128::from(u64::MAX) {
            NatLit::from_u64(p as u64)
        } else {
            NatLit(NatRepr::Big(Box::new([p as u64, (p >> 64) as u64])))
        };
    }
    let (mut sa, mut sb) = ([0], [0]);
    let (a, b) = (view_limbs(lhs, &mut sa), view_limbs(rhs, &mut sb));
    let mut out = vec![0u64; a.len() + b.len()];
    mul_limbs(a, b, &mut out);
    canon_limbs(out)
}

fn mul_limbs(a: &[u64], b: &[u64], out: &mut [u64]) {
    let (a, b) = if a.len() >= b.len() { (a, b) } else { (b, a) };
    if b.len() < 32 {
        out.fill(0);
        for (i, &ai) in a.iter().enumerate() {
            if ai == 0 {
                continue;
            }
            let (mut c, ai128) = (0u128, u128::from(ai));
            for (j, &bj) in b.iter().enumerate() {
                let p = ai128 * u128::from(bj) + u128::from(out[i + j]) + c;
                (out[i + j], c) = (p as u64, p >> 64);
            }
            out[i + b.len()] = c as u64;
        }
        return;
    }
    // Karatsuba split for multi-kilobit literals (`Nat.pow` / cryptographic constants).
    let m = a.len() / 2;
    let ((a0, a1), (b0, b1)) = (a.split_at(m), b.split_at(m.min(b.len())));
    out.fill(0);
    let mut z0 = vec![0u64; a0.len() + b0.len()];
    mul_limbs(a0, b0, &mut z0);
    let mut z2 = vec![
        0u64;
        if b1.is_empty() {
            0
        } else {
            a1.len() + b1.len()
        }
    ];
    if !z2.is_empty() {
        mul_limbs(a1, b1, &mut z2);
    }
    let sa = nat_add(&canon_limbs(a0.to_vec()), &canon_limbs(a1.to_vec()));
    let sb = nat_add(&canon_limbs(b0.to_vec()), &canon_limbs(b1.to_vec()));
    out[..z0.len()].copy_from_slice(&z0);
    for (i, &w) in z2.iter().enumerate() {
        add_at(out, 2 * m + i, w);
    }
    let z1 = nat_sub(
        &nat_sub(&nat_mul(&sa, &sb), &canon_limbs(z0)),
        &canon_limbs(z2),
    );
    let mut sz1 = [0];
    for (i, &w) in view_limbs(&z1, &mut sz1).iter().enumerate() {
        add_at(out, m + i, w);
    }
}

#[inline]
fn add_at(out: &mut [u64], mut idx: usize, val: u64) {
    let mut c = u128::from(val);
    while c != 0 {
        let s = u128::from(out[idx]) + c;
        (out[idx], c, idx) = (s as u64, s >> 64, idx + 1);
    }
}

/// Computes `(lhs / rhs, lhs % rhs)`, satisfying Lean 4 total division `(n / 0 = 0, n % 0 = n)`.
pub fn nat_div_rem(lhs: &NatLit, rhs: &NatLit) -> (NatLit, NatLit) {
    // SOUNDNESS: Lean 4 defines total kernel division by zero as `div n 0 = 0` and `mod n 0 = n`.
    if rhs.is_zero() {
        return (NatLit::ZERO, lhs.clone());
    }
    if let (NatRepr::Small(a), NatRepr::Small(b)) = (&lhs.0, &rhs.0) {
        return (NatLit::from_u64(a / b), NatLit::from_u64(a % b));
    }
    match nat_cmp(lhs, rhs) {
        Ordering::Less => return (NatLit::ZERO, lhs.clone()),
        Ordering::Equal => return (NatLit::ONE, NatLit::ZERO),
        Ordering::Greater => {}
    }
    if let (NatRepr::Big(u), NatRepr::Small(d)) = (&lhs.0, &rhs.0) {
        let (d128, mut q, mut rem) = (u128::from(*d), vec![0u64; u.len()], 0u128);
        for i in (0..u.len()).rev() {
            let cur = (rem << 64) | u128::from(u[i]);
            (q[i], rem) = ((cur / d128) as u64, cur % d128);
        }
        return (canon_limbs(q), NatLit::from_u64(rem as u64));
    }
    // Knuth TAOCP Vol. 2 §4.3.1 Algorithm D over normalized base-2^32 digits.
    let (mut sa, mut sb) = ([0], [0]);
    let (ur, vr) = (
        to_u32(view_limbs(lhs, &mut sa)),
        to_u32(view_limbs(rhs, &mut sb)),
    );
    let (n, m, shift) = (
        vr.len(),
        ur.len() - vr.len(),
        vr.last().unwrap().leading_zeros(),
    );
    let (v, mut u, mut q) = (
        shift_u32(&vr, shift, false),
        shift_u32(&ur, shift, true),
        vec![0u32; m + 1],
    );
    let (vn1, vn2) = (u64::from(v[n - 1]), u64::from(v[n - 2]));
    const BASE32: u64 = 1u64 << 32;
    for j in (0..=m).rev() {
        let divd = (u64::from(u[j + n]) << 32) | u64::from(u[j + n - 1]);
        let (mut qhat, mut rhat) = (divd / vn1, divd % vn1);
        while qhat >= BASE32 || qhat * vn2 > (rhat << 32) + u64::from(u[j + n - 2]) {
            (qhat, rhat) = (qhat - 1, rhat + vn1);
            if rhat >= BASE32 {
                break;
            }
        }
        let mut borrow = 0i64;
        for i in 0..n {
            let p = qhat * u64::from(v[i]);
            let s = i64::from(u[j + i]) - ((p & 0xFFFF_FFFF) as i64) - borrow;
            (u[j + i], borrow) = (s as u32, ((p >> 32) as i64) - (s >> 32));
        }
        let top = i64::from(u[j + n]) - borrow;
        u[j + n] = top as u32;
        if top < 0 {
            qhat -= 1;
            let mut c = 0u64;
            for i in 0..n {
                let s = u64::from(u[j + i]) + u64::from(v[i]) + c;
                (u[j + i], c) = (s as u32, s >> 32);
            }
            u[j + n] = u[j + n].wrapping_add(c as u32);
        }
        q[j] = qhat as u32;
    }
    if shift != 0 {
        for i in 0..n {
            let hi = if i + 1 < n {
                u[i + 1] << (32 - shift)
            } else {
                0
            };
            u[i] = (u[i] >> shift) | hi;
        }
    }
    (nat_from_u32_limbs(&q), nat_from_u32_limbs(&u[..n]))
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

fn shift_u32(src: &[u32], shift: u32, extra: bool) -> Vec<u32> {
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
}

/// Computes `lhs << rhs`, returning `None` if the shifted bit width exceeds `MAX_ALLOC_BITS`.
pub fn nat_shl(lhs: &NatLit, rhs: &NatLit) -> Option<NatLit> {
    if lhs.is_zero() {
        return Some(NatLit::ZERO);
    }
    let shift = rhs.as_u64()?;
    if shift > MAX_ALLOC_BITS || bit_len(lhs).saturating_add(shift) > MAX_ALLOC_BITS {
        return None;
    }
    if shift == 0 {
        return Some(lhs.clone());
    }
    if let NatRepr::Small(v) = lhs.0
        && shift < 64
        && (v >> (64 - shift)) == 0
    {
        return Some(NatLit::from_u64(v << shift));
    }
    let mut sa = [0];
    let a = view_limbs(lhs, &mut sa);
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
    Some(canon_limbs(out))
}

/// Extracts the low 64 bits of `lhs >> shift` without allocating an intermediate `NatLit`.
pub fn nat_shr_u64(lhs: &NatLit, shift: u64) -> u64 {
    if lhs.is_zero() || shift >= bit_len(lhs) {
        return 0;
    }
    if let NatRepr::Small(v) = lhs.0 {
        return v >> shift;
    }
    let mut sa = [0];
    let a = view_limbs(lhs, &mut sa);
    let (ws, bs) = ((shift / 64) as usize, (shift % 64) as u32);
    if bs == 0 {
        a[ws]
    } else {
        (a[ws] >> bs) | a.get(ws + 1).map_or(0, |&w| w << (64 - bs))
    }
}

/// Computes `lhs >> rhs`.
pub fn nat_shr(lhs: &NatLit, rhs: &NatLit) -> NatLit {
    let Some(shift) = rhs.as_u64() else {
        return NatLit::ZERO;
    };
    if lhs.is_zero() || shift >= bit_len(lhs) {
        return NatLit::ZERO;
    }
    if let NatRepr::Small(v) = lhs.0 {
        return NatLit::from_u64(v >> shift);
    }
    let mut sa = [0];
    let a = view_limbs(lhs, &mut sa);
    let (ws, bs) = ((shift / 64) as usize, (shift % 64) as u32);
    let mut out = vec![0u64; a.len() - ws];
    if bs == 0 {
        out.copy_from_slice(&a[ws..]);
    } else {
        for i in 0..out.len() {
            out[i] = (a[ws + i] >> bs) | a.get(ws + i + 1).map_or(0, |&w| w << (64 - bs));
        }
    }
    canon_limbs(out)
}

/// Computes `base ^ exp`, returning `None` if estimated output bits exceed `MAX_ALLOC_BITS`.
pub fn nat_pow(base: &NatLit, exp: &NatLit) -> Option<NatLit> {
    if exp.is_zero() {
        return Some(NatLit::ONE);
    }
    if base.is_zero() || *base == NatLit::ONE {
        return Some(base.clone());
    }
    let mut e = exp.as_u64()?;
    if bit_len(base).saturating_sub(1).saturating_mul(e) > MAX_ALLOC_BITS {
        return None;
    }
    let (mut cur, mut acc) = (base.clone(), NatLit::ONE);
    while e > 0 {
        if (e & 1) != 0 {
            acc = nat_mul(&acc, &cur);
        }
        e >>= 1;
        if e > 0 {
            cur = nat_mul(&cur, &cur);
        }
    }
    Some(acc)
}

/// Computes Euclidean `gcd(lhs, rhs)` with `gcd(0, n) = gcd(n, 0) = n`.
pub fn nat_gcd(lhs: &NatLit, rhs: &NatLit) -> NatLit {
    let (mut a, mut b) = (lhs.clone(), rhs.clone());
    while !b.is_zero() {
        (a, b) = (b.clone(), nat_div_rem(&a, &b).1);
    }
    a
}

/// Applies a limb-wise bitwise boolean operator (`land`, `lor`, `xor`).
#[inline]
pub fn nat_bitwise(lhs: &NatLit, rhs: &NatLit, op: impl Fn(u64, u64) -> u64) -> NatLit {
    if let (NatRepr::Small(a), NatRepr::Small(b)) = (&lhs.0, &rhs.0) {
        return NatLit::from_u64(op(*a, *b));
    }
    let (mut sa, mut sb) = ([0], [0]);
    let (a, b) = (view_limbs(lhs, &mut sa), view_limbs(rhs, &mut sb));
    let len = if op(1, 0) == 0 && op(0, 1) == 0 {
        a.len().min(b.len())
    } else {
        a.len().max(b.len())
    };
    let mut out = Vec::with_capacity(len);
    for i in 0..len {
        out.push(op(
            a.get(i).copied().unwrap_or(0),
            b.get(i).copied().unwrap_or(0),
        ));
    }
    canon_limbs(out)
}

/// Evaluates a Lean 4 kernel binary `NatOp`, returning `Ok(NatLit)` for arithmetic ops,
/// `Err(bool)` for `beq`/`ble`, or `None` when allocation bounds reject reduction.
#[inline]
pub fn eval_nat_binop(lhs: &NatLit, op: NatOp, rhs: &NatLit) -> Option<Result<NatLit, bool>> {
    Some(match op {
        NatOp::Beq => Err(lhs == rhs),
        NatOp::Ble => Err(nat_cmp(lhs, rhs) != Ordering::Greater),
        NatOp::Add => Ok(nat_add(lhs, rhs)),
        NatOp::Sub => Ok(nat_sub(lhs, rhs)),
        NatOp::Mul => Ok(nat_mul(lhs, rhs)),
        NatOp::Pow => Ok(nat_pow(lhs, rhs)?),
        NatOp::Div => Ok(nat_div_rem(lhs, rhs).0),
        NatOp::Mod => Ok(nat_div_rem(lhs, rhs).1),
        NatOp::Gcd => Ok(nat_gcd(lhs, rhs)),
        NatOp::Land => Ok(nat_bitwise(lhs, rhs, |a, b| a & b)),
        NatOp::Lor => Ok(nat_bitwise(lhs, rhs, |a, b| a | b)),
        NatOp::Xor => Ok(nat_bitwise(lhs, rhs, |a, b| a ^ b)),
        NatOp::Shl => Ok(nat_shl(lhs, rhs)?),
        NatOp::Shr => Ok(nat_shr(lhs, rhs)),
    })
}

/// Evaluates `Nat.succ` over an inline `u64` or pooled `NatLit` slice entry.
#[inline]
pub fn eval_nat_pool_succ(x: Result<u64, u32>, pool: &[NatLit]) -> Result<u64, NatLit> {
    match x {
        Ok(n) => n
            .checked_add(1)
            .ok_or_else(|| nat_succ(&NatLit::from_u64(n))),
        Err(ni) => Err(nat_succ(&pool[ni as usize])),
    }
}

/// Fuses `(x >> sh) & mask` on a pooled big `NatLit` without allocating the shifted literal.
#[inline]
pub fn eval_nat_pool_shr_land(
    x: Result<u64, u32>,
    sh: u64,
    mask: u64,
    pool: &[NatLit],
) -> Option<u64> {
    match x {
        Err(bni) => Some(nat_shr_u64(&pool[bni as usize], sh) & mask),
        Ok(_) => None,
    }
}

/// Evaluates a binary `NatOp` over inline `u64` or pooled `NatLit` operands.
#[inline]
pub fn eval_nat_pool_bin(
    op: NatOp,
    lhs: Result<u64, u32>,
    rhs: Result<u64, u32>,
    pool: &[NatLit],
) -> Option<Result<NatLit, bool>> {
    let (sl, sr) = (
        NatLit::from_u64(lhs.unwrap_or(0)),
        NatLit::from_u64(rhs.unwrap_or(0)),
    );
    let ll = lhs.map_or_else(|ni| &pool[ni as usize], |_| &sl);
    let rl = rhs.map_or_else(|ni| &pool[ni as usize], |_| &sr);
    eval_nat_binop(ll, op, rl)
}

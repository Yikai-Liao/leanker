// SPDX-License-Identifier: BSD-2-Clause

//! Scalar projections for the open-value tag shared by value and environment handles.

pub(crate) const OPEN_BIT: u32 = 1 << 30;

/// Whether a value or environment handle belongs to the open tier.
#[inline(always)]
pub(crate) const fn is_open(value: u32) -> bool {
    value & OPEN_BIT != 0
}

/// The tag bits for the requested value tier.
#[inline(always)]
pub(crate) const fn open_tag(open: bool) -> u32 {
    if open { OPEN_BIT } else { 0 }
}

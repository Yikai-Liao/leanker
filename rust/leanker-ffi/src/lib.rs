// SPDX-License-Identifier: BSD-2-Clause

//! Thin C-ABI shared-library boundary (`lk_run_json_cmd`, `lk_free_buf`) for `python/leanker`.

use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr;
use std::slice;

use leanker::driver::run_json_cmd;

/// Executes a UTF-8 JSON command request and allocates a boxed UTF-8 response buffer
/// whose exact byte length is written to `*out_len`. Free with [`lk_free_buf`].
///
/// # Safety
/// `req_ptr` must be valid for reads of `req_len` bytes (when `req_len > 0`), and
/// `out_len` must be a valid non-null writable pointer to `usize`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lk_run_json_cmd(
    req_ptr: *const u8,
    req_len: usize,
    out_len: *mut usize,
) -> *mut u8 {
    // SAFETY: The exported function carries the same caller pointer contract.
    unsafe { run_request(req_ptr, req_len, out_len, run_json_cmd) }
}

/// Verify a versioned native compiler CFG artifact. Free the response with lk_free_buf.
/// The caller owns compiler provenance and must match the receipt to its live artifact.
///
/// # Safety
/// Pointer validity and output ownership match lk_run_json_cmd exactly.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn leanker_verify_primir_cfg_v1(
    req_ptr: *const u8,
    req_len: usize,
    out_len: *mut usize,
) -> *mut u8 {
    // SAFETY: The exported function carries the same caller pointer contract.
    unsafe {
        run_request(
            req_ptr,
            req_len,
            out_len,
            leanker::polyglot::verify_primir_cfg_json,
        )
    }
}

unsafe fn run_request(
    req_ptr: *const u8,
    req_len: usize,
    out_len: *mut usize,
    handler: fn(&str) -> String,
) -> *mut u8 {
    if out_len.is_null() {
        return ptr::null_mut();
    }
    let outcome = catch_unwind(AssertUnwindSafe(|| -> Vec<u8> {
        let bytes = if req_len == 0 {
            &[]
        } else if req_ptr.is_null() {
            return br#"{"ok":false,"error":"null req_ptr with non-zero req_len"}"#.to_vec();
        } else {
            // SAFETY: Caller guarantees `req_ptr` is readable for `req_len` bytes when non-null.
            unsafe { slice::from_raw_parts(req_ptr, req_len) }
        };
        match std::str::from_utf8(bytes) {
            Ok(s) => handler(s).into_bytes(),
            Err(_) => br#"{"ok":false,"error":"invalid UTF-8 request"}"#.to_vec(),
        }
    }));

    let resp = match outcome {
        Ok(v) => v,
        Err(_) => br#"{"ok":false,"error":"panic caught across FFI boundary"}"#.to_vec(),
    };
    let mut boxed: Box<[u8]> = resp.into_boxed_slice();
    let len = boxed.len();
    let raw = boxed.as_mut_ptr();
    std::mem::forget(boxed);
    // SAFETY: Checked `out_len` is non-null above.
    unsafe {
        *out_len = len;
    }
    raw
}

/// Releases a heap buffer returned by either [`lk_run_json_cmd`] or
/// [`leanker_verify_primir_cfg_v1`].
///
/// # Safety
/// `(ptr, len)` must exactly match a non-empty pointer/length pair returned by either
/// [`lk_run_json_cmd`] or [`leanker_verify_primir_cfg_v1`],
/// and must be freed at most once.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn lk_free_buf(ptr: *mut u8, len: usize) {
    if ptr.is_null() || len == 0 {
        return;
    }
    // SAFETY: `Box<[u8]>` has exact layout of `slice_from_raw_parts_mut(ptr, len)`.
    unsafe {
        let _ = Box::from_raw(ptr::slice_from_raw_parts_mut(ptr, len));
    }
}

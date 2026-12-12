// SPDX-License-Identifier: BSD-2-Clause
//! Check a standalone proof with an explicit import policy.
use leanker::{CheckOptions, check_bytes_auto};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let bytes = std::fs::read("proofs/prop_id.leanker")?;
    let policy = CheckOptions {
        jobs: 1,
        allowed_axioms: Some(vec![]),
        required_constants: vec!["PropId".into()],
    };
    let report = check_bytes_auto(&bytes, &policy)?;
    println!("Checked {} declaration(s)", report.declarations);
    Ok(())
}

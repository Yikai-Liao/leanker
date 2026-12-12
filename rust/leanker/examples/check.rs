// SPDX-License-Identifier: BSD-2-Clause
//! Check a standalone proof with an explicit import policy.
use leanker::{CheckOptions, ClaimSet};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let bytes = std::fs::read("proofs/prop_id.leanker")?;
    let policy = CheckOptions {
        jobs: 1,
        allowed_axioms: Some(vec![]),
        required_constants: vec!["PropId".into()],
        ..CheckOptions::default()
    };
    let reference = std::fs::read("proofs/prop_id.claim.ndjson")?;
    let claims = ClaimSet::from_bytes(&reference, &policy)?;
    let report = claims.check_bytes(&bytes)?;
    println!("Checked {} declaration(s)", report.declarations);
    Ok(())
}

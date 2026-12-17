// SPDX-License-Identifier: BSD-2-Clause

use crate::{
    io::prelude::build_core_prelude,
    lang::{CompileMode, compile_module_in_session},
};
use flexser::{Error as SerError, ErrorCode, JsonCursor};
use std::{collections::HashMap, fs};

/// Verifies equality vectors by kernel WHNF computational reflection.
pub fn run_verify_vectors(req_json: &str) -> Result<String, String> {
    let (mut source, mut inline_source, mut assertions) = (None, None, Vec::<String>::new());
    let mut scratch = Vec::new();
    let mut cur = JsonCursor::new(req_json.as_bytes(), &mut scratch);
    cur.read_object(|k, c| match k {
        "source" => {
            source = Some(c.read_str()?.as_str().to_owned());
            Ok(())
        }
        "inline_source" => {
            inline_source = Some(c.read_str()?.as_str().to_owned());
            Ok(())
        }
        "assertions" => c.read_array(|e| {
            assertions.push(e.read_str()?.as_str().to_owned());
            Ok(())
        }),
        _ => c.skip_value(),
    })
    .map_err(|e: SerError| {
        format!(
            "malformed driver request JSON ({:?}): {e}",
            ErrorCode::InvalidSyntax
        )
    })?;

    let mut env = build_core_prelude()?;
    let (mut masks, mut axioms) = (HashMap::new(), Vec::new());
    if let Some(path) = source {
        let src = fs::read_to_string(&path).map_err(|e| format!("missing_import: {path}: {e}"))?;
        compile_module_in_session(&mut env, &mut masks, &mut axioms, &src, CompileMode::Check)
            .map_err(|e| format!("{path}: {e}"))?;
    }
    if let Some(src) = inline_source {
        compile_module_in_session(&mut env, &mut masks, &mut axioms, &src, CompileMode::Check)
            .map_err(|e| format!("inline_source: {e}"))?;
    }
    for (i, expr_src) in assertions.iter().enumerate() {
        let wrapper = format!(
            "import leanker as lk\n@lk.theorem\ndef _vec_chk_{i}() -> lk.Prop:\n    lk.ensures({expr_src})\n    return lk.refl()\n"
        );
        compile_module_in_session(
            &mut env,
            &mut masks,
            &mut axioms,
            &wrapper,
            CompileMode::Verify,
        )
        .map_err(|e| format!("assertion {i}: {e}"))?;
    }
    Ok(format!(
        "{{\"ok\":true,\"checked\":{},\"assurance_level\":\"kernel_whnf_decide\"}}",
        assertions.len()
    ))
}

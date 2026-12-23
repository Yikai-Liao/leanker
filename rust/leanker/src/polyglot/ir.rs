// SPDX-License-Identifier: BSD-2-Clause

use super::extract::Extracted;
use flexser::JsonCursor;
use std::collections::BTreeMap;

const REPS: &[&str] = &[
    "void_",
    "bool_",
    "i8",
    "u8",
    "i16",
    "u16",
    "i32",
    "u32",
    "i64",
    "u64",
    "f32",
    "f64",
    "obj_ref",
    "exact_acc",
    "span_view",
    "locked_tok",
];
const OPS: &[&str] = &[
    "constant",
    "unary",
    "binary",
    "divmod_floor",
    "compare",
    "select",
    "cast",
    "unbox",
    "box",
    "depend_watch",
    "guard_pred",
    "guard_epoch",
    "load_field",
    "store_field",
    "load_indexed",
    "store_indexed",
    "alloc_virt",
    "commit_virt",
    "retain_ref",
    "release_ref",
    "borrow_pin",
    "critical_enter",
    "critical_exit",
    "region_branch",
    "region_jump",
    "call_direct",
    "call_frame_pure",
    "safepoint_poll",
    "deopt_continue",
    "span_acquire",
    "span_release",
    "stream_kernel",
];

enum ExpectedId {
    Any,
    Exact(u64),
    Exhausted,
}

fn unsigned_max(rep: &str) -> Option<u128> {
    match rep {
        "u8" => Some(u8::MAX as u128),
        "u16" => Some(u16::MAX as u128),
        "u32" => Some(u32::MAX as u128),
        "u64" => Some(u64::MAX as u128),
        _ => None,
    }
}

fn strip_outer_parens(text: &str) -> Option<&str> {
    let bytes = text.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'(' || bytes[bytes.len() - 1] != b')' {
        return None;
    }

    let mut depth = 0usize;
    for (index, byte) in bytes.iter().enumerate() {
        match byte {
            b'(' => depth += 1,
            b')' => {
                if depth == 0 {
                    return None;
                }
                depth -= 1;
                if depth == 0 && index + 1 != bytes.len() {
                    return None;
                }
            }
            _ => {}
        }
    }
    (depth == 0).then(|| &text[1..text.len() - 1])
}

fn normalize_obligation(text: &str) -> String {
    let mut text: String = text.chars().filter(|c| !c.is_whitespace()).collect();
    while let Some(inner) = strip_outer_parens(&text) {
        text = inner.to_owned();
    }
    text
}

#[derive(Default)]
struct Row {
    id: Option<u64>,
    op: String,
    rep: String,
    args: Vec<u64>,
    value: Option<String>,
    operator: Option<String>,
}

/// Validate all rows before interpreting any. Operands must refer to preceding SSA rows.
pub(super) fn extract(json: &str, out: &mut Extracted) -> Result<(), String> {
    let mut scratch = Vec::new();
    let mut cur = JsonCursor::new(json.as_bytes(), &mut scratch);
    let mut rows = Vec::new();
    let mut present = false;
    cur.read_object(|key, c| {
        if key == "flat_ssa" {
            present = true;
            c.read_array(|c| {
                let mut row = Row::default();
                c.read_object(|k, c| {
                    match k {
                        "id" => row.id = Some(c.read_u64()?),
                        "op" => row.op = c.read_str()?.as_str().into(),
                        "rep" => row.rep = c.read_str()?.as_str().into(),
                        "args" => {
                            return c.read_array(|c| {
                                row.args.push(c.read_u64()?);
                                Ok(())
                            });
                        }
                        "value" => row.value = Some(c.read_str()?.as_str().into()),
                        "operator" => row.operator = Some(c.read_str()?.as_str().into()),
                        _ => return c.skip_value(),
                    }
                    Ok(())
                })?;
                rows.push(row);
                Ok(())
            })
        } else {
            c.skip_value()
        }
    })
    .map_err(|e| format!("malformed PrimIR: {e}"))?;
    if !present || rows.is_empty() {
        return Err("PrimIR requires nonempty flat_ssa".into());
    }
    let mut values: BTreeMap<u64, String> = BTreeMap::new();
    let mut pred_guards = Vec::new();
    let mut overflow_guards = Vec::new();
    let mut result = None;
    let mut expected_id = ExpectedId::Any;
    for r in rows {
        let id = r.id.ok_or("missing SSA id")?;
        match expected_id {
            ExpectedId::Exhausted => return Err("SSA id overflow after u64::MAX".into()),
            ExpectedId::Exact(expected) if id != expected => {
                return Err("non-sequential SSA id".into());
            }
            _ => {}
        }
        if values.contains_key(&id) {
            return Err("duplicate SSA id".into());
        }
        expected_id = match id.checked_add(1) {
            Some(next) => ExpectedId::Exact(next),
            None => ExpectedId::Exhausted,
        };
        if !REPS.contains(&r.rep.as_str()) {
            return Err(format!("unknown PrimIR rep {}", r.rep));
        }
        if !OPS.contains(&r.op.as_str()) {
            return Err(format!("unknown PrimIR op {}", r.op));
        }
        if matches!(r.op.as_str(), "constant" | "binary" | "compare")
            && matches!(r.rep.as_str(), "i8" | "i16" | "i32" | "i64")
        {
            return Err("unsupported signed fixed-width arithmetic semantics".into());
        }
        let args = r
            .args
            .iter()
            .map(|id| {
                values
                    .get(id)
                    .cloned()
                    .ok_or_else(|| format!("dangling SSA operand {id}"))
            })
            .collect::<Result<Vec<_>, _>>()?;
        let value = match r.op.as_str() {
            "constant" if args.is_empty() => {
                let v = r.value.ok_or("constant requires string value")?;
                if !v.chars().all(|c| c.is_ascii_digit())
                    && !out.params.iter().any(|(p, _)| p == &v)
                {
                    return Err("unsupported SSA constant".into());
                }
                if !v.is_empty() && v.chars().all(|c| c.is_ascii_digit()) {
                    if let Some(max) = unsigned_max(&r.rep) {
                        let value = v.parse::<u128>().map_err(|_| "SSA constant out of range")?;
                        if value > max {
                            return Err("SSA constant out of range".into());
                        }
                    }
                }
                v
            }
            "binary" | "compare" if args.len() == 2 => {
                let op = r.operator.ok_or("missing SSA operator")?;
                if op == "-" {
                    return Err("unsupported subtraction semantics".into());
                }
                if !["+", "*", "==", "!=", "<", "<=", ">", ">="].contains(&op.as_str()) {
                    return Err("unsupported SSA operator".into());
                }
                let expr = format!("({} {op} {})", args[0], args[1]);
                if r.op == "binary" && matches!(op.as_str(), "+" | "*") {
                    if let Some(max) = unsigned_max(&r.rep) {
                        overflow_guards.push(format!("({expr} <= {max})"));
                    }
                }
                expr
            }
            "guard_pred" if args.len() == 1 => {
                pred_guards.push(args[0].clone());
                "True".into()
            }
            "divmod_floor" if args.len() == 2 => {
                out.guards.push(format!("({} != 0)", args[1]));
                return Err("unsupported PrimIR divmod_floor result semantics".into());
            }
            "load_indexed" => return Err("unsupported PrimIR load_indexed bounds semantics".into()),
            _ => return Err(format!("unsupported PrimIR node {}", r.op)),
        };
        if matches!(
            r.rep.as_str(),
            "f32" | "f64" | "obj_ref" | "exact_acc" | "span_view" | "locked_tok"
        ) {
            return Err("unsupported SSA representation semantics".into());
        }
        result = Some((value.clone(), r.op == "guard_pred"));
        values.insert(id, value);
    }
    let (result, tail_is_guard) = result.ok_or("empty PrimIR")?;
    if tail_is_guard {
        return Err("PrimIR requires a value-returning tail node".into());
    }

    fn count_obligations<'a>(
        obligations: impl Iterator<Item = &'a String>,
    ) -> BTreeMap<String, usize> {
        let mut counts = BTreeMap::new();
        for obligation in obligations {
            *counts.entry(normalize_obligation(obligation)).or_insert(0) += 1;
        }
        counts
    }

    fn consume_obligation(counts: &mut BTreeMap<String, usize>, obligation: &str) -> bool {
        match counts.get_mut(obligation) {
            Some(count) if *count > 0 => {
                *count -= 1;
                true
            }
            _ => false,
        }
    }

    let mut source_counts = count_obligations(out.requires.iter().chain(&out.guards));
    let mut overflow_counts = count_obligations(overflow_guards.iter());
    for guard in &pred_guards {
        let normalized = normalize_obligation(guard);
        if !consume_obligation(&mut source_counts, &normalized)
            && !consume_obligation(&mut overflow_counts, &normalized)
        {
            return Err("PrimIR guards do not correspond to source obligations".into());
        }
    }
    for (obligation, count) in &mut source_counts {
        while *count > 0 && consume_obligation(&mut overflow_counts, obligation) {
            *count -= 1;
        }
        if *count > 0 {
            return Err("PrimIR guards do not correspond to source obligations".into());
        }
    }

    out.guards.extend(pred_guards);
    out.guards.extend(overflow_guards);
    // Bind the source body to the final row in input order.
    out.ensures.push(format!("({result} == {})", out.result));

    Ok(())
}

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
    let mut result = None;
    let mut expected_id = None;
    for r in rows {
        let id = r.id.ok_or("missing SSA id")?;
        if values.contains_key(&id) {
            return Err("duplicate SSA id".into());
        }
        if let Some(expected) = expected_id {
            if id != expected {
                return Err("non-sequential SSA id".into());
            }
        }
        expected_id = id.checked_add(1);
        if !REPS.contains(&r.rep.as_str()) {
            return Err(format!("unknown PrimIR rep {}", r.rep));
        }
        if !OPS.contains(&r.op.as_str()) {
            return Err(format!("unknown PrimIR op {}", r.op));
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
                format!("({} {op} {})", args[0], args[1])
            }
            "guard_pred" if args.len() == 1 => {
                out.guards.push(args[0].clone());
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
        result = Some(value.clone());
        values.insert(id, value);
    }
    // Bind the source body to the final row in input order.
    let result = result.ok_or("empty PrimIR")?;
    out.ensures.push(format!("({result} == {})", out.result));
    Ok(())
}

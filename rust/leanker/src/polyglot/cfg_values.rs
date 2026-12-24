// SPDX-License-Identifier: BSD-2-Clause
//! Closed scalar semantics. Unsupported machine behavior never enters a kernel proposition.
use super::cfg_dom::Graph;
use super::cfg_ir::{CfgNode, CfgRequest};
use std::collections::BTreeMap;

#[derive(Clone)]
pub(super) struct Scalar {
    pub(super) rep: u8,
    pub(super) text: String,
}
pub(super) struct Values {
    pub(super) params: String,
    pub(super) widths: Vec<String>,
    pub(super) scalars: BTreeMap<u32, Scalar>,
    pub(super) bounds: BTreeMap<u32, String>,
}
fn maximum(rep: u8) -> Option<u64> {
    match rep {
        3 => Some(u8::MAX.into()),
        5 => Some(u16::MAX.into()),
        7 => Some(u32::MAX.into()),
        9 => Some(u64::MAX),
        _ => None,
    }
}
fn shape(n: &CfgNode, arity: usize, subop: u8) -> Result<(), String> {
    if n.args.len() != arity || n.subop != subop || n.value.is_some() {
        return Err(format!("malformed opcode {} at node {}", n.op, n.id));
    }
    Ok(())
}
impl Values {
    pub(super) fn lower(r: &CfgRequest, g: &Graph) -> Result<Self, String> {
        let mut out = Self {
            params: String::new(),
            widths: Vec::new(),
            scalars: BTreeMap::new(),
            bounds: BTreeMap::new(),
        };
        let mut params = Vec::new();
        for bi in &g.rpo {
            for id in &r.blocks[*bi].nodes {
                let n = &r.nodes[g.nodes[id]];
                if n.op != 10 && (n.guard_kind.is_some() || n.elide || n.deopt_anchor.is_some()) {
                    return Err("guard metadata on non-guard instruction".into());
                }
                let args = n
                    .args
                    .iter()
                    .map(|a| {
                        out.scalars
                            .get(a)
                            .cloned()
                            .ok_or("operand has no supported scalar semantics")
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let scalar = match n.op {
                    0 => {
                        if !n.args.is_empty() || !matches!(n.val_rep, 1 | 3 | 5 | 7 | 9) {
                            return Err(
                                "unsupported constant representation (signed/FP/token)".into()
                            );
                        }
                        let text = match n.subop {
                            0 => {
                                let v = n.value.as_deref().ok_or("literal constant requires value")?;
                                if n.val_rep == 1 {
                                    match v {
                                        "true" => "True".into(),
                                        "false" => "False".into(),
                                        _ => return Err("invalid boolean literal".into()),
                                    }
                                } else {
                                    if v.is_empty() || !v.bytes().all(|b| b.is_ascii_digit()) {
                                        return Err("invalid unsigned literal".into());
                                    }
                                    let v = v.parse::<u64>().map_err(|_| "unsigned literal overflow")?;
                                    if v > maximum(n.val_rep).ok_or("unsupported width")? {
                                        return Err("unsigned literal out of range".into());
                                    }
                                    v.to_string()
                                }
                            }
                            1 if r.blocks[*bi].id == r.entry_block && n.value.is_none() => {
                                let name = format!("n{}", n.id);
                                let ty = if n.val_rep == 1 { "Bool" } else { "lk.Nat" };
                                params.push(format!("{name}: {ty}"));
                                if let Some(max) = maximum(n.val_rep) {
                                    out.widths.push(format!("({name} <= {max})"));
                                }
                                name
                            }
                            _ => return Err("unsupported block parameter; loop-carried SSA needs an invariant proof".into()),
                        };
                        Some(Scalar {
                            rep: n.val_rep,
                            text,
                        })
                    }
                    2 => {
                        if n.args.len() != 2 || n.value.is_some() || !matches!(n.subop, 0 | 2) {
                            return Err("unsupported binary operation".into());
                        }
                        let max = maximum(n.val_rep)
                            .ok_or("signed/FP binary arithmetic is unsupported")?;
                        if args.iter().any(|a| a.rep != n.val_rep) {
                            return Err("binary representation mismatch".into());
                        }
                        let op = if n.subop == 0 { "+" } else { "*" };
                        let text = format!("({} {op} {})", args[0].text, args[1].text);
                        out.bounds.insert(n.id, format!("({text} <= {max})"));
                        Some(Scalar {
                            rep: n.val_rep,
                            text,
                        })
                    }
                    4 => {
                        if n.args.len() != 2
                            || n.value.is_some()
                            || n.val_rep != 1
                            || args[0].rep != args[1].rep
                            || maximum(args[0].rep).is_none()
                        {
                            return Err("unsupported or mistyped comparison".into());
                        }
                        let op = match n.subop {
                            0 => "==",
                            1 => "!=",
                            2 | 6 => "<",
                            3 | 7 => "<=",
                            4 | 8 => ">",
                            5 | 9 => ">=",
                            _ => return Err("unknown comparison predicate".into()),
                        };
                        Some(Scalar {
                            rep: 1,
                            text: format!("({} {op} {})", args[0].text, args[1].text),
                        })
                    }
                    10 => {
                        shape(n, 1, 0)?;
                        if n.val_rep != 0
                            || args[0].rep != 1
                            || n.guard_kind.is_none()
                            || n.deopt_anchor.is_none()
                            || n.effect_mask != 0
                        {
                            return Err("guard_pred requires void result, bool predicate, explicit kind and deopt anchor, and pure effects".into());
                        }
                        None
                    }
                    23 => {
                        shape(n, 1, 0)?;
                        if args[0].rep != 1 {
                            return Err("branch requires bool predicate".into());
                        }
                        None
                    }
                    24 | 28 => {
                        shape(n, 0, 0)?;
                        None
                    }
                    27 => {
                        shape(n, 0, 0)?;
                        if n.val_rep != 0 || n.effect_mask == 0 {
                            return Err(
                                "safepoint requires void result and explicit non-pure effect mask"
                                    .into(),
                            );
                        }
                        None
                    }
                    _ => return Err(format!("unsupported PrimIR opcode {}", n.op)),
                };
                if let Some(s) = scalar {
                    if s.text.len() > 65536 {
                        return Err("scalar expression exceeds limit".into());
                    }
                    out.scalars.insert(n.id, s);
                }
            }
        }
        out.params = params.join(", ");
        Ok(out)
    }
    pub(super) fn predicate(&self, n: &CfgNode) -> &str {
        &self.scalars[&n.args[0]].text
    }
}

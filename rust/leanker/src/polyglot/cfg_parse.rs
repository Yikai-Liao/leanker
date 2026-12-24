// SPDX-License-Identifier: BSD-2-Clause
//! Strict JSON boundary. No unknown, duplicate, omitted, or trailing fields are accepted.
use super::cfg_ir::{CfgBlock, CfgNode, CfgRequest, GuardKind};
use flexser::{Error, ErrorCode, JsonCursor};
use std::collections::BTreeMap;

enum Value {
    Null,
    Bool(bool),
    Number(u32),
    Text(String),
    Array(Vec<Value>),
    Object(Object),
}
struct Object(BTreeMap<String, Value>);
fn invalid(c: &JsonCursor<'_, '_>) -> Error {
    Error::new(ErrorCode::InvalidSyntax, c.position())
}
fn value(c: &mut JsonCursor<'_, '_>, depth: usize) -> flexser::Result<Value> {
    if depth > 8 {
        return Err(Error::new(ErrorCode::DepthLimitExceeded, c.position()));
    }
    Ok(match c.peek_ws()? {
        b'n' => {
            c.read_null()?;
            Value::Null
        }
        b't' | b'f' => Value::Bool(c.read_bool()?),
        b'0'..=b'9' => Value::Number(c.read_u32()?),
        b'"' => Value::Text(c.read_str()?.as_str().to_owned()),
        b'[' => {
            let mut items = Vec::new();
            c.read_array(|c| {
                items.push(value(c, depth + 1)?);
                Ok(())
            })?;
            Value::Array(items)
        }
        b'{' => {
            let mut fields = BTreeMap::new();
            c.read_object(|key, c| {
                if fields
                    .insert(key.to_owned(), value(c, depth + 1)?)
                    .is_some()
                {
                    return Err(Error::new(ErrorCode::DuplicateKey, c.position()));
                }
                Ok(())
            })?;
            Value::Object(Object(fields))
        }
        _ => return Err(invalid(c)),
    })
}
impl Value {
    fn object(self) -> Result<Object, String> {
        if let Self::Object(v) = self {
            Ok(v)
        } else {
            Err("expected object".into())
        }
    }
    fn array(self) -> Result<Vec<Value>, String> {
        if let Self::Array(v) = self {
            Ok(v)
        } else {
            Err("expected array".into())
        }
    }
    fn number(self) -> Result<u32, String> {
        if let Self::Number(v) = self {
            Ok(v)
        } else {
            Err("expected u32".into())
        }
    }
    fn text(self) -> Result<String, String> {
        if let Self::Text(v) = self {
            Ok(v)
        } else {
            Err("expected string".into())
        }
    }
    fn boolean(self) -> Result<bool, String> {
        if let Self::Bool(v) = self {
            Ok(v)
        } else {
            Err("expected boolean".into())
        }
    }
    fn optional<T>(
        self,
        read: impl FnOnce(Self) -> Result<T, String>,
    ) -> Result<Option<T>, String> {
        if matches!(self, Self::Null) {
            Ok(None)
        } else {
            read(self).map(Some)
        }
    }
    fn ids(self) -> Result<Vec<u32>, String> {
        self.array()?.into_iter().map(Self::number).collect()
    }
}
impl Object {
    fn take(&mut self, key: &str) -> Result<Value, String> {
        self.0
            .remove(key)
            .ok_or_else(|| format!("missing field {key}"))
    }
    fn finish(self) -> Result<(), String> {
        if self.0.is_empty() {
            Ok(())
        } else {
            Err(format!("unknown fields {:?}", self.0.keys()))
        }
    }
}
fn block(v: Value) -> Result<CfgBlock, String> {
    let mut o = v.object()?;
    let b = CfgBlock {
        id: o.take("id")?.number()?,
        nodes: o.take("nodes")?.ids()?,
        successors: o.take("successors")?.ids()?,
    };
    o.finish()?;
    Ok(b)
}
fn node(v: Value) -> Result<CfgNode, String> {
    let mut o = v.object()?;
    let n = CfgNode {
        id: o.take("id")?.number()?,
        op: u8::try_from(o.take("op")?.number()?).map_err(|_| "opcode exceeds u8")?,
        val_rep: u8::try_from(o.take("val_rep")?.number()?).map_err(|_| "val_rep exceeds u8")?,
        args: o.take("args")?.ids()?,
        subop: u8::try_from(o.take("subop")?.number()?).map_err(|_| "subop exceeds u8")?,
        value: o.take("value")?.optional(Value::text)?,
        effect_mask: o.take("effect_mask")?.number()?,
        deopt_anchor: o.take("deopt_anchor")?.optional(Value::number)?,
        guard_kind: o
            .take("guard_kind")?
            .optional(|v| match v.text()?.as_str() {
                "entry" => Ok(GuardKind::Entry),
                "internal" => Ok(GuardKind::Internal),
                _ => Err("unknown guard_kind".into()),
            })?,
        elide: o.take("elide")?.boolean()?,
    };
    o.finish()?;
    Ok(n)
}
pub(super) fn parse(input: &str) -> Result<CfgRequest, String> {
    if input.len() > 4 * 1024 * 1024 {
        return Err("CFG request exceeds 4 MiB".into());
    }
    let mut scratch = Vec::new();
    let mut cursor = JsonCursor::new(input.as_bytes(), &mut scratch);
    let mut o = value(&mut cursor, 0).map_err(|e| e.to_string())?.object()?;
    cursor.finish().map_err(|e| e.to_string())?;
    let r = CfgRequest {
        schema_version: o.take("schema_version")?.text()?,
        compiler_build_id: o.take("compiler_build_id")?.text()?,
        source_digest: o.take("source_digest")?.text()?,
        artifact_hash: o.take("artifact_hash")?.text()?,
        entry_block: o.take("entry_block")?.number()?,
        blocks: o
            .take("blocks")?
            .array()?
            .into_iter()
            .map(block)
            .collect::<Result<_, _>>()?,
        nodes: o
            .take("nodes")?
            .array()?
            .into_iter()
            .map(node)
            .collect::<Result<_, _>>()?,
    };
    o.finish()?;
    Ok(r)
}

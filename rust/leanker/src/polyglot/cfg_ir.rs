// SPDX-License-Identifier: BSD-2-Clause
//! Versioned native CFG contract. Ordering within blocks is execution order.
use super::hash::sha256;
use super::verify::quote;

/// Native compiler artifact schema.
pub const CFG_SCHEMA: &str = "v16-primir-cfg-v1";
/// Opcode names indexed by v16 prim_op, copied from substrate/prim/ops.def.
pub const CFG_OPS: [&str; 32] = [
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
/// Representation names indexed by v16 val_rep.
pub const CFG_REPS: [&str; 16] = [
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
/// Entry guards remain executable. Internal guards require a checked implication.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuardKind {
    /// Runtime premise retained by the compiler.
    Entry,
    /// Candidate for proof-backed elision.
    Internal,
}
impl GuardKind {
    pub(super) fn json(self) -> &'static str {
        match self {
            Self::Entry => r#""entry""#,
            Self::Internal => r#""internal""#,
        }
    }
}
/// Basic block with ordered instructions and ordered outgoing control edges.
#[derive(Clone, Debug)]
pub struct CfgBlock {
    /// Sparse block identifier.
    pub id: u32,
    /// Instruction identifiers in execution order, including the terminator.
    pub nodes: Vec<u32>,
    /// Branch true/false targets, jump target, or empty for return/deoptimization.
    pub successors: Vec<u32>,
}
/// Typed instruction. Opcode/subop and val_rep follow v16's native enum values.
#[derive(Clone, Debug)]
pub struct CfgNode {
    /// Sparse SSA identifier.
    pub id: u32,
    /// prim_op numeric tag, 0 through 31.
    pub op: u8,
    /// val_rep numeric tag, 0 through 15.
    pub val_rep: u8,
    /// Typed SSA operands.
    pub args: Vec<u32>,
    /// Opcode-specific native subop.
    pub subop: u8,
    /// Literal string for constant/literal. Entry block parameters have no value.
    pub value: Option<String>,
    /// Nonzero conservatively clobbers all available hypotheses.
    pub effect_mask: u32,
    /// Compiler-owned deoptimization continuation identifier, never an SSA operand.
    pub deopt_anchor: Option<u32>,
    /// Required for guard_pred and absent elsewhere.
    pub guard_kind: Option<GuardKind>,
    /// Whether the compiler requests elision of this guard.
    pub elide: bool,
}
/// Content-bound request. The native compiler owns provenance and receipt matching.
#[derive(Clone, Debug)]
pub struct CfgRequest {
    /// Must equal CFG_SCHEMA.
    pub schema_version: String,
    /// Nonempty compiler build identity.
    pub compiler_build_id: String,
    /// Nonempty source identity supplied by the native compiler.
    pub source_digest: String,
    /// Lowercase SHA-256 of canonical_payload().
    pub artifact_hash: String,
    /// Reachability root.
    pub entry_block: u32,
    /// Blocks, canonicalized in increasing identifier order.
    pub blocks: Vec<CfgBlock>,
    /// Nodes, canonicalized in increasing identifier order.
    pub nodes: Vec<CfgNode>,
}
pub(super) fn ids(ids: &[u32]) -> String {
    format!(
        "[{}]",
        ids.iter().map(u32::to_string).collect::<Vec<_>>().join(",")
    )
}
impl CfgRequest {
    /// Compact UTF-8 JSON tuple with fixed field order and sorted block/node IDs.
    /// Instruction, successor, and operand ordering is preserved. All fields are explicit.
    pub fn canonical_payload(&self) -> String {
        let mut blocks: Vec<_> = self.blocks.iter().collect();
        blocks.sort_by_key(|b| b.id);
        let blocks = blocks
            .iter()
            .map(|b| {
                format!(
                    r#"{{"id":{},"nodes":{},"successors":{}}}"#,
                    b.id,
                    ids(&b.nodes),
                    ids(&b.successors)
                )
            })
            .collect::<Vec<_>>()
            .join(",");
        let mut nodes: Vec<_> = self.nodes.iter().collect();
        nodes.sort_by_key(|n| n.id);
        let nodes = nodes.iter().map(|n| format!(
            r#"{{"id":{},"op":{},"val_rep":{},"args":{},"subop":{},"value":{},"effect_mask":{},"deopt_anchor":{},"guard_kind":{},"elide":{}}}"#,
            n.id, n.op, n.val_rep, ids(&n.args), n.subop,
            n.value.as_deref().map(quote).unwrap_or_else(|| "null".into()), n.effect_mask,
            n.deopt_anchor.map(|a| a.to_string()).unwrap_or_else(|| "null".into()),
            n.guard_kind.map(GuardKind::json).unwrap_or("null"), n.elide,
        )).collect::<Vec<_>>().join(",");
        format!(
            "[{},{},{},{},[{}],[{}]]",
            quote(&self.schema_version),
            quote(&self.compiler_build_id),
            quote(&self.source_digest),
            self.entry_block,
            blocks,
            nodes
        )
    }
    /// Recompute the canonical artifact digest using the existing SHA-256 implementation.
    pub fn computed_hash(&self) -> String {
        sha256(&self.canonical_payload())
    }
}

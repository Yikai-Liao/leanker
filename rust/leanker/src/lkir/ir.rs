// SPDX-License-Identifier: BSD-2-Clause

//! Host-neutral expressions, control flow, and proof dependencies.

use std::collections::BTreeSet;

/// Identifies an operational site within a function.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SiteId(pub u32);
/// Identifies a function exit.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExitId(pub u32);
/// Identifies a linear capability binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CapId(pub u32);
/// Identifies a pure expression binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct VarId(pub u32);

/// Types supported by the host-neutral representation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LkTy {
    /// A logical proposition.
    Prop,
    /// A two-constructor Boolean.
    Bool,
    /// An arbitrary-precision natural.
    Nat,
    /// An unsigned word of width 1 through 128.
    BitVec(u16),
    /// A binary product.
    Pair(Box<LkTy>, Box<LkTy>),
    /// A linear resource identified by its tag.
    Cap(String),
}

/// Unary pure expression operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    /// Boolean or propositional negation.
    Not,
}

/// Binary pure expression operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinOp {
    /// Natural addition.
    Add,
    /// Truncated natural subtraction.
    Sub,
    /// Natural multiplication.
    Mul,
    /// Natural remainder (identity for divisor zero).
    Mod,
    /// Wrapping word addition.
    BvAdd,
    /// Wrapping word subtraction.
    BvSub,
    /// Bitwise exclusive or.
    BvXor,
    /// Bitwise intersection.
    BvAnd,
    /// Bitwise union.
    BvOr,
    /// Logical left shift.
    BvShl,
    /// Logical right shift.
    BvShr,
    /// Propositional equality at a common type.
    Eq,
    /// Strict unsigned order.
    Lt,
    /// Nonstrict unsigned order.
    Le,
    /// Computational equality of naturals, words or Booleans.
    Beq,
    /// Computational strict unsigned order.
    Blt,
    /// Computational nonstrict unsigned order.
    Ble,
    /// Boolean or propositional conjunction.
    And,
    /// Boolean or propositional disjunction.
    Or,
    /// Propositional implication.
    Implies,
}

/// Pure expressions used in models and specifications.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LkExpr {
    /// Read a lexical pure binding.
    Var(VarId),
    /// Read an entry parameter in a postcondition.
    Old(VarId),
    /// The pure return payload in a postcondition.
    Result,
    /// A Boolean constant.
    BoolLit(bool),
    /// A natural constant.
    NatLit(u128),
    /// A modular word constant.
    BvLit {
        /// Number of bits.
        width: u16,
        /// Unsigned value, reduced modulo the word size.
        val: u128,
    },
    /// Apply a unary operator.
    Unary {
        /// Operation to apply.
        op: UnaryOp,
        /// Operand.
        arg: Box<LkExpr>,
    },
    /// Apply a binary operator.
    BinOp {
        /// Operation to apply.
        op: BinOp,
        /// Left operand.
        left: Box<LkExpr>,
        /// Right operand.
        right: Box<LkExpr>,
    },
    /// Bind an expression locally.
    Let {
        /// Binding visible in the body only.
        var: VarId,
        /// Initializer in the enclosing scope.
        value: Box<LkExpr>,
        /// Expression evaluated under the binding.
        body: Box<LkExpr>,
    },
    /// Select between values of the same type.
    If {
        /// Boolean selector.
        cond: Box<LkExpr>,
        /// Value when true.
        then_expr: Box<LkExpr>,
        /// Value when false.
        else_expr: Box<LkExpr>,
    },
    /// Construct a pure product.
    Pair(Box<LkExpr>, Box<LkExpr>),
    /// Select a product field.
    Proj {
        /// Product expression.
        pair: Box<LkExpr>,
        /// Select the right field rather than the left.
        second: bool,
    },
    /// Invoke a previously defined total pure function.
    Call {
        /// Module-local callee name.
        function: String,
        /// Arguments in parameter order.
        args: Vec<LkExpr>,
    },
}

/// A sequence of structured statements.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LkBody(pub Vec<LkStmt>);

/// An operational step or structured control-flow construct.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LkStmt {
    /// Bind a typed value for subsequent statements.
    Let {
        /// Inventory key.
        site: SiteId,
        /// New binding.
        dst: VarId,
        /// Declared pure type.
        ty: LkTy,
        /// Initializer.
        value: LkExpr,
    },
    /// Create a fresh live resource.
    AcquireCap {
        /// Inventory key.
        site: SiteId,
        /// Resource kind.
        cap_tag: String,
        /// New owner.
        dst: CapId,
    },
    /// Move ownership to a distinct free slot.
    TransferCap {
        /// Inventory key.
        site: SiteId,
        /// Consumed owner.
        src: CapId,
        /// New owner.
        dst: CapId,
    },
    /// Consume a live resource.
    ReleaseCap {
        /// Inventory key.
        site: SiteId,
        /// Consumed owner.
        src: CapId,
    },
    /// Represent a frontend gap; verification always rejects it.
    Unsupported {
        /// Inventory key.
        site: SiteId,
        /// Frontend explanation.
        reason: String,
    },
    /// Terminate this path, transferring all remaining resources.
    Return {
        /// Unique exit key.
        exit: ExitId,
        /// Pure payload with capability leaves removed; use zero if none.
        value: LkExpr,
        /// Owners in left-to-right return type order.
        caps: Vec<CapId>,
    },
    /// Branch with a common continuation and lexical branch scopes.
    If {
        /// Inventory key.
        site: SiteId,
        /// Boolean selector.
        cond: LkExpr,
        /// True branch.
        then_br: LkBody,
        /// False branch.
        else_br: LkBody,
    },
    /// Iterate a total state transformation over a natural range.
    BoundedFold {
        /// Inventory key.
        site: SiteId,
        /// Binding for the final state.
        dst: VarId,
        /// Pure accumulator type.
        state_ty: LkTy,
        /// State at step zero.
        init: LkExpr,
        /// Natural iteration count.
        steps: LkExpr,
        /// Step-local state binding.
        acc_var: VarId,
        /// Step-local zero-based index.
        idx_var: VarId,
        /// Expression producing the next state.
        step_body: LkExpr,
    },
    /// Partial-only loop with invariant ownership on the back edge.
    UnboundedLoop {
        /// Inventory key.
        site: SiteId,
        /// Boolean continuation condition.
        cond: LkExpr,
        /// Loop-local statements.
        body: LkBody,
    },
}

// Dismantle owned trees before Rust drops their fields. The replacements
// are leaves, so dropping a detached node never follows the original depth.
impl Drop for LkExpr {
    fn drop(&mut self) {
        fn detach(e: &mut LkExpr, work: &mut Vec<LkExpr>) {
            use LkExpr::*;
            let mut take = |child: &mut LkExpr| {
                if matches!(
                    child,
                    Unary { .. }
                        | BinOp { .. }
                        | Let { .. }
                        | If { .. }
                        | Pair(..)
                        | Proj { .. }
                        | Call { .. }
                ) {
                    work.push(std::mem::replace(child, Result));
                }
            };
            match e {
                Unary { arg, .. } | Proj { pair: arg, .. } => take(arg),
                BinOp { left, right, .. }
                | Let {
                    value: left,
                    body: right,
                    ..
                }
                | Pair(left, right) => {
                    take(left);
                    take(right);
                }
                If {
                    cond,
                    then_expr,
                    else_expr,
                } => {
                    take(cond);
                    take(then_expr);
                    take(else_expr);
                }
                Call { args, .. } => work.append(args),
                _ => {}
            }
        }
        let mut work = Vec::new();
        detach(self, &mut work);
        while let Some(mut e) = work.pop() {
            detach(&mut e, &mut work);
        }
    }
}

impl Drop for LkTy {
    fn drop(&mut self) {
        fn detach(t: &mut LkTy, work: &mut Vec<LkTy>) {
            if let LkTy::Pair(a, b) = t {
                for child in [a, b] {
                    if matches!(**child, LkTy::Pair(..)) {
                        work.push(std::mem::replace(&mut **child, LkTy::Nat));
                    }
                }
            }
        }
        let mut work = Vec::new();
        detach(self, &mut work);
        while let Some(mut ty) = work.pop() {
            detach(&mut ty, &mut work);
        }
    }
}

impl Drop for LkBody {
    fn drop(&mut self) {
        while let Some(mut stmt) = self.0.pop() {
            match &mut stmt {
                LkStmt::If {
                    then_br, else_br, ..
                } => {
                    self.0.append(&mut then_br.0);
                    self.0.append(&mut else_br.0);
                }
                LkStmt::UnboundedLoop { body, .. } => self.0.append(&mut body.0),
                _ => {}
            }
        }
    }
}

/// A certifying proof procedure.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tactic {
    /// Definitional equality.
    Refl,
    /// Decidable propositions.
    Decide,
    /// Discrete linear arithmetic.
    Omega,
    /// Simplification and congruence.
    Simp,
    /// Polynomial normalization.
    Ring,
    /// Linear arithmetic.
    Linarith,
    /// Use a definitionally matching hypothesis.
    Assumption,
}

/// A proof step and the preceding steps its certificate must reference.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofStep {
    /// Prove an intermediate proposition.
    Have {
        /// Claim under the enclosing contract binders.
        proposition: LkExpr,
        /// Certifying procedure.
        tactic: Tactic,
        /// Indices of earlier facts used by the procedure.
        dependencies: Vec<usize>,
    },
    /// Discharge the enclosing goal.
    Tactic {
        /// Certifying procedure.
        tactic: Tactic,
        /// Indices of earlier facts used by the procedure.
        dependencies: Vec<usize>,
    },
}

/// An ordered proof DAG rooted at its conclusion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Derivation {
    /// Steps in dependency order.
    pub steps: Vec<ProofStep>,
    /// Index of the final tactic.
    pub conclusion: usize,
}

/// A function model, its contracts, and its expected control-flow inventory.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LkFnDecl {
    /// Nonempty name segment without dots, whitespace or control characters.
    pub name: String,
    /// Ordered parameters; a capability uses the corresponding numeric owner ID.
    pub params: Vec<(VarId, LkTy)>,
    /// Return shape, including linear leaves.
    pub ret_ty: LkTy,
    /// Entry hypotheses shared by postconditions and refinement.
    pub requires: Vec<LkExpr>,
    /// Ordered postconditions, each checked independently.
    pub ensures: Vec<LkExpr>,
    /// Earlier function of identical signature to equate pointwise under the preconditions.
    pub refines: Option<String>,
    /// Structural checks only, even when the body has no loop.
    pub partial: bool,
    /// Complete producer-supplied site inventory.
    pub expected_sites: BTreeSet<SiteId>,
    /// Complete producer-supplied exit inventory.
    pub expected_exits: BTreeSet<ExitId>,
    /// Structured implementation.
    pub body: LkBody,
    /// One derivation per postcondition, then refinement, or a single defining
    /// equation when neither is present. Empty selects automatic search.
    pub proofs: Vec<Derivation>,
}

/// A collection of function models to verify together.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LkModule {
    /// Declarations in dependency order.
    pub functions: Vec<LkFnDecl>,
}

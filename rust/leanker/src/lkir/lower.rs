// SPDX-License-Identifier: BSD-2-Clause

//! Type-directed elaboration. Only closed, checked definitions leave this layer.

use super::cap::LkReject::{self, TypeError};
use super::ir::*;
use super::prelude::admit;
use super::walk::{ExprEvent, Flow, check_term};
use crate::syntax::{LEVEL_ZERO, intern_dotted_name, intern_name_str};
use crate::{BinderInfo::Default as BI, Environment, ExprId, NameId};
use std::collections::{BTreeMap, HashMap};

pub(super) type Check<T> = Result<T, LkReject>;

// A product handle retains its exact word widths even when its CIC type
// erases them to Nat. Never recursively expand a shared inferred type.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(super) enum Ty {
    Prop,
    Bool,
    Nat,
    BitVec(u16),
    Pair(usize),
}

#[derive(Default)]
struct TyBank {
    ids: HashMap<(Ty, Ty), usize>,
    pairs: Vec<(Ty, Ty, ExprId)>,
}

pub(super) type Value = (Ty, ExprId);
pub(super) type Locals = HashMap<VarId, Value>;

// A scope is a log offset, not a snapshot of all enclosing locals. Reverse
// order restores even repeated shadowing in O(changes) expected time.
struct Bindings {
    vars: Locals,
    undo: Vec<(VarId, Option<Value>)>,
}

impl Bindings {
    fn bind(&mut self, id: VarId, value: Value) {
        self.undo.push((id, self.vars.insert(id, value)));
    }

    fn rewind(&mut self, mark: usize) {
        for (id, old) in self.undo.drain(mark..).rev() {
            if let Some(value) = old {
                self.vars.insert(id, value);
            } else {
                self.vars.remove(&id);
            }
        }
    }
}

#[derive(Clone, Copy)]
pub(super) struct Definition<'a> {
    pub decl: &'a LkFnDecl,
    pub name: NameId,
    pub codomain: ExprId,
    pub application: ExprId,
    pub body: ExprId,
    pub payload: Option<Ty>,
}

#[derive(Default, Clone, Copy)]
pub(super) struct Context {
    pub in_postcondition: bool,
    pub result: Option<Value>,
}

pub(super) struct Model<'a> {
    pub env: &'a mut Environment,
    pub functions: BTreeMap<&'a str, Definition<'a>>,
    pub params: Locals,
    pub domains: Vec<ExprId>,
    types: TyBank,
    next: u32,
    has_loop: bool,
}

impl<'a> Model<'a> {
    pub(super) fn new(env: &'a mut Environment) -> Self {
        Self {
            env,
            functions: BTreeMap::new(),
            params: Locals::new(),
            domains: vec![],
            types: TyBank::default(),
            next: 0,
            has_loop: false,
        }
    }
    fn name(&mut self, s: &str) -> NameId {
        let ns = intern_dotted_name(&mut self.env.names, "LkIR");
        intern_name_str(&mut self.env.names, ns, s)
    }
    fn fresh(&mut self) -> ExprId {
        let id = self.next;
        self.next += 1;
        self.env.exprs.mk_fvar(id)
    }
    pub(super) fn close(&mut self, term: ExprId, params: usize) -> ExprId {
        let vars: Vec<_> = (0..params as u32).collect();
        self.env.exprs.abstract_fvars(term, &vars)
    }
    fn bind(&mut self, mut term: ExprId, lambda: bool) -> ExprId {
        term = self.close(term, self.domains.len());
        for &ty in self.domains.iter().rev() {
            term = if lambda {
                self.env.exprs.mk_lam(0, BI, ty, term)
            } else {
                self.env.exprs.mk_pi(0, BI, ty, term)
            };
        }
        term
    }

    fn pair(&mut self, a: Ty, b: Ty) -> Ty {
        if let Some(&id) = self.types.ids.get(&(a, b)) {
            return Ty::Pair(id);
        }
        let args = [self.ty(a), self.ty(b)];
        let prod = self.app("Prod", &[0, 0], &args);
        let id = self.types.pairs.len();
        self.types.pairs.push((a, b, prod));
        self.types.ids.insert((a, b), id);
        Ty::Pair(id)
    }
    fn ty(&mut self, t: Ty) -> ExprId {
        match t {
            Ty::Prop => self.env.exprs.mk_sort(&self.env.levels, LEVEL_ZERO),
            Ty::Nat | Ty::BitVec(_) => self.app("Nat", &[], &[]),
            Ty::Bool => self.app("Bool", &[], &[]),
            Ty::Pair(id) => self.types.pairs[id].2,
        }
    }
    // Capabilities travel only through Return.caps. Collapse product nodes
    // with a single pure child, retaining both children when both are pure.
    fn payload(&mut self, t: &LkTy) -> Check<Option<Ty>> {
        let mut values = Vec::new();
        // Reverse preorder places both children before their parent, left on top.
        for (t, _) in t.preorder().collect::<Vec<_>>().into_iter().rev() {
            let payload = match t {
                LkTy::Prop => Some(Ty::Prop),
                LkTy::Nat => Some(Ty::Nat),
                LkTy::Bool => Some(Ty::Bool),
                LkTy::BitVec(w @ 1..=128) => Some(Ty::BitVec(*w)),
                LkTy::BitVec(_) => return Err(TypeError),
                LkTy::Cap(_) => None,
                LkTy::Pair(..) => match (values.pop().unwrap(), values.pop().unwrap()) {
                    (Some(l), Some(r)) => Some(self.pair(l, r)),
                    (l, r) => l.or(r),
                },
            };
            values.push(payload);
        }
        Ok(values.pop().unwrap())
    }
    fn pure(&mut self, t: &LkTy) -> Check<Ty> {
        if t.check_shape()? {
            return Err(TypeError);
        }
        self.payload(t)?.ok_or(TypeError)
    }
    fn modulus(&mut self, w: u16) -> ExprId {
        let args = [self.nat(2), self.nat(w.into())];
        self.app("Nat.pow", &[], &args)
    }
    // Only traverse explicit parameter shapes at entry; inferred product
    // DAGs are never expanded for projection, comparison or type lookup.
    fn normalize(&mut self, t: Ty, v: ExprId) -> ExprId {
        let mut work = vec![(t, v, false)];
        let mut values = Vec::new();
        while let Some((ty, value, ready)) = work.pop() {
            let normalized = match ty {
                Ty::BitVec(w) => {
                    let m = self.modulus(w);
                    self.app("Nat.mod", &[], &[value, m])
                }
                Ty::Pair(id) => {
                    let (a, b, _) = self.types.pairs[id];
                    if !ready {
                        let prod = intern_dotted_name(&mut self.env.names, "Prod");
                        let [l, r] = [0, 1].map(|i| self.env.exprs.mk_proj(prod, i, value));
                        work.extend([(ty, value, true), (b, r, false), (a, l, false)]);
                        continue;
                    }
                    let right = values.pop().unwrap();
                    let left = values.pop().unwrap();
                    let args = [self.ty(a), self.ty(b), left, right];
                    self.app("Prod.mk", &[0, 0], &args)
                }
                _ => value,
            };
            values.push(normalized);
        }
        values.pop().unwrap()
    }
    fn binary(&mut self, op: BinOp, (t, a): Value, (u, b): Value) -> Check<Value> {
        use BinOp::*;
        use Ty::*;
        if t != u && !(matches!(op, BvShl | BvShr) && u == Nat) {
            return Err(TypeError);
        }
        let args = &[a, b];
        Ok(match op {
            Eq => {
                let ty = self.ty(t);
                (Prop, self.eq(ty, a, b))
            }
            Beq | Blt | Ble if matches!(t, Nat | BitVec(_)) => {
                let f = match op {
                    Beq => "Nat.beq",
                    Blt => "Nat.blt",
                    _ => "Nat.ble",
                };
                (Bool, self.app(f, &[], args))
            }
            Beq if t == Bool => {
                let ty = self.ty(Bool);
                let no = self.app("Bool.false", &[], &[]);
                let yes = self.app("Bool.true", &[], &[]);
                let not_b = self.select(ty, b, no, yes);
                (Bool, self.select(ty, a, b, not_b))
            }
            Lt | Le if matches!(t, Nat | BitVec(_)) => {
                let f = if op == Lt { "Nat.lt" } else { "Nat.le" };
                (Prop, self.app(f, &[], args))
            }
            And | Or if t == Prop => (
                Prop,
                self.app(if op == And { "And" } else { "Or" }, &[], args),
            ),
            Implies if t == Prop => (Prop, self.env.exprs.mk_pi(0, BI, a, b)),
            And | Or if t == Bool => {
                let ty = self.ty(Bool);
                let (yes, no) = if op == And { (b, a) } else { (a, b) };
                (Bool, self.select(ty, a, yes, no))
            }
            Add | Sub | Mul | Mod if t == Nat => {
                let f = match op {
                    Add => "Nat.add",
                    Sub => "Nat.sub",
                    Mul => "Nat.mul",
                    _ => "Nat.mod",
                };
                (Nat, self.app(f, &[], args))
            }
            _ => {
                let BitVec(w) = t else { return Err(TypeError) };
                let f = match op {
                    BvAdd => "Nat.add",
                    BvSub => "Nat.sub",
                    BvAnd => "Nat.land",
                    BvOr => "Nat.lor",
                    BvXor => "Nat.xor",
                    BvShl => "Nat.shiftLeft",
                    BvShr => "Nat.shiftRight",
                    _ => return Err(TypeError),
                };
                let a = if op == BvSub {
                    let m = self.modulus(w);
                    self.app("Nat.add", &[], &[a, m])
                } else {
                    a
                };
                // Shifting past the word discards every bit. Bound the natural
                // shift before materializing a potentially enormous integer.
                let b = if matches!(op, BvShl | BvShr) {
                    let width = self.nat(w.into());
                    let remaining = self.app("Nat.sub", &[], &[width, b]);
                    self.app("Nat.sub", &[], &[width, remaining])
                } else {
                    b
                };
                let raw = self.app(f, &[], &[a, b]);
                (t, self.normalize(t, raw))
            }
        })
    }
    fn expect(&mut self, vars: &mut Locals, e: &LkExpr, t: Ty) -> Check<ExprId> {
        let (actual, v) = self.expr(vars, e, &Context::default())?;
        (actual == t).then_some(v).ok_or(TypeError)
    }
    pub(super) fn expr(&mut self, vars: &mut Locals, e: &LkExpr, ctx: &Context) -> Check<Value> {
        use LkExpr::*;
        let mut values: Vec<Value> = Vec::new();
        let mut shadowed = Vec::new();
        for event in e.walk() {
            let e = match event {
                ExprEvent::Enter(_) => continue,
                ExprEvent::Bind(var) => {
                    shadowed.push(vars.insert(var, values.pop().unwrap()));
                    continue;
                }
                ExprEvent::Leave(e) => e,
            };
            let value = match e {
                Var(id) => vars.get(id).copied().ok_or(TypeError)?,
                Old(id) if ctx.in_postcondition => self.params.get(id).copied().ok_or(TypeError)?,
                Old(_) => return Err(TypeError),
                Result => ctx.result.ok_or(TypeError)?,
                BoolLit(b) => (
                    Ty::Bool,
                    self.app(if *b { "Bool.true" } else { "Bool.false" }, &[], &[]),
                ),
                NatLit(n) => (Ty::Nat, self.nat(*n)),
                BvLit { width, val } => {
                    let t = self.pure(&LkTy::BitVec(*width))?;
                    let v = self.nat(*val);
                    (t, self.normalize(t, v))
                }
                Unary {
                    op: UnaryOp::Not, ..
                } => {
                    let (t, v) = values.pop().unwrap();
                    match t {
                        Ty::Prop => (t, self.app("Not", &[], &[v])),
                        Ty::Bool => {
                            let ty = self.ty(t);
                            let no = self.app("Bool.false", &[], &[]);
                            let yes = self.app("Bool.true", &[], &[]);
                            (t, self.select(ty, v, no, yes))
                        }
                        _ => return Err(TypeError),
                    }
                }
                BinOp { op, .. } => {
                    let r = values.pop().unwrap();
                    let l = values.pop().unwrap();
                    self.binary(*op, l, r)?
                }
                Let { var, .. } => {
                    if let Some(old) = shadowed.pop().unwrap() {
                        vars.insert(*var, old);
                    } else {
                        vars.remove(var);
                    }
                    // The body value is already on top.
                    continue;
                }
                If { .. } => {
                    let (u, r) = values.pop().unwrap();
                    let (t, l) = values.pop().unwrap();
                    let (Ty::Bool, c) = values.pop().unwrap() else {
                        return Err(TypeError);
                    };
                    if t != u {
                        return Err(TypeError);
                    }
                    let ty = self.ty(t);
                    (t, self.select(ty, c, l, r))
                }
                Pair(..) => {
                    let (u, r) = values.pop().unwrap();
                    let (t, l) = values.pop().unwrap();
                    let args = [self.ty(t), self.ty(u), l, r];
                    (self.pair(t, u), self.app("Prod.mk", &[0, 0], &args))
                }
                Proj { second, .. } => {
                    let (Ty::Pair(id), v) = values.pop().unwrap() else {
                        return Err(TypeError);
                    };
                    let prod = intern_dotted_name(&mut self.env.names, "Prod");
                    (
                        if *second {
                            self.types.pairs[id].1
                        } else {
                            self.types.pairs[id].0
                        },
                        self.env.exprs.mk_proj(prod, (*second).into(), v),
                    )
                }
                Call { function, args } => {
                    let def = *self.functions.get(function.as_str()).ok_or(TypeError)?;
                    let f = def.decl;
                    if f.ret_ty.check_shape()? || f.params.len() != args.len() {
                        return Err(TypeError);
                    }
                    let mut v = self.env.exprs.mk_const(&self.env.levels, def.name, &[]);
                    let start = values.len() - args.len();
                    for ((_, t), (u, a)) in f.params.iter().zip(values.drain(start..)) {
                        if u != self.pure(t)? {
                            return Err(TypeError);
                        }
                        v = self.env.exprs.mk_app(v, a);
                    }
                    (def.payload.ok_or(TypeError)?, v)
                }
            };
            values.push(value);
        }
        Ok(values.pop().unwrap())
    }

    // Lower statements in lexical order, then assemble the result backwards.
    // Both arms start with the same continuation ExprId, never a copied tree.
    fn block(
        &mut self,
        body: &LkBody,
        vars: Locals,
        ret: Option<Ty>,
        fallback: ExprId,
    ) -> Check<ExprId> {
        enum Op {
            Return(ExprId),
            If(ExprId),
            Else,
            EndIf,
        }
        let mut ops = Vec::new();
        let mut bindings = Bindings {
            vars,
            undo: Vec::new(),
        };
        let mut scopes = Vec::new();
        let mut loops = Vec::new();
        for event in body.walk() {
            let stmt = match event {
                Flow::Body(_) => continue,
                Flow::Else => {
                    bindings.rewind(*scopes.last().unwrap());
                    ops.push(Op::Else);
                    continue;
                }
                Flow::EndIf | Flow::EndLoop => {
                    bindings.rewind(scopes.pop().unwrap());
                    if matches!(event, Flow::EndIf) {
                        ops.push(Op::EndIf);
                    } else {
                        // Partial loop bodies are checked but never emitted.
                        ops.truncate(loops.pop().unwrap());
                    }
                    continue;
                }
                Flow::Stmt(stmt) => stmt,
            };
            match stmt {
                LkStmt::Let { dst, ty, value, .. } => {
                    let ty = self.pure(ty)?;
                    let v = self.expect(&mut bindings.vars, value, ty)?;
                    bindings.bind(*dst, (ty, v));
                }
                LkStmt::Return { value, .. } => {
                    let result = match ret {
                        Some(t) => self.expect(&mut bindings.vars, value, t)?,
                        None if matches!(value, LkExpr::NatLit(0)) => self.nat(0),
                        None => return Err(TypeError),
                    };
                    ops.push(Op::Return(result));
                }
                LkStmt::If { cond, .. } => {
                    let c = self.expect(&mut bindings.vars, cond, Ty::Bool)?;
                    scopes.push(bindings.undo.len());
                    ops.push(Op::If(c));
                }
                LkStmt::BoundedFold {
                    dst,
                    state_ty,
                    init,
                    steps,
                    acc_var,
                    idx_var,
                    step_body,
                    ..
                } => {
                    if acc_var == idx_var {
                        return Err(TypeError);
                    }
                    let state_ty = self.pure(state_ty)?;
                    let ty = self.ty(state_ty);
                    let start = self.expect(&mut bindings.vars, init, state_ty)?;
                    let count = self.expect(&mut bindings.vars, steps, Ty::Nat)?;
                    let mark = bindings.undo.len();
                    let first = self.next;
                    bindings.bind(*idx_var, (Ty::Nat, self.fresh()));
                    bindings.bind(*acc_var, (state_ty, self.fresh()));
                    let step = self.expect(&mut bindings.vars, step_body, state_ty)?;
                    bindings.rewind(mark);
                    let step = self.env.exprs.abstract_fvars(step, &[first, first + 1]);
                    let v = self.rec(ty, start, count, step);
                    bindings.bind(*dst, (state_ty, v));
                }
                LkStmt::UnboundedLoop { cond, .. } => {
                    self.has_loop = true;
                    self.expect(&mut bindings.vars, cond, Ty::Bool)?;
                    scopes.push(bindings.undo.len());
                    loops.push(ops.len());
                }
                LkStmt::Unsupported { .. } => return Err(LkReject::Gap),
                LkStmt::AcquireCap { .. }
                | LkStmt::TransferCap { .. }
                | LkStmt::ReleaseCap { .. } => (),
            }
        }
        let mut saved = Vec::new();
        let mut result = fallback;
        let ty = self.ty(ret.unwrap_or(Ty::Nat));
        for op in ops.into_iter().rev() {
            match op {
                Op::Return(v) => result = v,
                Op::EndIf => saved.push(result),
                Op::Else => std::mem::swap(&mut result, saved.last_mut().unwrap()),
                Op::If(c) => result = self.select(ty, c, result, saved.pop().unwrap()),
            }
        }
        Ok(result)
    }
    pub(super) fn define(&mut self, f: &'a LkFnDecl) -> Check<Option<Definition<'a>>> {
        self.params.clear();
        self.domains.clear();
        self.has_loop = false;
        self.next = 0;
        for (var, t) in &f.params {
            if matches!(t, LkTy::Cap(_)) {
                continue;
            }
            let t = self.pure(t)?;
            let ty = self.ty(t);
            self.domains.push(ty);
            let v = self.fresh();
            let v = self.normalize(t, v);
            self.params.insert(*var, (t, v));
        }
        let payload = self.payload(&f.ret_ty)?;
        let codomain = self.ty(payload.unwrap_or(Ty::Nat));
        let fallthrough = self.fresh();
        let body = self.block(&f.body, self.params.clone(), payload, fallthrough)?;
        if f.partial || self.has_loop {
            if !f.requires.is_empty()
                || !f.ensures.is_empty()
                || f.refines.is_some()
                || !f.proofs.is_empty()
            {
                return Err(LkReject::NonTotal);
            }
            return Ok(None);
        }
        let value = self.bind(body, true);
        let ty = self.bind(codomain, false);
        let name = self.name(&f.name);
        check_term(&self.env.exprs, ty, &[])?;
        check_term(&self.env.exprs, value, &[])?;
        admit(self.env, name, ty, Some(value))?;
        let mut application = self.env.exprs.mk_const(&self.env.levels, name, &[]);
        for i in 0..self.domains.len() {
            let arg = self.env.exprs.mk_fvar(i as u32);
            application = self.env.exprs.mk_app(application, arg);
        }
        let def = Definition {
            decl: f,
            name,
            codomain,
            application,
            body,
            payload,
        };
        self.functions.insert(&f.name, def);
        Ok(Some(def))
    }
}

// SPDX-License-Identifier: BSD-2-Clause
//! Checked signatures for the existing abstract `CommRing` solver fixture.

use leanker::syntax::{intern_dotted_name, intern_level_param, intern_level_succ};
use leanker::{BinderInfo, ConstantInfo, DeclKind, Environment, Safety, add_decl_checked};

const EX: BinderInfo = BinderInfo::Default;
const IM: BinderInfo = BinderInfo::Implicit;
const IN: BinderInfo = BinderInfo::InstImplicit;

pub(crate) struct RingFixture<'a> {
    pub(crate) env: &'a mut Environment,
    pub(crate) param: u32,
    u: u32,
    pub(crate) sort: u32,
}

impl<'a> RingFixture<'a> {
    pub(crate) fn seed(env: &'a mut Environment) -> Self {
        let param = intern_dotted_name(&mut env.names, "u");
        let u = intern_level_param(&mut env.levels, param);
        let one = intern_level_succ(&mut env.levels, u);
        let sort = env.exprs.mk_sort(&env.levels, one);
        let mut f = Self {
            env,
            param,
            u,
            sort,
        };
        f.classes();
        f.laws();
        f
    }

    fn app(&mut self, name: &str, levels: &[u32], args: &[u32]) -> u32 {
        let id = intern_dotted_name(&mut self.env.names, name);
        let head = self.env.exprs.mk_const(&self.env.levels, id, levels);
        self.env.exprs.mk_app_many(head, args)
    }

    fn declare(&mut self, name: &str, params: &[u32], binders: &[(BinderInfo, u32)], mut ty: u32) {
        for &(kind, domain) in binders.iter().rev() {
            ty = self.env.exprs.mk_pi(0, kind, domain, ty);
        }
        let name = intern_dotted_name(&mut self.env.names, name);
        add_decl_checked(
            self.env,
            ConstantInfo {
                name,
                level_params: params.to_vec(),
                ty,
                safety: Safety::Safe,
                order_id: 0,
                kind: DeclKind::Axiom,
            },
        )
        .unwrap();
    }

    pub(crate) fn class(&mut self, name: &str, r: u32) -> u32 {
        self.app(name, &[self.u], &[r])
    }

    fn classes(&mut self) {
        let p = [self.param];
        for name in ["Add", "Sub", "Mul", "Neg", "Zero", "One", "CommRing"] {
            self.declare(name, &p, &[(EX, self.sort)], self.sort);
        }
        let levels = ["u1", "u2", "u3"].map(|name| {
            let id = intern_dotted_name(&mut self.env.names, name);
            (id, intern_level_param(&mut self.env.levels, id))
        });
        let ids = levels.map(|(id, _)| id);
        let ls = levels.map(|(_, level)| level);
        let [a, b, c] = ls.map(|level| {
            let l = intern_level_succ(&mut self.env.levels, level);
            self.env.exprs.mk_sort(&self.env.levels, l)
        });
        let [b0, b1, b2] = [0, 1, 2].map(|i| self.env.exprs.mk_bvar(i));
        let carriers = [(IM, a), (IM, b), (IM, c)];
        let ring = self.class("CommRing", b0);
        for (base, hetero, method) in [
            ("Add", "HAdd", "hAdd"),
            ("Sub", "HSub", "hSub"),
            ("Mul", "HMul", "hMul"),
        ] {
            self.declare(hetero, &ids, &[(EX, a), (EX, b), (EX, c)], a);
            let inst = self.class(base, b0);
            let result = self.app(hetero, &[self.u; 3], &[b1; 3]);
            self.declare(
                &format!("inst{hetero}"),
                &p,
                &[(IM, self.sort), (IN, inst)],
                result,
            );
            let inst = self.app(hetero, &ls, &[b2, b1, b0]);
            let operand = self.env.exprs.mk_bvar(3);
            self.declare(
                &format!("{hetero}.{method}"),
                &ids,
                &[
                    carriers[0],
                    carriers[1],
                    carriers[2],
                    (IN, inst),
                    (EX, operand),
                    (EX, operand),
                ],
                operand,
            );
        }
        for base in ["Add", "Sub", "Mul", "Neg", "Zero", "One"] {
            let result = self.class(base, b1);
            self.declare(
                &format!("CommRing.to{base}"),
                &p,
                &[(IM, self.sort), (IN, ring)],
                result,
            );
        }
        let neg = self.class("Neg", b0);
        self.declare("Neg.neg", &p, &[(IM, self.sort), (IN, neg), (EX, b1)], b2);
        let nat = self.app("Nat", &[], &[]);
        self.declare("OfNat", &p, &[(EX, self.sort), (EX, nat)], self.sort);
        let inst = self.app("OfNat", &[self.u], &[b1, b0]);
        self.declare(
            "OfNat.ofNat",
            &p,
            &[(EX, self.sort), (EX, nat), (IN, inst)],
            b2,
        );
        for (base, n) in [("Zero", 0), ("One", 1)] {
            let inst = self.class(base, b0);
            let n = self.env.exprs.intern_nat(leanker::NatLit::Small(n));
            let result = self.app("OfNat", &[self.u], &[b1, n]);
            self.declare(
                &format!("{base}.toOfNat{}", if base == "Zero" { 0 } else { 1 }),
                &p,
                &[(IM, self.sort), (IN, inst)],
                result,
            );
        }
    }

    fn project(&mut self, base: &str, r: u32, cr: u32) -> u32 {
        self.app(&format!("CommRing.to{base}"), &[self.u], &[r, cr])
    }

    fn binary(&mut self, base: &str, method: &str, r: u32, cr: u32, a: u32, b: u32) -> u32 {
        let inst = self.project(base, r, cr);
        let inst = self.app(&format!("instH{base}"), &[self.u], &[r, inst]);
        self.app(
            &format!("H{base}.h{method}"),
            &[self.u; 3],
            &[r, r, r, inst, a, b],
        )
    }

    fn numeral(&mut self, r: u32, cr: u32, n: u64, base: &str) -> u32 {
        let inst = self.project(base, r, cr);
        let inst = self.app(&format!("{base}.toOfNat{n}"), &[self.u], &[r, inst]);
        let n = self.env.exprs.intern_nat(leanker::NatLit::Small(n));
        self.app("OfNat.ofNat", &[self.u], &[r, n, inst])
    }

    fn eq(&mut self, r: u32, a: u32, b: u32) -> u32 {
        let l = intern_level_succ(&mut self.env.levels, self.u);
        self.app("Eq", &[l], &[r, a, b])
    }

    fn laws(&mut self) {
        let b0 = self.env.exprs.mk_bvar(0);
        let ring = self.class("CommRing", b0);
        // In the conclusion, `R` and `cr` are followed by the operand binders.
        macro_rules! law {
            ($name:literal, $arity:literal, $left:tt = $right:tt) => {{
                let [r, cr] = [$arity + 1, $arity].map(|i| self.env.exprs.mk_bvar(i));
                macro_rules! expr {
                    (a) => {
                        self.env.exprs.mk_bvar($arity - 1)
                    };
                    (b) => {
                        self.env.exprs.mk_bvar($arity - 2)
                    };
                    (c) => {
                        self.env.exprs.mk_bvar($arity - 3)
                    };
                    (z) => {
                        self.numeral(r, cr, 0, "Zero")
                    };
                    (o) => {
                        self.numeral(r, cr, 1, "One")
                    };
                    ((N $a:tt)) => {{
                        let a = expr!($a);
                        let inst = self.project("Neg", r, cr);
                        self.app("Neg.neg", &[self.u], &[r, inst, a])
                    }};
                    (($op:ident $a:tt $b:tt)) => {{
                        let a = expr!($a);
                        let b = expr!($b);
                        self.binary(stringify!($op), stringify!($op), r, cr, a, b)
                    }};
                }
                let lhs = expr!($left);
                let rhs = expr!($right);
                let goal = self.eq(r, lhs, rhs);
                let mut binders = vec![(IM, self.sort), (IN, ring)];
                binders.extend((1..=$arity).map(|i| (EX, self.env.exprs.mk_bvar(i))));
                self.declare($name, &[self.param], &binders, goal);
            }};
        }
        law!("add_comm", 2, (Add a b) = (Add b a));
        law!("add_assoc", 3, (Add (Add a b) c) = (Add a (Add b c)));
        law!("zero_add", 1, (Add z a) = a);
        law!("add_zero", 1, (Add a z) = a);
        law!("add_neg_cancel", 1, (Add a (N a)) = z);
        law!("neg_add_cancel", 1, (Add (N a) a) = z);
        law!("sub_eq_add_neg", 2, (Sub a b) = (Add a (N b)));
        law!("neg_add", 2, (N (Add a b)) = (Add (N a) (N b)));
        law!("neg_neg", 1, (N (N a)) = a);
        law!("neg_mul", 2, (N (Mul a b)) = (Mul (N a) b));
        law!("mul_comm", 2, (Mul a b) = (Mul b a));
        law!("mul_assoc", 3, (Mul (Mul a b) c) = (Mul a (Mul b c)));
        law!("one_mul", 1, (Mul o a) = a);
        law!("mul_one", 1, (Mul a o) = a);
        law!("zero_mul", 1, (Mul z a) = z);
        law!("mul_zero", 1, (Mul a z) = z);
        law!("right_distrib", 3, (Mul (Add a b) c) = (Add (Mul a c) (Mul b c)));
    }

    pub(crate) fn goals(&mut self) -> (u32, u32) {
        let [r, cr, a, b] = [3, 2, 1, 0].map(|i| self.env.exprs.mk_bvar(i));
        let apb = self.binary("Add", "Add", r, cr, a, b);
        let amb = self.binary("Sub", "Sub", r, cr, a, b);
        let lhs = self.binary("Mul", "Mul", r, cr, apb, amb);
        let aa = self.binary("Mul", "Mul", r, cr, a, a);
        let bb = self.binary("Mul", "Mul", r, cr, b, b);
        let rhs = self.binary("Sub", "Sub", r, cr, aa, bb);
        let bad = self.binary("Add", "Add", r, cr, aa, bb);
        (self.eq(r, lhs, rhs), self.eq(r, lhs, bad))
    }
}

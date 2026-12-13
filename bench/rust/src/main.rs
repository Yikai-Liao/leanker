// SPDX-License-Identifier: BSD-2-Clause

//! `benchkit.ipc.v1` benchmark worker for `leanker` (`kernel_ndjson_verify`,
//! `kernel_def_eq_whnf`, `lk_python_compile`, `lk_resugar_lift`).

mod benchkit_sdk;

use leanker::syntax::{mk_app, mk_app_many, mk_bvar, mk_const, mk_lam, mk_pi, mk_sort};
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use std::hint::black_box;

use benchkit_sdk::{CaseDef, Kernel, VerifyResult, fnv1a64, run_cli};
use leanker::induct::{RawCtor, RawIndType, declare_inductive};
use leanker::io::lift::{ExtractedDecl, lift_decls_to_python};
use leanker::lang::compile_module_with_masks;
use leanker::{
    BinderInfo, CheckOptions, ConstantInfo, DeclKind, EnvMark, Environment, ExprId, Reducibility,
    Safety, TypeChecker, check_ndjson, check_ndjson_reader,
};

fn build_ndjson_fixture(num_decls: usize) -> Vec<u8> {
    let mut s = String::from(
        "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"u\"}}\n\
         {\"il\":1,\"param\":1}\n\
         {\"il\":2,\"succ\":1}\n\
         {\"ie\":0,\"sort\":2}\n\
         {\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}\n\
         {\"ie\":1,\"bvar\":0}\n\
         {\"ie\":2,\"forallE\":{\"name\":2,\"type\":0,\"body\":0,\"binderInfo\":\"default\"}}\n\
         {\"ie\":3,\"lam\":{\"name\":2,\"type\":0,\"body\":1,\"binderInfo\":\"default\"}}\n",
    );
    let mut next_ie = 4usize;
    for i in 0..num_decls {
        let nm = 3 + i;
        let _ = writeln!(s, "{{\"in\":{nm},\"str\":{{\"pre\":0,\"str\":\"d_{i}\"}}}}");
        if i == 0 {
            let _ = writeln!(
                s,
                "{{\"def\":{{\"name\":{nm},\"levelParams\":[1],\"type\":2,\"value\":3,\"hints\":\"abbrev\",\"safety\":\"safe\",\"all\":[{nm}]}}}}"
            );
        } else {
            let prev_nm = nm - 1;
            let c_ie = next_ie;
            let app_ie = next_ie + 1;
            let lam_ie = next_ie + 2;
            next_ie += 3;
            let _ = writeln!(
                s,
                "{{\"ie\":{c_ie},\"const\":{{\"name\":{prev_nm},\"us\":[1]}}}}"
            );
            let _ = writeln!(s, "{{\"ie\":{app_ie},\"app\":{{\"fn\":{c_ie},\"arg\":1}}}}");
            let _ = writeln!(
                s,
                "{{\"ie\":{lam_ie},\"lam\":{{\"name\":2,\"type\":0,\"body\":{app_ie},\"binderInfo\":\"default\"}}}}"
            );
            let _ = writeln!(
                s,
                "{{\"def\":{{\"name\":{nm},\"levelParams\":[1],\"type\":2,\"value\":{lam_ie},\"hints\":{{\"regular\":{i}}},\"safety\":\"safe\",\"all\":[{nm}]}}}}"
            );
        }
    }
    s.into_bytes()
}

struct NdjsonVerifyKernel {
    use_reader: bool,
    payload: Vec<u8>,
    last_consts: usize,
}

impl Kernel for NdjsonVerifyKernel {
    fn run_batch(&mut self, batch: usize) {
        let opts = CheckOptions {
            jobs: 1,
            ..CheckOptions::default()
        };
        for _ in 0..batch {
            let rep = if self.use_reader {
                check_ndjson_reader(std::io::Cursor::new(black_box(&self.payload)), &opts)
                    .expect("ndjson reader verify")
            } else {
                check_ndjson(black_box(&self.payload), &opts).expect("ndjson verify")
            };
            self.last_consts = black_box(rep.constants);
        }
    }

    fn verify(&mut self, batch: usize) -> VerifyResult {
        self.run_batch(batch.max(1));
        let ok = self.last_consts >= 32;
        VerifyResult {
            ok,
            digest: self.last_consts as u64,
            aux: BTreeMap::new(),
            peak_extra_bytes: None,
            error: if ok {
                String::new()
            } else {
                "unexpected constant count".to_owned()
            },
        }
    }
}

struct DefEqWhnfKernel {
    env: Environment,
    pairs: Vec<(ExprId, ExprId)>,
    last_ok: u64,
}

impl DefEqWhnfKernel {
    fn new(depth: usize) -> Self {
        let bytes = build_ndjson_fixture(depth.max(4));
        let mut sess = leanker::ImporterSession::new();
        sess.ingest_ndjson(
            &bytes,
            &CheckOptions {
                jobs: 1,
                ..CheckOptions::default()
            },
        )
        .expect("seed whnf env");
        let mut env = sess.env;
        let sort1 = mk_sort(&mut env.exprs, &env.levels, leanker::syntax::LEVEL_ONE);
        let mut pairs = Vec::with_capacity(depth);
        for i in 0..depth {
            let nm = leanker::syntax::intern_dotted_name(
                &mut env.names,
                &format!("d_{}", i % depth.max(4)),
            );
            let f = mk_const(
                &mut env.exprs,
                &env.levels,
                nm,
                &[leanker::syntax::LEVEL_ONE],
            );
            let lhs = mk_app(&mut env.exprs, f, sort1);
            pairs.push((lhs, sort1));
        }
        env.seal_shared();
        Self {
            env,
            pairs,
            last_ok: 0,
        }
    }
}

impl Kernel for DefEqWhnfKernel {
    fn run_batch(&mut self, batch: usize) {
        for _ in 0..batch {
            let mut tc = TypeChecker::new(&self.env);
            let mut acc = 0u64;
            for &(a, b) in &self.pairs {
                if tc.is_def_eq(black_box(a), black_box(b)).expect("def_eq") {
                    acc += 1;
                }
            }
            self.last_ok = black_box(acc);
        }
    }

    fn verify(&mut self, batch: usize) -> VerifyResult {
        self.run_batch(batch.max(1));
        let ok = self.last_ok == self.pairs.len() as u64;
        VerifyResult {
            ok,
            digest: self.last_ok,
            aux: BTreeMap::new(),
            peak_extra_bytes: None,
            error: String::new(),
        }
    }
}

fn seed_eq_and_nat_env() -> Environment {
    let mut env = Environment::new();
    // 1. Nat : Type 0 := zero | succ(n : Nat)
    let nat_id = env.wk.nat;
    let zero_id = env.wk.nat_zero;
    let succ_id = env.wk.nat_succ;
    let type0 = mk_sort(&mut env.exprs, &env.levels, leanker::syntax::LEVEL_ONE);
    let nat_c = mk_const(&mut env.exprs, &env.levels, nat_id, &[]);
    let succ_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Default, nat_c, nat_c);
    declare_inductive(
        &mut env,
        vec![RawIndType {
            name: nat_id,
            level_params: Vec::new(),
            ty: type0,
            num_params: 0,
            num_indices: 0,
            all: vec![nat_id],
            ctors: vec![zero_id, succ_id],
            num_nested: 0,
            is_rec: true,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![
            RawCtor {
                name: zero_id,
                level_params: Vec::new(),
                ty: nat_c,
                induct: nat_id,
                cidx: 0,
                num_params: 0,
                num_fields: 0,
                unsafe_decl: false,
            },
            RawCtor {
                name: succ_id,
                level_params: Vec::new(),
                ty: succ_ty,
                induct: nat_id,
                cidx: 1,
                num_params: 0,
                num_fields: 1,
                unsafe_decl: false,
            },
        ],
    )
    .expect("declare Nat");

    // 2. Eq.{u} : {α : Sort u} -> α -> α -> Prop
    let u_nm = leanker::syntax::intern_dotted_name(&mut env.names, "u");
    let u_lvl = leanker::syntax::intern_level_param(&mut env.levels, u_nm);
    let sort_u = mk_sort(&mut env.exprs, &env.levels, u_lvl);
    let prop = mk_sort(&mut env.exprs, &env.levels, leanker::syntax::LEVEL_ZERO);
    let eq_id = leanker::syntax::intern_dotted_name(&mut env.names, "Eq");
    let eq_refl_id = leanker::syntax::intern_dotted_name(&mut env.names, "Eq.refl");
    let b0 = mk_bvar(&mut env.exprs, 0);
    let b1 = mk_bvar(&mut env.exprs, 1);
    let p_rhs = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b1, prop);
    let p_lhs = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b0, p_rhs);
    let eq_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Implicit, sort_u, p_lhs);
    let eq_c = mk_const(&mut env.exprs, &env.levels, eq_id, &[u_lvl]);
    let refl_ret = mk_app_many(&mut env.exprs, eq_c, &[b1, b0, b0]);
    let refl_inner = mk_pi(&mut env.exprs, 0, BinderInfo::Default, b0, refl_ret);
    let refl_ty = mk_pi(&mut env.exprs, 0, BinderInfo::Implicit, sort_u, refl_inner);
    declare_inductive(
        &mut env,
        vec![RawIndType {
            name: eq_id,
            level_params: vec![u_nm],
            ty: eq_ty,
            num_params: 2,
            num_indices: 1,
            all: vec![eq_id],
            ctors: vec![eq_refl_id],
            num_nested: 0,
            is_rec: false,
            is_reflexive: false,
            unsafe_decl: false,
        }],
        vec![RawCtor {
            name: eq_refl_id,
            level_params: vec![u_nm],
            ty: refl_ty,
            induct: eq_id,
            cidx: 0,
            num_params: 2,
            num_fields: 0,
            unsafe_decl: false,
        }],
    )
    .expect("declare Eq");
    env
}

const BENCH_PY_MOD_8: &str = r#"
import leanker as lk

class Pair[T](lk.Struct):
    first: T
    second: T

type Bit = ZeroBit | OneBit

def flip_bit(b: Bit) -> Bit:
    match b:
        case ZeroBit:
            return OneBit
        case OneBit:
            return ZeroBit

def make_nat_pair(x: lk.Nat) -> Pair[lk.Nat]:
    return Pair(x, x)

@lk.prop
def PairFstEqSnd(x: lk.Nat) -> lk.Prop:
    return make_nat_pair(x).first == make_nat_pair(x).second

@lk.theorem(implements=PairFstEqSnd)
def pair_fst_eq_snd(x: lk.Nat) -> lk.Prop:
    return lk.refl()

@lk.theorem
def flip_flip_zero() -> lk.Prop:
    assert flip_bit(flip_bit(ZeroBit)) == ZeroBit, lk.refl()

@lk.theorem
def simp_trans_chain(a: lk.Nat, b: lk.Nat, c: lk.Nat) -> lk.Prop:
    lk.requires(h1=a == b, h2=b == c)
    assert a == c, lk.simp()
"#;

struct PythonCompileKernel {
    env: Environment,
    mark: EnvMark,
    last_compiled: usize,
}

impl PythonCompileKernel {
    fn new() -> Self {
        let mut env = seed_eq_and_nat_env();
        let mark = env.checkpoint();
        Self {
            env,
            mark,
            last_compiled: 0,
        }
    }
}

impl Kernel for PythonCompileKernel {
    fn run_batch(&mut self, batch: usize) {
        let mut masks = HashMap::new();
        for _ in 0..batch {
            masks.clear();
            let rep =
                compile_module_with_masks(&mut self.env, &mut masks, black_box(BENCH_PY_MOD_8))
                    .expect("compile bench python");
            self.last_compiled = black_box(rep.compiled_constants.len());
            self.env.rollback(&self.mark);
        }
    }

    fn verify(&mut self, batch: usize) -> VerifyResult {
        self.run_batch(batch.max(1));
        let ok = self.last_compiled == 8;
        VerifyResult {
            ok,
            digest: self.last_compiled as u64,
            aux: BTreeMap::new(),
            peak_extra_bytes: None,
            error: String::new(),
        }
    }
}

struct ResugarLiftKernel {
    env: Environment,
    decls: Vec<ExtractedDecl>,
    last_digest: u64,
}

impl ResugarLiftKernel {
    fn new(count: usize) -> Self {
        let mut env = seed_eq_and_nat_env();
        let nat_c = mk_const(&mut env.exprs, &env.levels, env.wk.nat, &[]);
        let b0 = mk_bvar(&mut env.exprs, 0);
        let ty = mk_pi(&mut env.exprs, 0, BinderInfo::Default, nat_c, nat_c);
        let mut decls = Vec::with_capacity(count);
        for i in 0..count {
            let nm = leanker::syntax::intern_dotted_name(&mut env.names, &format!("lift_fn_{i}"));
            let mut body = b0;
            for _ in 0..(i % 4 + 1) {
                let succ = mk_const(&mut env.exprs, &env.levels, env.wk.nat_succ, &[]);
                body = mk_app(&mut env.exprs, succ, body);
            }
            let val = mk_lam(&mut env.exprs, 0, BinderInfo::Default, nat_c, body);
            let info = ConstantInfo {
                name: nm,
                level_params: Vec::new(),
                ty,
                safety: Safety::Safe,
                order_id: 0,
                kind: DeclKind::Def {
                    value: Some(val),
                    reducibility: Reducibility::Regular(1),
                },
            };
            env.insert(info.clone()).expect("insert lift_fn");
            decls.push(ExtractedDecl {
                info,
                value: Some(val),
            });
        }
        Self {
            env,
            decls,
            last_digest: 0,
        }
    }
}

impl Kernel for ResugarLiftKernel {
    fn run_batch(&mut self, batch: usize) {
        for _ in 0..batch {
            let py = lift_decls_to_python(black_box(&self.env), black_box(&self.decls));
            self.last_digest = black_box(fnv1a64(py.as_bytes()));
        }
    }

    fn verify(&mut self, batch: usize) -> VerifyResult {
        self.run_batch(batch.max(1));
        VerifyResult {
            ok: self.last_digest != 0,
            digest: self.last_digest,
            aux: BTreeMap::new(),
            peak_extra_bytes: None,
            error: String::new(),
        }
    }
}

fn main() {
    let cases = vec![
        CaseDef {
            id: "kernel_ndjson_verify/scale=decls_32@serial".to_owned(),
            operation: "kernel_ndjson_verify".to_owned(),
            axes: BTreeMap::from([("scale".to_owned(), "decls_32".to_owned())]),
            work_units: 32,
            unit: "items".to_owned(),
            columns: vec!["leanker/serial".to_owned(), "reader/serial".to_owned()],
            prepare: Box::new(|impl_id, _seed| {
                Ok(Box::new(NdjsonVerifyKernel {
                    use_reader: impl_id.starts_with("reader"),
                    payload: build_ndjson_fixture(32),
                    last_consts: 0,
                }))
            }),
        },
        CaseDef {
            id: "kernel_def_eq_whnf/scale=depth_32@serial".to_owned(),
            operation: "kernel_def_eq_whnf".to_owned(),
            axes: BTreeMap::from([("scale".to_owned(), "depth_32".to_owned())]),
            work_units: 32,
            unit: "ops".to_owned(),
            columns: vec!["leanker/serial".to_owned()],
            prepare: Box::new(|_impl_id, _seed| Ok(Box::new(DefEqWhnfKernel::new(32)))),
        },
        CaseDef {
            id: "lk_python_compile/scale=mod_8@serial".to_owned(),
            operation: "lk_python_compile".to_owned(),
            axes: BTreeMap::from([("scale".to_owned(), "mod_8".to_owned())]),
            work_units: 8,
            unit: "items".to_owned(),
            columns: vec!["leanker/serial".to_owned()],
            prepare: Box::new(|_impl_id, _seed| Ok(Box::new(PythonCompileKernel::new()))),
        },
        CaseDef {
            id: "lk_resugar_lift/scale=decls_16@serial".to_owned(),
            operation: "lk_resugar_lift".to_owned(),
            axes: BTreeMap::from([("scale".to_owned(), "decls_16".to_owned())]),
            work_units: 16,
            unit: "items".to_owned(),
            columns: vec!["leanker/serial".to_owned()],
            prepare: Box::new(|_impl_id, _seed| Ok(Box::new(ResugarLiftKernel::new(16)))),
        },
    ];
    std::process::exit(run_cli(&cases, "rustc", "-C opt-level=3"));
}

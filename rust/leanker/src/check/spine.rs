// SPDX-License-Identifier: BSD-2-Clause

//! Checker spine operations. Errors and resource limits retain the public checker contract.

use stria::{hash_u32x2, hash_u64_pair};

use crate::nbe::val::{Clo, DUMMY_VAL, EMPTY_VENV, NONE, VT_PI, Val, ValEnvId, ValId, pack_u64};
use crate::nbe::{ID_LEVEL_SUB, LevelSubId};
use crate::syntax::expr::{ExprId, TAG_CONST, TAG_LAM, TAG_PI};

use crate::check::context::{Mode, R, Subst, TypeChecker, flow_inc, guard_stack, vtry};

impl<'env> TypeChecker<'env> {
    #[inline(always)]
    pub(crate) fn check_arg(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        a: ExprId,
        dom: ValId,
        msg: &'static str,
    ) -> bool {
        match self.check_term(env, sub, a, dom) {
            Ok(true) => true,
            Ok(false) => {
                self.fail_val(msg);
                false
            }
            Err(_) => false,
        }
    }

    pub(crate) fn check_term(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        a: ExprId,
        want: ValId,
    ) -> R<bool> {
        flow_inc!(self, CHECK_TERM_CALLS);
        if (self.entry(a).w0 & 0xF) as u8 == TAG_LAM {
            let pw = if (self.s.bank.raw(want).0[0] & 7) == VT_PI {
                want
            } else {
                let w = self.whnf_val_raw(want);
                if w == NONE {
                    flow_inc!(self, CHECK_ERR);
                    return Err(self.last_stop);
                }
                w
            };
            if (self.s.bank.raw(pw).0[0] & 7) == VT_PI {
                flow_inc!(self, CHECK_LAM_PI);
                return self.check_lam(env, sub, a, pw);
            }
        }
        let at = self.infer_raw(env, sub, a, Mode::Check);
        if at == NONE {
            flow_inc!(self, CHECK_ERR);
            return Err(self.last_stop);
        }
        if at == want {
            flow_inc!(self, CHECK_PTR_EQ_HIT);
            return Ok(true);
        }
        flow_inc!(self, CHECK_DEF_EQ_ENTERED);
        self.def_eq_val(at, want, true)
    }
    pub(crate) fn infer_spine(
        &mut self,
        env: ValEnvId,
        sub: LevelSubId,
        head_e: ExprId,
        rev_args: &[ExprId],
        mode: Mode,
    ) -> ValId {
        let he = self.entry(head_e);
        let htag = (he.w0 & 0xF) as u8;
        let (mut ft, rest) = if htag == TAG_CONST {
            let ls = self
                .s
                .const_lslice(&self.exprs, &self.env.levels, sub, head_e, he);
            (vtry!(self.infer_const(he.w1, ls).unwrap_or(NONE)), rev_args)
        } else if mode == Mode::Check && htag == TAG_LAM {
            let (&first_arg, tail) = rev_args.split_last().expect("non-empty spine");
            let dom = vtry!(self.eval_checked_dom_raw(env, sub, he.w1));
            if !self.check_arg(
                env,
                sub,
                first_arg,
                dom,
                "application argument type mismatch",
            ) {
                return NONE;
            }
            let uses0 = Clo::from_binder(env, sub, he.w2, he.w0, true).uses_b0;
            let av = if uses0 {
                Some(vtry!(self.eval_raw(env, sub, first_arg)))
            } else {
                None
            };
            let saved = self.binder_depth;
            let x = self.binder_local(dom);
            let li = (self.s.bank.raw(x).0[0] >> 32) as usize;
            let (uid, env1) = (self.s.bank.locals[li].0, self.s.push_env(env, x));
            let t = self.infer_raw(env1, sub, he.w2, Mode::Check);
            self.binder_depth = saved;
            if t == NONE {
                return NONE;
            }
            let rt = match av {
                Some(v) => vtry!(self.run_zeta(Subst::One(uid, v), t).unwrap_or(NONE)),
                None => t,
            };
            (rt, tail)
        } else {
            (vtry!(self.infer_raw(env, sub, head_e, mode)), rev_args)
        };
        let mut idx = rest.len();
        while idx > 0 {
            idx -= 1;
            let a = rest[idx];
            if (self.s.bank.raw(ft).0[0] & 7) != VT_PI {
                ft = vtry!(self.whnf_val_raw(ft));
            }
            let Val::Pi(dom, c) = self.s.bank.decode(ft) else {
                return self.fail_val("function expected in application");
            };
            if mode == Mode::Check
                && !self.check_arg(env, sub, a, dom, "application argument type mismatch")
            {
                return NONE;
            }
            let mut cur_x = if c.uses_b0 {
                vtry!(self.eval_raw(env, sub, a))
            } else {
                DUMMY_VAL
            };
            let c_cod = self.s.bank.memo(ft).whnf_core;
            if c_cod != NONE {
                ft = c_cod;
                continue;
            }
            if !c.uses_b0 {
                if !is_open(ft) && !self.deriving {
                    ft = vtry!(self.inst_pi_const_miss(ft, c));
                    continue;
                }
            } else {
                let h = hash_u32x2(ft, cur_x);
                if let Some(v) = self.s.get_inst_pi(h, ft, cur_x) {
                    ft = v;
                    continue;
                }
                let can_fuse = idx > 0
                    && !c.typed
                    && (self.entry(c.body).w0 & 0xF) as u8 == TAG_PI
                    && self.s.should_fuse_pi(ft, cur_x, h);
                if !can_fuse {
                    ft = vtry!(self.inst_pi_miss(ft, c, cur_x, h));
                    continue;
                }
            }
            if idx > 0 && !c.typed && (self.entry(c.body).w0 & 0xF) as u8 == TAG_PI {
                let mut capture = c.env;
                let mut pi_e = c.body;
                loop {
                    let pi_ent = self.entry(pi_e);
                    capture = if (pi_ent.w0 >> 8) == 0 {
                        EMPTY_VENV
                    } else {
                        self.s.push_env(capture, cur_x)
                    };
                    let next_dom = vtry!(self.eval_raw(capture, c.sub, pi_ent.w1));
                    idx -= 1;
                    let next_a = rest[idx];
                    if mode == Mode::Check
                        && !self.check_arg(
                            env,
                            sub,
                            next_a,
                            next_dom,
                            "application argument type mismatch",
                        )
                    {
                        return NONE;
                    }
                    let uses0 =
                        (pi_ent.w0 & ((crate::syntax::expr::FLAG_BODY_B0 as u32) << 4)) != 0;
                    cur_x = if uses0 {
                        vtry!(self.eval_raw(env, sub, next_a))
                    } else {
                        DUMMY_VAL
                    };
                    let next_body = pi_ent.w2;
                    let more_pi = idx > 0 && (self.entry(next_body).w0 & 0xF) as u8 == TAG_PI;
                    if !more_pi {
                        let end_env = if (self.entry(next_body).w0 >> 8) == 0 {
                            EMPTY_VENV
                        } else {
                            self.s.push_env(capture, cur_x)
                        };
                        ft = vtry!(self.eval_raw(end_env, c.sub, next_body));
                        break;
                    }
                    pi_e = next_body;
                }
            } else {
                ft = vtry!(self.inst_pi_raw(ft, c, cur_x));
            }
        }
        ft
    }

    #[inline(never)]
    pub(crate) fn check_lam(
        &mut self,
        env: ValEnvId,
        mut sub: LevelSubId,
        le: ExprId,
        want: ValId,
    ) -> R<bool> {
        guard_stack!(self, |tc| tc.check_lam(env, sub, le, want));
        let lw0 = self.entry(le).w0;
        if (lw0 & 0x20) == 0 {
            sub = ID_LEVEL_SUB;
        }
        let k_env = if (lw0 & 0xFFFF_FF10) == 0 {
            EMPTY_VENV
        } else {
            env
        };
        let key = [le, sub, k_env, want];
        let h = hash_u64_pair(pack_u64(le, sub), pack_u64(k_env, want));
        if self.s.checked_lam.get_with_hash(h, key) == Some(true) {
            return Ok(true);
        }
        let ok = self.with_depth(|tc| {
            let (mut cur_env, mut cur_e, mut cur_want) = (env, le, want);
            loop {
                let ce = tc.entry(cur_e);
                if (ce.w0 & 0xF) as u8 != TAG_LAM {
                    break;
                }
                let pw = if (tc.s.bank.raw(cur_want).0[0] & 7) == VT_PI {
                    cur_want
                } else {
                    tc.whnf_val(cur_want)?
                };
                let Val::Pi(d, c) = tc.s.bank.decode(pw) else {
                    cur_want = pw;
                    break;
                };
                tc.tick()?;
                let dom = {
                    let v = tc.eval_checked_dom_raw(cur_env, sub, ce.w1);
                    tc.ok_val(v)?
                };
                if dom != d && !tc.def_eq_val(dom, d, true)? {
                    return Ok(false);
                }
                let x = tc.binder_local(dom);
                (cur_env, cur_want, cur_e) =
                    (tc.s.push_env(cur_env, x), tc.inst_pi(pw, c, x)?, ce.w2);
            }
            tc.check_term(cur_env, sub, cur_e, cur_want)
        })?;
        if ok {
            self.s.checked_lam.insert_with_hash(h, key, true);
        }
        Ok(ok)
    }
}

use crate::nbe::val::is_open;

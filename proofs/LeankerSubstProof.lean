-- SPDX-License-Identifier: BSD-2-Clause
namespace LeankerProof

inductive Expr where
  | bvar  : Nat → Expr
  | fvar  : Nat → Expr
  | sort  : Nat → Expr
  | const : Nat → Expr
  | app   : Expr → Expr → Expr
  | lam   : Expr → Expr → Expr
  | pi    : Expr → Expr → Expr
  | letE  : Expr → Expr → Expr → Expr
  | proj  : Nat → Expr → Expr
  | subst : Expr → List Expr → Expr
  deriving Repr

def bvarRange : Expr → Nat
  | .bvar i       => i + 1
  | .fvar _       => 0
  | .sort _       => 0
  | .const _      => 0
  | .app f a      => max (bvarRange f) (bvarRange a)
  | .lam ty b     => max (bvarRange ty) (bvarRange b - 1)
  | .pi ty b      => max (bvarRange ty) (bvarRange b - 1)
  | .letE ty v b  => max (max (bvarRange ty) (bvarRange v)) (bvarRange b - 1)
  | .proj _ s     => bvarRange s
  | .subst _ _    => 0

def RawSyntax : Expr → Prop
  | .bvar _ | .fvar _ | .sort _ | .const _ => True
  | .app f a      => RawSyntax f ∧ RawSyntax a
  | .lam ty b     => RawSyntax ty ∧ RawSyntax b
  | .pi ty b      => RawSyntax ty ∧ RawSyntax b
  | .letE ty v b  => RawSyntax ty ∧ RawSyntax v ∧ RawSyntax b
  | .proj _ s     => RawSyntax s
  | .subst _ _    => False

def NoNestedSubst : Expr → Prop
  | .bvar _ | .fvar _ | .sort _ | .const _ => True
  | .app f a      => NoNestedSubst f ∧ NoNestedSubst a
  | .lam ty b     => NoNestedSubst ty ∧ NoNestedSubst b
  | .pi ty b      => NoNestedSubst ty ∧ NoNestedSubst b
  | .letE ty v b  => NoNestedSubst ty ∧ NoNestedSubst v ∧ NoNestedSubst b
  | .proj _ s     => NoNestedSubst s
  | .subst e σ    => RawSyntax e ∧ ∀ v ∈ σ, bvarRange v = 0 ∧ NoNestedSubst v

def EnvValid (σ : List Expr) : Prop :=
  ∀ v ∈ σ, bvarRange v = 0 ∧ NoNestedSubst v

theorem rawSyntax_implies_noNested {e : Expr} (h : RawSyntax e) : NoNestedSubst e :=
  match e with
  | .bvar _ | .fvar _ | .sort _ | .const _ => by simp [NoNestedSubst]
  | .app f a => by
    simp [NoNestedSubst, @rawSyntax_implies_noNested f h.1, @rawSyntax_implies_noNested a h.2]
  | .lam ty b => by
    simp [NoNestedSubst, @rawSyntax_implies_noNested ty h.1, @rawSyntax_implies_noNested b h.2]
  | .pi ty b => by
    simp [NoNestedSubst, @rawSyntax_implies_noNested ty h.1, @rawSyntax_implies_noNested b h.2]
  | .letE ty v b => by
    simp [NoNestedSubst, @rawSyntax_implies_noNested ty h.1,
          @rawSyntax_implies_noNested v h.2.1, @rawSyntax_implies_noNested b h.2.2]
  | .proj _ s => by
    simp [NoNestedSubst, @rawSyntax_implies_noNested s h]
  | .subst _ _ => nomatch h

def envLookup (σ : List Expr) (idx : Nat) : Expr :=
  if h : idx < σ.length then
    σ[σ.length - 1 - idx]'(by omega)
  else
    .bvar (idx - σ.length)

def mkSubst (inner : Expr) (σ : List Expr) : Expr :=
  if σ.isEmpty || bvarRange inner == 0 then
    inner
  else match inner with
    | .bvar idx => envLookup σ idx
    | .subst _ _ => inner
    | _ => .subst inner σ

theorem mkSubst_noNested (e : Expr) (σ : List Expr)
    (hRaw : RawSyntax e) (hEnv : EnvValid σ) : NoNestedSubst (mkSubst e σ) := by
  unfold mkSubst
  split
  · exact rawSyntax_implies_noNested hRaw
  · rename_i hCond
    cases e with
    | bvar idx =>
      dsimp only
      unfold envLookup
      split
      · exact (hEnv _ (List.getElem_mem _)).2
      · simp [NoNestedSubst]
    | subst _ _ => exact False.elim hRaw
    | fvar _ | sort _ | const _ => simp [bvarRange] at hCond
    | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ =>
      dsimp only
      simp [NoNestedSubst]
      exact ⟨hRaw, hEnv⟩

theorem mkSubst_closed (e : Expr) (σ : List Expr)
    (hRaw : RawSyntax e) (hBound : bvarRange e ≤ σ.length) (hEnv : EnvValid σ) :
    bvarRange (mkSubst e σ) = 0 := by
  unfold mkSubst
  split
  · rename_i hCond
    cases hEmpty : σ.isEmpty with
    | true =>
      have hLen : σ.length = 0 := List.isEmpty_iff.mp hEmpty |>.symm ▸ rfl
      omega
    | false =>
      simp only [hEmpty, Bool.false_or, beq_iff_eq] at hCond
      exact hCond
  · cases e with
    | bvar idx =>
      have hlt : idx < σ.length := by
        simp [bvarRange] at hBound
        omega
      unfold envLookup
      simp only [hlt, ↓reduceDIte]
      exact (hEnv _ (List.getElem_mem _)).1
    | subst _ _ => exact False.elim hRaw
    | fvar _ | sort _ | const _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ => rfl

def instantiateRevAt (e : Expr) (σ : List Expr) (off : Nat) : Expr :=
  if bvarRange e ≤ off then
    e
  else match e with
    | .bvar idx =>
      if idx < off then .bvar idx
      else
        let rel := idx - off
        if h : rel < σ.length then σ[σ.length - 1 - rel]'(by omega)
        else .bvar (idx - σ.length)
    | .fvar x       => .fvar x
    | .sort u       => .sort u
    | .const c      => .const c
    | .app f a      => .app (instantiateRevAt f σ off) (instantiateRevAt a σ off)
    | .lam ty b     => .lam (instantiateRevAt ty σ off) (instantiateRevAt b σ (off + 1))
    | .pi ty b      => .pi (instantiateRevAt ty σ off) (instantiateRevAt b σ (off + 1))
    | .letE ty v b  => .letE (instantiateRevAt ty σ off) (instantiateRevAt v σ off) (instantiateRevAt b σ (off + 1))
    | .proj i s     => .proj i (instantiateRevAt s σ off)
    | .subst inner env => instantiateRevAt inner env off

def denote : Expr → Expr
  | .bvar i       => .bvar i
  | .fvar x       => .fvar x
  | .sort u       => .sort u
  | .const c      => .const c
  | .app f a      => .app (denote f) (denote a)
  | .lam ty b     => .lam (denote ty) (denote b)
  | .pi ty b      => .pi (denote ty) (denote b)
  | .letE ty v b  => .letE (denote ty) (denote v) (denote b)
  | .proj i s     => .proj i (denote s)
  | .subst inner σ => instantiateRevAt inner (σ.map denote) 0

theorem denote_raw_eq {e : Expr} (hRaw : RawSyntax e) : denote e = e :=
  match e with
  | .bvar _ | .fvar _ | .sort _ | .const _ => by simp [denote]
  | .app f a => by simp [denote, @denote_raw_eq f hRaw.1, @denote_raw_eq a hRaw.2]
  | .lam ty b => by simp [denote, @denote_raw_eq ty hRaw.1, @denote_raw_eq b hRaw.2]
  | .pi ty b => by simp [denote, @denote_raw_eq ty hRaw.1, @denote_raw_eq b hRaw.2]
  | .letE ty v b =>
    by simp [denote, @denote_raw_eq ty hRaw.1, @denote_raw_eq v hRaw.2.1, @denote_raw_eq b hRaw.2.2]
  | .proj _ s => by simp [denote, @denote_raw_eq s hRaw]
  | .subst _ _ => nomatch hRaw

theorem instantiateRevAt_empty (e : Expr) (off : Nat) (hRaw : RawSyntax e) :
    instantiateRevAt e [] off = e :=
  match e, hRaw with
  | .bvar _, _ => by
    unfold instantiateRevAt
    split
    · rfl
    · simp
  | .fvar _, _ | .sort _, _ | .const _, _ => by
    unfold instantiateRevAt; split <;> rfl
  | .app f a, hRaw => by
    unfold instantiateRevAt
    split
    · rfl
    · simp [instantiateRevAt_empty f off hRaw.1, instantiateRevAt_empty a off hRaw.2]
  | .lam ty b, hRaw => by
    unfold instantiateRevAt
    split
    · rfl
    · simp [instantiateRevAt_empty ty off hRaw.1, instantiateRevAt_empty b (off + 1) hRaw.2]
  | .pi ty b, hRaw => by
    unfold instantiateRevAt
    split
    · rfl
    · simp [instantiateRevAt_empty ty off hRaw.1, instantiateRevAt_empty b (off + 1) hRaw.2]
  | .letE ty v b, hRaw => by
    unfold instantiateRevAt
    split
    · rfl
    · simp [instantiateRevAt_empty ty off hRaw.1, instantiateRevAt_empty v off hRaw.2.1,
            instantiateRevAt_empty b (off + 1) hRaw.2.2]
  | .proj _ s, hRaw => by
    unfold instantiateRevAt
    split
    · rfl
    · simp [instantiateRevAt_empty s off hRaw]
  | .subst _ _, hRaw => nomatch hRaw

theorem denote_mkSubst_eq_instantiateRev (e : Expr) (σ : List Expr) (hRaw : RawSyntax e) :
    denote (mkSubst e σ) = instantiateRevAt e (σ.map denote) 0 := by
  unfold mkSubst
  split
  · rename_i hCond
    cases hEmpty : σ.isEmpty with
    | true =>
      have hNil : σ = [] := List.isEmpty_iff.mp hEmpty
      subst hNil
      simp [denote_raw_eq hRaw, instantiateRevAt_empty e 0 hRaw]
    | false =>
      simp only [hEmpty, Bool.false_or, beq_iff_eq] at hCond
      unfold instantiateRevAt
      have hLe : bvarRange e ≤ 0 := by omega
      simp [hLe, denote_raw_eq hRaw]
  · rename_i hCond
    cases e with
    | bvar idx =>
      have hNotZero : ¬ (bvarRange (.bvar idx) ≤ 0) := by simp [bvarRange]
      simp only [instantiateRevAt, hNotZero, ↓reduceIte, Nat.not_lt_zero, Nat.sub_zero, List.length_map]
      unfold envLookup
      split
      · simp
      · simp [denote]
    | subst _ _ => exact False.elim hRaw
    | fvar _ | sort _ | const _ => simp [bvarRange] at hCond
    | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ => simp [denote]

structure SemanticModel where
  Term : Type
  Ty   : Type
  HasType : Term → Ty → Prop
  IsProp  : Ty → Prop
  DenoteEq : Term → Term → Prop
  denote_refl : ∀ t, DenoteEq t t
  proof_irrel_ax : ∀ {u v A}, HasType u A → HasType v A → IsProp A → DenoteEq u v

inductive RawDefEq (M : SemanticModel) : M.Term → M.Term → Prop where
  | refl (t : M.Term) : RawDefEq M t t
  | step {u v : M.Term} : M.DenoteEq u v → RawDefEq M u v

inductive TypedDefEq (M : SemanticModel) : M.Term → M.Term → M.Ty → Prop where
  | fromRaw {u v : M.Term} {A : M.Ty} :
      M.HasType u A → M.HasType v A → RawDefEq M u v → TypedDefEq M u v A
  | proofIrrel {u v : M.Term} {P : M.Ty} :
      M.HasType u P → M.HasType v P → M.IsProp P → TypedDefEq M u v P

theorem bimodal_def_eq_sound (M : SemanticModel) :
    (∀ {u v}, RawDefEq M u v → M.DenoteEq u v) ∧
    (∀ {u v A}, TypedDefEq M u v A → M.DenoteEq u v) := by
  refine ⟨?_, ?_⟩
  · intro u v hRaw
    cases hRaw with
    | refl => exact M.denote_refl u
    | step h => exact h
  · intro u v A hTyped
    cases hTyped with
    | fromRaw _ _ hR =>
      cases hR with
      | refl => exact M.denote_refl u
      | step h => exact h
    | proofIrrel hu hv hP =>
      exact M.proof_irrel_ax hu hv hP

end LeankerProof

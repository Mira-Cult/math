import Stair28ToHardy.RadixOpsPA

/-!
# Radix-7 Tape Transformations & Initial Row Extraction Inside `BeeperPA.Spec.PA`

Defines and proves the complete algebraic laws of:
- `Salvage7 (xs out)` (`dX ↦ dX`, `dP ↦ dP`, `dO ↦ dX`, over `PreData7`),
- `Paint7Rev (xs acc out)` (`dX, dO ↦ dO`, `dP ↦ dE`, reversed onto `acc`, over `PreData7`),
- `Rev7Acc (xs acc out)` and `Rev7 (xs out) := Rev7Acc xs .zero out` (over `Nz7`),
- `XCount7 (xs cnt)` (counting `dX` digits over `Data7`),
- `initExtracted_to_atRow`: bridging `Radix7Tape.initExtracted` directly to `PushRun dX v0 0` + `AtRow`.
-/
namespace Stair28ToHardy.RadixOps2PA

open BeeperPA.Spec.PA
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA
open Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
open Stair28ToHardy.PlanCyclePA Stair28ToHardy.CycleCandPA Stair28ToHardy.RadixOpsPA
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! ## 0. Small Shared Helpers -/

theorem num_ne {Γ : List Form} {a b : Nat} (h : a ≠ b) : Prov Γ (.neg (.eq (.num a) (.num b))) := by
  by_cases hlt : a < b
  · exact negI (negE (ltIrrefl (.num a)) (ltRwR (.num a) (eqSymm assumeHead) (lt_num_of_lt hlt)))
  · have hgt : b < a := by omega
    exact negI (negE (ltIrrefl (.num b)) (ltRwR (.num b) assumeHead (lt_num_of_lt hgt)))

theorem push7_ne_of_ne {Γ : List Form} {a b : Nat} (ha : a < 7) (hb : b < 7) (hne : a ≠ b)
    {t1 t2 : Term} : Prov Γ (.neg (.eq (push7 a t1) (push7 b t2))) :=
  negI (negE (num_ne hne) (andEL (push7T_inj (num_lt_radix ha) (num_lt_radix hb) assumeHead)))

theorem push7_inj_same {Γ : List Form} {d : Nat} (hd : d < 7) {t1 t2 : Term}
    (h : Prov Γ (.eq (push7 d t1) (push7 d t2))) : Prov Γ (.eq t1 t2) :=
  andER (push7T_inj (num_lt_radix hd) (num_lt_radix hd) h)

theorem mem_tup2_vars {a b : Term} {u : Nat} (h : u ∈ (tup2 a b).vars) :
    u ∈ a.vars ∨ u ∈ b.vars :=
  (pairT_vars a b u).mp h

theorem tup2_subst (a b : Term) (x : Nat) (s : Term) :
    (tup2 a b).subst x s = tup2 (a.subst x s) (b.subst x s) := by
  simp only [tup2, pairT_subst]

theorem not_mem_tup2_vars {u : Nat} {a b : Term} (ha : u ∉ a.vars) (hb : u ∉ b.vars) :
    u ∉ (tup2 a b).vars :=
  not_mem_pairT_vars ha hb

/-! ## 1. `Salvage7 (xs out)` (`dX ↦ dX`, `dP ↦ dP`, `dO ↦ dX`) -/

def salvage7Body : HornBody :=
  .or (.pure (.eq (.var hornV) (tup2 .zero .zero)))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (tup2 (push7 dX (.var hv0)) (push7 dX (.var hv1)))))
                               (.req (tup2 (.var hv0) (.var hv1))))))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (tup2 (push7 dP (.var hv0)) (push7 dP (.var hv1)))))
                               (.req (tup2 (.var hv0) (.var hv1))))))
       (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (tup2 (push7 dO (.var hv0)) (push7 dX (.var hv1)))))
                               (.req (tup2 (.var hv0) (.var hv1))))))))

theorem salvage7Body_valid : salvage7Body.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Salvage7 (xs out : Term) : Form := hornDerivable salvage7Body (tup2 xs out)

theorem salvage7_boundIn (xs out : Term) : AllBoundIn 800 906 (Salvage7 xs out) :=
  hornDerivable_boundIn salvage7Body_valid _
theorem salvage7_freeVars (xs out : Term) (u : Nat) (h : u ∈ (Salvage7 xs out).freeVars) :
    u ∈ xs.vars ∨ u ∈ out.vars :=
  mem_tup2_vars (hornDerivable_freeVars salvage7Body_valid (tup2 xs out) u h)
theorem salvage7_not_free {xs out : Term} {u : Nat} (h1 : u ∉ xs.vars) (h2 : u ∉ out.vars) :
    u ∉ (Salvage7 xs out).freeVars := fun hm =>
  (salvage7_freeVars xs out u hm).elim h1 h2
theorem salvage7_subst (xs out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Salvage7 xs out).subst v s = Salvage7 (xs.subst v s) (out.subst v s) := by
  unfold Salvage7; rw [hornDerivable_subst salvage7Body_valid (tup2 xs out) hv s, tup2_subst]

private theorem salvage7_eval_subst (t : Term) :
    (salvage7Body.eval (hornDerivable salvage7Body)).subst hornV t =
    .or (.eq t (tup2 .zero .zero))
    (.or (.ex hv0 (.ex hv1 (.and (.eq t (tup2 (push7 dX (.var hv0)) (push7 dX (.var hv1)))) (Salvage7 (.var hv0) (.var hv1)))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq t (tup2 (push7 dP (.var hv0)) (push7 dP (.var hv1)))) (Salvage7 (.var hv0) (.var hv1)))))
         (.ex hv0 (.ex hv1 (.and (.eq t (tup2 (push7 dO (.var hv0)) (push7 dX (.var hv1)))) (Salvage7 (.var hv0) (.var hv1))))))) := by
  change (Form.or (.eq (.var hornV) (tup2 .zero .zero))
    (.or (.ex hv0 (.ex hv1 (.and (.eq (.var hornV) (tup2 (push7 dX (.var hv0)) (push7 dX (.var hv1)))) (hornDerivable salvage7Body (tup2 (.var hv0) (.var hv1))))))
    (.or (.ex hv0 (.ex hv1 (.and (.eq (.var hornV) (tup2 (push7 dP (.var hv0)) (push7 dP (.var hv1)))) (hornDerivable salvage7Body (tup2 (.var hv0) (.var hv1))))))
         (.ex hv0 (.ex hv1 (.and (.eq (.var hornV) (tup2 (push7 dO (.var hv0)) (push7 dX (.var hv1)))) (hornDerivable salvage7Body (tup2 (.var hv0) (.var hv1))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup2_subst, push7_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst salvage7Body_valid (tup2 (.var hv0) (.var hv1)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem salvage7_congr {Γ : List Form} {x1 o1 x2 o2 : Term}
    (hx1 : TermOutside 900 906 x1) (ho1 : TermOutside 900 906 o1)
    (hx2 : TermOutside 900 906 x2) (ho2 : TermOutside 900 906 o2)
    (ex : Prov Γ (.eq x1 x2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Salvage7 x1 o1)) : Prov Γ (Salvage7 x2 o2) :=
  hornDerivable_congr_any salvage7Body_valid (termOutside_tup2 hx1 ho1) (termOutside_tup2 hx2 ho2)
    (tup2_congr ex eo) h

theorem salvage7_nil {Γ : List Form} : Prov Γ (Salvage7 .zero .zero) := by
  apply horn_intro salvage7Body_valid (termBelow_tup2 tb0 tb0)
  rw [salvage7_eval_subst]; exact orIL (eqRefl _)

private theorem salvage7_cons_aux {Γ : List Form} (di do_ : Nat) {t out : Term}
    (ht : TermBelow 800 t) (ho : TermBelow 800 out) (h : Prov Γ (Salvage7 t out)) :
    Prov Γ (.ex hv0 (.ex hv1 (.and (.eq (tup2 (push7 di t) (push7 do_ out))
      (tup2 (push7 di (.var hv0)) (push7 do_ (.var hv1)))) (Salvage7 (.var hv0) (.var hv1))))) := by
  refine exI_below hv0 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (salvage7_boundIn _ _))) ht ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, tup2_subst, push7_subst,
    salvage7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free out hv0 t (termBelow_not_mem ho (by omega))]
  refine exI_below hv1 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (salvage7_boundIn _ _)) ho ?_
  simp only [Form.subst, tup2_subst, push7_subst, salvage7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv1 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free out hv1 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) h

theorem salvage7_cons_X {Γ : List Form} {t out : Term} (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (h : Prov Γ (Salvage7 t out)) : Prov Γ (Salvage7 (push7 dX t) (push7 dX out)) := by
  apply horn_intro salvage7Body_valid (termBelow_tup2 (termBelow_push7 dX ht) (termBelow_push7 dX ho))
  rw [salvage7_eval_subst]; exact orIR (orIL (salvage7_cons_aux dX dX ht ho h))

theorem salvage7_cons_P {Γ : List Form} {t out : Term} (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (h : Prov Γ (Salvage7 t out)) : Prov Γ (Salvage7 (push7 dP t) (push7 dP out)) := by
  apply horn_intro salvage7Body_valid (termBelow_tup2 (termBelow_push7 dP ht) (termBelow_push7 dP ho))
  rw [salvage7_eval_subst]; exact orIR (orIR (orIL (salvage7_cons_aux dP dP ht ho h)))

theorem salvage7_cons_O {Γ : List Form} {t out : Term} (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (h : Prov Γ (Salvage7 t out)) : Prov Γ (Salvage7 (push7 dO t) (push7 dX out)) := by
  apply horn_intro salvage7Body_valid (termBelow_tup2 (termBelow_push7 dO ht) (termBelow_push7 dX ho))
  rw [salvage7_eval_subst]; exact orIR (orIR (orIR (salvage7_cons_aux dO dX ht ho h)))

theorem salvage7_elim_nil {Γ : List Form} {out : Term} (ho : TermBelow 800 out)
    (h : Prov Γ (Salvage7 .zero out)) : Prov Γ (.eq out .zero) := by
  have hClosed : Prov [] (.imp (Salvage7 .zero out) (.eq out .zero)) := by
    refine impI ?_
    have he : Prov [Salvage7 .zero out] _ := horn_elim salvage7Body_valid (termBelow_tup2 tb0 ho) assumeHead
    rw [salvage7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 801 → FreshInCtx u [Salvage7 .zero out] := fun u _ _ =>
      freshInCtx_cons (salvage7_not_free (by simp [Term.vars]) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 801 → u ∉ (Form.eq out .zero).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (by simp [Term.vars])
    have hAbs : ∀ (di do_ : Nat) (hdi : 0 < di) (Δ : List Form),
        FreshInCtx hv0 Δ → FreshInCtx hv1 Δ →
        Prov (.ex hv0 (.ex hv1 (.and (.eq (tup2 .zero out) (tup2 (push7 di (.var hv0)) (push7 do_ (.var hv1))))
          (Salvage7 (.var hv0) (.var hv1)))) :: Δ) (.eq out .zero) := fun di do_ hdi Δ hf0 hf1 => by
      refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) hf0)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) hf1)
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (zero_lt_num hdi)) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
    have hNFOr : ∀ (a b : Form) (u : Nat), 800 ≤ u → u ≤ 801 → u ∉ a.freeVars → u ∉ b.freeVars → u ∉ (Form.or a b).freeVars :=
      fun _ _ _ _ _ ha hb => not_mem_freeVars_or ha hb
    have hNFEx : ∀ (di do_ : Nat) (u : Nat), 800 ≤ u → u ≤ 801 →
        u ∉ (Form.ex hv0 (.ex hv1 (.and (.eq (tup2 .zero out) (tup2 (push7 di (.var hv0)) (push7 do_ (.var hv1)))) (Salvage7 (.var hv0) (.var hv1))))).freeVars := fun _ _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · have h1 : u = hv1 := by omega
        subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
    refine orE he (andER (pair_inj assumeHead)) (orE assumeHead
      (hAbs dX dX (by decide) _ (freshInCtx_cons (hNFOr _ _ hv0 (by omega) (by omega) (hNFEx dX dX hv0 (by omega) (by omega))
        (hNFOr _ _ hv0 (by omega) (by omega) (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (hNFOr _ _ hv1 (by omega) (by omega) (hNFEx dX dX hv1 (by omega) (by omega))
        (hNFOr _ _ hv1 (by omega) (by omega) (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega))))
      (orE assumeHead
        (hAbs dP dP (by decide) _ (freshInCtx_cons (hNFOr _ _ hv0 (by omega) (by omega) (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))
          (freshInCtx_cons (hNFOr _ _ hv0 (by omega) (by omega) (hNFEx dX dX hv0 (by omega) (by omega))
            (hNFOr _ _ hv0 (by omega) (by omega) (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega))))
          (freshInCtx_cons (hNFOr _ _ hv1 (by omega) (by omega) (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))
          (freshInCtx_cons (hNFOr _ _ hv1 (by omega) (by omega) (hNFEx dX dX hv1 (by omega) (by omega))
            (hNFOr _ _ hv1 (by omega) (by omega) (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega)))))
        (hAbs dO dX (by decide) _ (freshInCtx_cons (hNFOr _ _ hv0 (by omega) (by omega) (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))
          (freshInCtx_cons (hNFOr _ _ hv0 (by omega) (by omega) (hNFEx dX dX hv0 (by omega) (by omega))
            (hNFOr _ _ hv0 (by omega) (by omega) (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega))))
          (freshInCtx_cons (hNFOr _ _ hv1 (by omega) (by omega) (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))
          (freshInCtx_cons (hNFOr _ _ hv1 (by omega) (by omega) (hNFEx dX dX hv1 (by omega) (by omega))
            (hNFOr _ _ hv1 (by omega) (by omega) (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega)))))))
  exact impE (ofDerives hClosed) h

private theorem salvage7_elim_cons_gen {Γ : List Form} (rV : Nat) (di do_ : Nat)
    (hdi1 : 0 < di) (hdi7 : di < 7)
    (hMatch : (di = dX ∧ do_ = dX) ∨ (di = dP ∧ do_ = dP) ∨ (di = dO ∧ do_ = dX))
    {t out : Term} (hrV : rV < 800) (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ t.vars ∧ rV ∉ out.vars) (h : Prov Γ (Salvage7 (push7 di t) out)) :
    Prov Γ (.ex rV (.and (.eq out (push7 do_ (.var rV))) (Salvage7 t (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq out (push7 do_ (.var rV))) (Salvage7 t (.var rV)))
  have hClosed : Prov [] (.imp (Salvage7 (push7 di t) out) Q) := by
    refine impI ?_
    have he : Prov [Salvage7 (push7 di t) out] _ := horn_elim salvage7Body_valid (termBelow_tup2 (termBelow_push7 di ht) ho) assumeHead
    rw [salvage7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 801 → FreshInCtx u [Salvage7 (push7 di t) out] := fun u _ _ =>
      freshInCtx_cons (salvage7_not_free (not_mem_push7 (termBelow_not_mem ht (by omega))) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 801 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (not_mem_push7 (by simp [Term.vars]; omega)))
        (salvage7_not_free (termBelow_not_mem ht (by omega)) (by simp [Term.vars]; omega))))
    have hNFEx : ∀ (a b : Nat) (u : Nat), 800 ≤ u → u ≤ 801 →
        u ∉ (Form.ex hv0 (.ex hv1 (.and (.eq (tup2 (push7 di t) out) (tup2 (push7 a (.var hv0)) (push7 b (.var hv1)))) (Salvage7 (.var hv0) (.var hv1))))).freeVars := fun _ _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · have h1 : u = hv1 := by omega
        subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
    have hBranch : ∀ (a b : Nat) (ha7 : a < 7) (hEq : di = a → do_ = b) (Δ : List Form),
        FreshInCtx hv0 Δ → FreshInCtx hv1 Δ → FreshInCtx rV Δ →
        Prov (.ex hv0 (.ex hv1 (.and (.eq (tup2 (push7 di t) out) (tup2 (push7 a (.var hv0)) (push7 b (.var hv1))))
          (Salvage7 (.var hv0) (.var hv1)))) :: Δ) Q := fun a b ha7 hEq Δ hf0 hf1 hfr => by
      refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) hf0)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) hf1)
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      by_cases hda : di = a
      · have hdb : do_ = b := hEq hda
        subst hda; subst hdb
        let b0 := Form.and (.eq (tup2 (push7 di t) out) (tup2 (push7 di (.var hv0)) (push7 do_ (.var hv1)))) (Salvage7 (.var hv0) (.var hv1))
        have hbr : rV ∉ b0.freeVars := not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_push7 hr_nf.1) hr_nf.2)
            (not_mem_tup2_vars (not_mem_push7 (by simp [Term.vars]; omega)) (not_mem_push7 (by simp [Term.vars]; omega))))
          (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        refine exE rV (freshInCtx_cons hbr (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hbr)))) hfr))
          (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv1) (by simp [Term.vars]; omega)) ?_
        let Δ1 := Form.eq (.var rV) (.var hv1) :: b0 :: .ex hv0 (.ex hv1 b0) :: Δ
        have hP : Prov Δ1 _ := pair_inj (andEL (weakHead assumeHead))
        exact exI_self rV _ (andI (eqTrans (andER hP) (push7_congr do_ (eqSymm assumeHead)))
          (salvage7_congr (to900v hv0) (to900v hv1) (to900 ht) (to900 (termBelow_var hrV))
            (eqSymm (push7_inj_same hdi7 (andEL hP))) (eqSymm assumeHead) (andER (weakHead assumeHead))))
      · exact botE (negE (push7_ne_of_ne hdi7 ha7 hda) (andEL (pair_inj (andEL assumeHead))))
    have hFrR0 : FreshInCtx rV [Salvage7 (push7 di t) out] :=
      freshInCtx_cons (salvage7_not_free (not_mem_push7 hr_nf.1) hr_nf.2) (freshInCtx_nil _)
    have hNFR : ∀ (a b : Nat), rV ∉ (Form.ex hv0 (.ex hv1 (.and (.eq (tup2 (push7 di t) out) (tup2 (push7 a (.var hv0)) (push7 b (.var hv1)))) (Salvage7 (.var hv0) (.var hv1))))).freeVars := fun _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_push7 hr_nf.1) hr_nf.2)
          (not_mem_tup2_vars (not_mem_push7 (by simp [Term.vars]; omega)) (not_mem_push7 (by simp [Term.vars]; omega))))
        (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))
    refine orE he (botE (negE (push7T_ne_zero (zero_lt_num hdi1)) (andEL (pair_inj assumeHead))))
      (orE assumeHead
        (hBranch dX dX (by decide) (fun h => by rcases hMatch with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩; rfl; exact absurd (h.symm.trans h1) (by decide); exact absurd (h.symm.trans h1) (by decide))
          _ (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dX hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dX hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega)))
          (freshInCtx_cons (not_mem_freeVars_or (hNFR dX dX) (not_mem_freeVars_or (hNFR dP dP) (hNFR dO dX))) hFrR0))
        (orE assumeHead
          (hBranch dP dP (by decide) (fun h => by rcases hMatch with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩; exact absurd (h.symm.trans h1) (by decide); rfl; exact absurd (h.symm.trans h1) (by decide))
            _ (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))
                (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dX hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega))))
            (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))
                (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dX hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega))))
            (freshInCtx_cons (not_mem_freeVars_or (hNFR dP dP) (hNFR dO dX))
                (freshInCtx_cons (not_mem_freeVars_or (hNFR dX dX) (not_mem_freeVars_or (hNFR dP dP) (hNFR dO dX))) hFrR0)))
          (hBranch dO dX (by decide) (fun h => by rcases hMatch with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩; exact absurd (h.symm.trans h1) (by decide); exact absurd (h.symm.trans h1) (by decide); rfl)
            _ (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))
                (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dX hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dP hv0 (by omega) (by omega)) (hNFEx dO dX hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega))))
            (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))
                (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dX hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dP hv1 (by omega) (by omega)) (hNFEx dO dX hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega))))
            (freshInCtx_cons (not_mem_freeVars_or (hNFR dP dP) (hNFR dO dX))
                (freshInCtx_cons (not_mem_freeVars_or (hNFR dX dX) (not_mem_freeVars_or (hNFR dP dP) (hNFR dO dX))) hFrR0)))))
  exact impE (ofDerives hClosed) h

theorem salvage7_elim_cons_X {Γ : List Form} (rV : Nat) {t out : Term}
    (hrV : rV < 800) (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ t.vars ∧ rV ∉ out.vars) (h : Prov Γ (Salvage7 (push7 dX t) out)) :
    Prov Γ (.ex rV (.and (.eq out (push7 dX (.var rV))) (Salvage7 t (.var rV)))) :=
  salvage7_elim_cons_gen rV dX dX (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) hrV ht ho hr_nf h

theorem salvage7_elim_cons_P {Γ : List Form} (rV : Nat) {t out : Term}
    (hrV : rV < 800) (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ t.vars ∧ rV ∉ out.vars) (h : Prov Γ (Salvage7 (push7 dP t) out)) :
    Prov Γ (.ex rV (.and (.eq out (push7 dP (.var rV))) (Salvage7 t (.var rV)))) :=
  salvage7_elim_cons_gen rV dP dP (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hrV ht ho hr_nf h

theorem salvage7_elim_cons_O {Γ : List Form} (rV : Nat) {t out : Term}
    (hrV : rV < 800) (ht : TermBelow 800 t) (ho : TermBelow 800 out)
    (hr_nf : rV ∉ t.vars ∧ rV ∉ out.vars) (h : Prov Γ (Salvage7 (push7 dO t) out)) :
    Prov Γ (.ex rV (.and (.eq out (push7 dX (.var rV))) (Salvage7 t (.var rV)))) :=
  salvage7_elim_cons_gen rV dO dX (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hrV ht ho hr_nf h

theorem salvage7_total {Γ : List Form} (outV : Nat) {xs : Term}
    (ho : outV < 800) (hxs : TermBelow 800 xs) (ho_nf : outV ∉ xs.vars)
    (hP : Prov Γ (PreData7 xs)) : Prov Γ (.ex outV (Salvage7 xs (.var outV))) := by
  let F (a : Term) : Form := .imp (PreData7 a) (.ex hv0 (Salvage7 a (.var hv0)))
  have hFB : ∀ a, AllBoundIn 800 906 (F a) := fun _ =>
    allBoundIn_imp (preData7_boundIn _) (allBoundIn_ex (by omega) (by omega) (salvage7_boundIn _ _))
  have hFSub : ∀ a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a).subst v s = F (a.subst v s) := fun _ v hv _ => by
    simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      preData7_subst _ v (by omega), salvage7_subst _ _ v (by omega), Term.subst]
  have hEx : Prov Γ (.ex hv0 (Salvage7 xs (.var hv0))) := impE (strong_ind_fn0 F hFB hFSub (by
    refine impI ?_
    let IH := Form.bAll 709 (.var 700) (F (.var 709))
    let Δ0 := [PreData7 (.var 700), IH]
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_imp (preData7_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_ex (by by_cases h0 : u = hv0; exact Or.inl h0; exact Or.inr (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)
    have hFr0 : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u hu) (freshInCtx_nil _))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 621 → u ∉ (Form.ex hv0 (Salvage7 (.var 700) (.var hv0))).freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    let stepD (di do_ : Nat) (h1 : 0 < di)
        (hCons : ∀ {Δ : List Form} {t o : Term}, TermBelow 800 t → TermBelow 800 o → Prov Δ (Salvage7 t o) → Prov Δ (Salvage7 (push7 di t) (push7 do_ o))) :
        Prov (.and (.eq (.var 700) (push7 di (.var 620))) (PreData7 (.var 620)) :: Δ0) (.ex hv0 (Salvage7 (.var 700) (.var hv0))) := by
      let bC := Form.and (.eq (.var 700) (push7 di (.var 620))) (PreData7 (.var 620))
      have hlt : Prov (bC :: Δ0) (.lt (.var 620) (.var 700)) := ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 h1 (.var 620))
      have hIH := impE (inst_ball_fn0 F hFB (fun a v hv s => hFSub a v (by omega) s) (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
      have hbC_nf : ∀ u, (u = hv0 ∨ u = 621) → u ∉ bC.freeVars := fun u hu =>
        not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (preData7_not_free (by simp [Term.vars]; omega))
      refine exE hv0 (freshInCtx_cons (hbC_nf hv0 (Or.inl rfl)) (hFr0 hv0 (Or.inl rfl))) (not_mem_freeVars_ex_self hv0 _) hIH ?_
      refine exE 621 (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (hbC_nf 621 (Or.inr rfl)) (hFr0 621 (Or.inr ⟨by omega, by omega⟩))))
        (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv0) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv0) :: Salvage7 (.var 620) (.var hv0) :: bC :: Δ0
      have hS621 : Prov Δ2 (Salvage7 (.var 620) (.var 621)) :=
        salvage7_congr (to900v 620) (to900v hv0) (to900v 620) (to900v 621) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      refine exI_below hv0 (push7 do_ (.var 621)) _ (salvage7_boundIn _ _) (termBelow_push7 do_ (tbv 621)) ?_
      simp only [salvage7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide]
      exact salvage7_congr (to900 (termBelow_push7 di (tbv 620))) (to900 (termBelow_push7 do_ (tbv 621)))
        (to900v 700) (to900 (termBelow_push7 do_ (tbv 621))) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _)
        (hCons (tbv 620) (tbv 621) hS621)
    refine preData7_cases 620 (by decide) (tbv 700) (by simp [Term.vars]) (hFr0 620 (Or.inr ⟨by omega, by omega⟩))
      (hGNF 620 (by omega) (by omega)) assumeHead ?_
      (stepD dX dX (by decide) salvage7_cons_X) (stepD dP dP (by decide) salvage7_cons_P) (stepD dO dX (by decide) salvage7_cons_O)
    refine exI_below hv0 .zero _ (salvage7_boundIn _ _) tb0 ?_
    simp only [salvage7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide]
    exact salvage7_congr (to900 tb0) (to900 tb0) (to900v 700) (to900 tb0) (eqSymm assumeHead) (eqRefl _) salvage7_nil) hxs) hP
  have hRen : Prov [] (.imp (.ex hv0 (Salvage7 xs (.var hv0))) (.ex outV (Salvage7 xs (.var outV)))) := by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (salvage7_not_free (termBelow_not_mem hxs (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_)
    have hb0 : outV ∉ (Salvage7 xs (.var hv0)).freeVars := salvage7_not_free ho_nf (by simp [Term.vars]; omega)
    refine exE outV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb0)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (salvage7_congr (to900 hxs) (to900v hv0) (to900 hxs) (to900 (termBelow_var ho))
      (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRen) hEx

theorem salvage7_unique {Γ : List Form} {xs o1 o2 : Term}
    (hxs : TermBelow 800 xs) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hP : Prov Γ (PreData7 xs)) (h1 : Prov Γ (Salvage7 xs o1)) (h2 : Prov Γ (Salvage7 xs o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (x' a' : Term) : Form :=
    .imp (PreData7 x') (.imp (Salvage7 x' a') (.all hv0 (.imp (Salvage7 x' (.var hv0)) (.eq a' (.var hv0)))))
  have hFB : ∀ x' a', AllBoundIn 800 906 (F x' a') := fun _ _ =>
    allBoundIn_imp (preData7_boundIn _) (allBoundIn_imp (salvage7_boundIn _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_eq _ _ _ _))))
  have hFFV : ∀ x' a' z, z ∈ (F x' a').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (preData7_freeVars _ z h)
    · exact salvage7_freeVars _ _ z h
    · rcases salvage7_freeVars _ _ z h with h | h
      · exact Or.inl h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases h with h | h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' a' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' a').subst v s = F (x'.subst v s) (a'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      preData7_subst _ v (by omega), salvage7_subst _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 623)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (preData7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Salvage7 (.var 700) (.var hv0), Salvage7 (.var 700) (.var 710), PreData7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 623 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 623 → u ∉ (Form.eq (.var 710) (.var hv0)).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 623 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hS2 : Prov Δ1 (Salvage7 (.var 700) (.var 620)) :=
      salvage7_congr (to900v 700) (to900v hv0) (to900v 700) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    let stepD (di do_ : Nat) (h1 : 0 < di)
        (hElim : ∀ {Δ : List Form} (rV : Nat) {t o : Term}, rV < 800 → TermBelow 800 t → TermBelow 800 o →
          (rV ∉ t.vars ∧ rV ∉ o.vars) → Prov Δ (Salvage7 (push7 di t) o) → Prov Δ (.ex rV (.and (.eq o (push7 do_ (.var rV))) (Salvage7 t (.var rV))))) :
        Prov (.and (.eq (.var 700) (push7 di (.var 621))) (PreData7 (.var 621)) :: Δ1) (.eq (.var 710) (.var hv0)) := by
      let bC := Form.and (.eq (.var 700) (push7 di (.var 621))) (PreData7 (.var 621))
      let Δ2 := bC :: Δ1
      have hFr2 : ∀ u, 622 ≤ u → u ≤ 623 → FreshInCtx u Δ2 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (preData7_not_free (by simp [Term.vars]; omega))) (hFr1 u (by omega) (by omega))
      have hEx1 : Prov Δ2 _ := hElim 622 (by decide) (tbv 621) (tbv 710) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (salvage7_congr (to900v 700) (to900v 710) (to900 (termBelow_push7 di (tbv 621))) (to900v 710)
          (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      refine exE 622 (hFr2 622 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) hEx1 ?_
      let Δ3 := Form.and (.eq (.var 710) (push7 do_ (.var 622))) (Salvage7 (.var 621) (.var 622)) :: Δ2
      have hEx2 : Prov Δ3 _ := hElim 623 (by decide) (tbv 621) (tbv 620) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (salvage7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7 di (tbv 621))) (to900v 620)
          (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead hS2)))
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 623 (by omega) (by omega))) (hGNF 623 (by omega) (by omega)) hEx2 ?_
      let Δ4 := Form.and (.eq (.var 620) (push7 do_ (.var 623))) (Salvage7 (.var 621) (.var 623)) :: Δ3
      have hlt : Prov Δ4 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (tail_lt_push7 h1 (.var 621))
      have hIH := impE (impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 621) (tbv 622) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hlt)
        (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))
      have hE := allE_below hv0 (.var 623) _ (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_eq _ _ _ _)) (tbv 623) hIH
      simp only [Form.subst, salvage7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (621 : Nat) ≠ hv0 by decide, show (622 : Nat) ≠ hv0 by decide] at hE
      exact eqTrans (andEL (weakHead assumeHead))
        (eqTrans (push7_congr do_ (impE hE (andER assumeHead))) (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead (weakHead assumeHead)))))
    refine preData7_cases 621 (by decide) (tbv 700) (by simp [Term.vars]) (hFr1 621 (by omega) (by omega))
      (hGNF 621 (by omega) (by omega)) (weakHead (weakHead (weakHead assumeHead))) ?_
      (stepD dX dX (by decide) salvage7_elim_cons_X) (stepD dP dP (by decide) salvage7_elim_cons_P) (stepD dO dX (by decide) salvage7_elim_cons_O)
    have hE1 : Prov (.eq (.var 700) .zero :: Δ1) _ := salvage7_elim_nil (tbv 710)
      (salvage7_congr (to900v 700) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
    have hE2 : Prov (.eq (.var 700) .zero :: Δ1) _ := salvage7_elim_nil (tbv 620)
      (salvage7_congr (to900v 700) (to900v 620) (to900 tb0) (to900v 620) assumeHead (eqRefl _) (weakHead hS2))
    exact eqTrans hE1 (eqTrans (eqSymm hE2) (weakHead assumeHead))) hxs ho1
  have hE := allE_below hv0 o2 _ (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_eq _ _ _ _)) ho2 (impE (impE hAll hP) h1)
  simp only [Form.subst, salvage7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 o2 (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free o1 hv0 o2 (termBelow_not_mem ho1 (by omega))] at hE
  exact impE hE h2

theorem salvage7_data7 {Γ : List Form} {xs out : Term}
    (hxs : TermBelow 800 xs) (ho : TermBelow 800 out)
    (hP : Prov Γ (PreData7 xs)) (hS : Prov Γ (Salvage7 xs out)) : Prov Γ (Data7 out) := by
  let F (x' : Term) : Form := .imp (PreData7 x') (.all hv0 (.imp (Salvage7 x' (.var hv0)) (Data7 (.var hv0))))
  have hFB : ∀ x', AllBoundIn 800 906 (F x') := fun _ =>
    allBoundIn_imp (preData7_boundIn _) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (salvage7_boundIn _ _) (data7_boundIn _)))
  have hFSub : ∀ x' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x').subst v s = F (x'.subst v s) := fun _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      preData7_subst _ v (by omega), salvage7_subst _ _ v (by omega), data7_subst _ v (by omega), Term.subst]
  have hAll := strong_ind_fn0 (Γ := Γ) F hFB hFSub (by
    let IH := Form.bAll 709 (.var 700) (F (.var 709))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 622)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_imp (preData7_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_all (by by_cases h0 : u = hv0; exact Or.inl h0; exact Or.inr (not_mem_freeVars_imp
          (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (data7_not_free (by simp [Term.vars]; omega)))))⟩)
    refine impI (allI hv0 (freshInCtx_cons (preData7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _))) (impI ?_))
    let Δ0 := [Salvage7 (.var 700) (.var hv0), PreData7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))
    refine exE 620 (hFr0 620 (by omega) (by omega)) (data7_not_free (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 622 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hS620 : Prov Δ1 (Salvage7 (.var 700) (.var 620)) :=
      salvage7_congr (to900v 700) (to900v hv0) (to900v 700) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    let stepD (di do_ : Nat) (h1 : 0 < di)
        (hElim : ∀ {Δ : List Form} (rV : Nat) {t o : Term}, rV < 800 → TermBelow 800 t → TermBelow 800 o →
          (rV ∉ t.vars ∧ rV ∉ o.vars) → Prov Δ (Salvage7 (push7 di t) o) → Prov Δ (.ex rV (.and (.eq o (push7 do_ (.var rV))) (Salvage7 t (.var rV)))))
        (hCons : ∀ {Δ : List Form} {t : Term}, TermBelow 800 t → Prov Δ (Data7 t) → Prov Δ (Data7 (push7 do_ t))) :
        Prov (.and (.eq (.var 700) (push7 di (.var 621))) (PreData7 (.var 621)) :: Δ1) (Data7 (.var hv0)) := by
      let Δ2 := Form.and (.eq (.var 700) (push7 di (.var 621))) (PreData7 (.var 621)) :: Δ1
      have hExR : Prov Δ2 _ := hElim 622 (by decide) (tbv 621) (tbv 620) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (salvage7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7 di (tbv 621))) (to900v 620) (andEL assumeHead) (eqRefl _) (weakHead hS620))
      refine exE 622 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (preData7_not_free (by simp [Term.vars]))) (hFr1 622 (by omega) (by omega))) (data7_not_free (by simp [Term.vars])) hExR ?_
      let Δ3 := Form.and (.eq (.var 620) (push7 do_ (.var 622))) (Salvage7 (.var 621) (.var 622)) :: Δ2
      have hlt : Prov Δ3 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 h1 (.var 621))
      have hIH := impE (inst_ball_fn0 F hFB (fun a v hv s => hFSub a v (by omega) s)
        (tbv 621) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt) (andER (weakHead assumeHead))
      have hE := allE_below hv0 (.var 622) _ (allBoundIn_imp (salvage7_boundIn _ _) (data7_boundIn _)) (tbv 622) hIH
      simp only [Form.subst, salvage7_subst _ _ hv0 (Or.inl (by decide)), data7_subst _ hv0 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (621 : Nat) ≠ hv0 by decide] at hE
      exact data7_congr (to900 (termBelow_push7 do_ (tbv 622))) (to900v hv0)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead))) (hCons (tbv 622) (impE hE (andER assumeHead)))
    refine preData7_cases 621 (by decide) (tbv 700) (by simp [Term.vars]) (hFr1 621 (by omega) (by omega))
      (data7_not_free (by simp [Term.vars])) (weakHead (weakHead assumeHead)) ?_
      (stepD dX dX (by decide) salvage7_elim_cons_X data7_cons_X)
      (stepD dP dP (by decide) salvage7_elim_cons_P data7_cons_P)
      (stepD dO dX (by decide) salvage7_elim_cons_O data7_cons_X)
    have hE : Prov (.eq (.var 700) .zero :: Δ1) _ := salvage7_elim_nil (tbv 620)
      (salvage7_congr (to900v 700) (to900v 620) (to900 tb0) (to900v 620) assumeHead (eqRefl _) (weakHead hS620))
    exact data7_congr (to900 tb0) (to900v hv0) (eqTrans (eqSymm hE) (weakHead assumeHead)) data7_nil) hxs
  have hE := allE_below hv0 out _ (allBoundIn_imp (salvage7_boundIn _ _) (data7_boundIn _)) ho (impE hAll hP)
  simp only [Form.subst, salvage7_subst _ _ hv0 (Or.inl (by decide)), data7_subst _ hv0 (Or.inl (by decide)),
    Term.subst, ↓reduceIte, term_subst_of_not_free xs hv0 out (termBelow_not_mem hxs (by omega))] at hE
  exact impE hE hS

theorem salvage7_data7_id {Γ : List Form} {xs : Term} (hxs : TermBelow 800 xs)
    (hD : Prov Γ (Data7 xs)) : Prov Γ (Salvage7 xs xs) := by
  refine impE (strong_ind_fn0 (fun a => .imp (Data7 a) (Salvage7 a a))
    (fun _ => allBoundIn_imp (data7_boundIn _) (salvage7_boundIn _ _))
    (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), salvage7_subst _ _ v (by omega)])
    (by
      refine impI ?_
      let IH := Form.bAll 709 (.var 700) (.imp (Data7 (.var 709)) (Salvage7 (.var 709) (.var 709)))
      have hFr : FreshInCtx 620 [Data7 (.var 700), IH] :=
        freshInCtx_cons (data7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars],
            not_mem_freeVars_imp (data7_not_free (by simp [Term.vars])) (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars]))⟩)) (freshInCtx_nil _))
      refine data7_cases 620 (by decide) (tbv 700) (by simp [Term.vars]) hFr (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars])) assumeHead ?_ ?_ ?_
      · exact salvage7_congr (to900 tb0) (to900 tb0) (to900v 700) (to900v 700) (eqSymm assumeHead) (eqSymm assumeHead) salvage7_nil
      · have hlt : Prov (.and (.eq (.var 700) (push7 dX (.var 620))) (Data7 (.var 620)) :: Data7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
          ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dX) (by decide) (.var 620))
        have hIH := impE (inst_ball_fn0 (fun a => .imp (Data7 a) (Salvage7 a a))
          (fun _ => allBoundIn_imp (data7_boundIn _) (salvage7_boundIn _ _))
          (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), salvage7_subst _ _ v (by omega)])
          (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
        exact salvage7_congr (to900 (termBelow_push7 dX (tbv 620))) (to900 (termBelow_push7 dX (tbv 620)))
          (to900v 700) (to900v 700) (eqSymm (andEL assumeHead)) (eqSymm (andEL assumeHead)) (salvage7_cons_X (tbv 620) (tbv 620) hIH)
      · have hlt : Prov (.and (.eq (.var 700) (push7 dP (.var 620))) (Data7 (.var 620)) :: Data7 (.var 700) :: IH :: []) (.lt (.var 620) (.var 700)) :=
          ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 620))
        have hIH := impE (inst_ball_fn0 (fun a => .imp (Data7 a) (Salvage7 a a))
          (fun _ => allBoundIn_imp (data7_boundIn _) (salvage7_boundIn _ _))
          (fun _ v hv _ => by simp only [Form.subst, data7_subst _ v (by omega), salvage7_subst _ _ v (by omega)])
          (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
        exact salvage7_congr (to900 (termBelow_push7 dP (tbv 620))) (to900 (termBelow_push7 dP (tbv 620)))
          (to900v 700) (to900v 700) (eqSymm (andEL assumeHead)) (eqSymm (andEL assumeHead)) (salvage7_cons_P (tbv 620) (tbv 620) hIH)) hxs) hD

theorem salvage7_pushRun_dO {Γ : List Form} {n rO rX : Term}
    (hn : TermBelow 800 n) (hO : TermBelow 800 rO) (hX : TermBelow 800 rX)
    (h1 : Prov Γ (PushRun (.num dO) n .zero rO)) (h2 : Prov Γ (PushRun (.num dX) n .zero rX)) :
    Prov Γ (Salvage7 rO rX) := by
  let F (n' : Term) : Form :=
    .all hv0 (.all hv1 (.imp (PushRun (.num dO) n' .zero (.var hv0)) (.imp (PushRun (.num dX) n' .zero (.var hv1)) (Salvage7 (.var hv0) (.var hv1)))))
  have hFB : ∀ n', AllBoundIn 800 906 (F n') := fun _ =>
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (salvage7_boundIn _ _))))
  have hFSub : ∀ n' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n').subst v s = F (n'.subst v s) := fun _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
      pushRun_subst _ _ _ _ v (by omega), salvage7_subst _ _ v (by omega), term_subst_num, Term.subst]
  have hAll := nat_ind_fn0 (Γ := Γ) F hFB hFSub
    (by
      refine allI hv0 (freshInCtx_nil _) (allI hv1 (freshInCtx_nil _) (impI (impI ?_)))
      let Δ0 := [PushRun (.num dX) .zero .zero (.var hv1), PushRun (.num dO) .zero .zero (.var hv0)]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u _ _ =>
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine exE 620 (hFr0 620 (by omega) (by omega)) (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
      have hE0 : Prov Δ2 _ := pushRun_elim_zero (termBelow_num 800 dO) tb0 (tbv 620)
        (pushRun_congr (to900 (termBelow_num 800 dO)) (to900 tb0) (to900 tb0) (to900v hv0)
          (to900 (termBelow_num 800 dO)) (to900 tb0) (to900 tb0) (to900v 620) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      have hE1 : Prov Δ2 _ := pushRun_elim_zero (termBelow_num 800 dX) tb0 (tbv 621)
        (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 tb0) (to900 tb0) (to900v hv1)
          (to900 (termBelow_num 800 dX)) (to900 tb0) (to900 tb0) (to900v 621) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead assumeHead)))
      exact salvage7_congr (to900 tb0) (to900 tb0) (to900v hv0) (to900v hv1)
        (eqTrans (eqSymm hE0) (weakHead assumeHead)) (eqTrans (eqSymm hE1) assumeHead) salvage7_nil)
    (by
      have hFrH : ∀ u, (u ≥ 800 ∨ (620 ≤ u ∧ u ≤ 623)) → u ∉ (F (.var 700)).freeVars := fun u hu => by
        by_cases h0 : u = hv0
        · subst h0; exact not_mem_freeVars_all_self hv0 _
        · by_cases h1 : u = hv1
          · subst h1; exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all_self hv1 _))
          · exact not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
              (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (not_mem_freeVars_imp (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
                (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))
      refine allI hv0 (freshInCtx_cons (hFrH hv0 (Or.inl (by omega))) (freshInCtx_nil _))
        (allI hv1 (freshInCtx_cons (hFrH hv1 (Or.inl (by omega))) (freshInCtx_nil _)) (impI (impI ?_)))
      let Δ0 := [PushRun (.num dX) (.succ (.var 700)) .zero (.var hv1), PushRun (.num dO) (.succ (.var 700)) .zero (.var hv0), F (.var 700)]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 623 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (freshInCtx_cons (hFrH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))
      have hGNF : ∀ u, 620 ≤ u → u ≤ 623 → u ∉ (Salvage7 (.var hv0) (.var hv1)).freeVars := fun u _ _ =>
        salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
      have hFr2 : ∀ u, 622 ≤ u → u ≤ 623 → FreshInCtx u Δ2 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega)))
      have hEx1 : Prov Δ2 _ := pushRun_elim_succ 622 (by decide) (termBelow_num 800 dO) (tbv 700) tb0 (tbv 620)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (pushRun_congr (to900 (termBelow_num 800 dO)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v hv0)
          (to900 (termBelow_num 800 dO)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      refine exE 622 (hFr2 622 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) hEx1 ?_
      let Δ3 := Form.and (.eq (.var 620) (push7 dO (.var 622))) (PushRun (.num dO) (.var 700) .zero (.var 622)) :: Δ2
      have hEx2 : Prov Δ3 _ := pushRun_elim_succ 623 (by decide) (termBelow_num 800 dX) (tbv 700) tb0 (tbv 621)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v hv1)
          (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 621)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 623 (by omega) (by omega)))
        (hGNF 623 (by omega) (by omega)) hEx2 ?_
      let Δ4 := Form.and (.eq (.var 621) (push7 dX (.var 623))) (PushRun (.num dX) (.var 700) .zero (.var 623)) :: Δ3
      have hE0 : Prov Δ4 _ := allE_below hv0 (.var 622) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (salvage7_boundIn _ _))))
        (tbv 622) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)),
        salvage7_subst _ _ hv0 (Or.inl (by decide)), term_subst_num, Term.subst, show (700 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 623) _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (salvage7_boundIn _ _))) (tbv 623) hE0
      simp only [Form.subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), salvage7_subst _ _ hv1 (Or.inl (by decide)),
        term_subst_num, Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv1 by decide, show (622 : Nat) ≠ hv1 by decide] at hE1
      exact salvage7_congr (to900 (termBelow_push7 dO (tbv 622))) (to900 (termBelow_push7 dX (tbv 623))) (to900v hv0) (to900v hv1)
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead assumeHead))))
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead)))
        (salvage7_cons_O (tbv 622) (tbv 623) (impE (impE hE1 (andER (weakHead assumeHead))) (andER assumeHead)))) hn
  have hE0 := allE_below hv0 rO _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (salvage7_boundIn _ _)))) hO hAll
  simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)),
    salvage7_subst _ _ hv0 (Or.inl (by decide)), term_subst_num, Term.subst,
    term_subst_of_not_free n hv0 rO (termBelow_not_mem hn (by omega))] at hE0
  have hE1 := allE_below hv1 rX _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (salvage7_boundIn _ _))) hX hE0
  simp only [Form.subst, pushRun_subst _ _ _ _ hv1 (Or.inl (by decide)), salvage7_subst _ _ hv1 (Or.inl (by decide)),
    term_subst_num, Term.subst, ↓reduceIte,
    term_subst_of_not_free n hv1 rX (termBelow_not_mem hn (by omega)),
    term_subst_of_not_free rO hv1 rX (termBelow_not_mem hO (by omega))] at hE1
  exact impE (impE hE1 h1) h2

/-! ## 2. `Paint7Rev (xs acc out)` (`dX, dO ↦ dO`, `dP ↦ dE`, reversed onto `acc`) -/

def paint7RevBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0)))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (tup3 (push7 dX (.var hv0)) (.var hv1) (.var hv2))))
                                        (.req (tup3 (.var hv0) (push7 dO (.var hv1)) (.var hv2)))))))
  (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2))))
                                        (.req (tup3 (.var hv0) (push7 dE (.var hv1)) (.var hv2)))))))
       (.ex hv0 (.ex hv1 (.ex hv2 (.and (.pure (.eq (.var hornV) (tup3 (push7 dO (.var hv0)) (.var hv1) (.var hv2))))
                                        (.req (tup3 (.var hv0) (push7 dO (.var hv1)) (.var hv2)))))))))

theorem paint7RevBody_valid : paint7RevBody.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Paint7Rev (xs acc out : Term) : Form := hornDerivable paint7RevBody (tup3 xs acc out)

theorem paint7Rev_boundIn (xs acc out : Term) : AllBoundIn 800 906 (Paint7Rev xs acc out) :=
  hornDerivable_boundIn paint7RevBody_valid _
theorem paint7Rev_freeVars (xs acc out : Term) (u : Nat) (h : u ∈ (Paint7Rev xs acc out).freeVars) :
    u ∈ xs.vars ∨ u ∈ acc.vars ∨ u ∈ out.vars :=
  mem_tup3_vars (hornDerivable_freeVars paint7RevBody_valid (tup3 xs acc out) u h)
theorem paint7Rev_not_free {xs acc out : Term} {u : Nat} (h1 : u ∉ xs.vars) (h2 : u ∉ acc.vars) (h3 : u ∉ out.vars) :
    u ∉ (Paint7Rev xs acc out).freeVars := fun hm => by
  rcases paint7Rev_freeVars xs acc out u hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
theorem paint7Rev_subst (xs acc out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Paint7Rev xs acc out).subst v s = Paint7Rev (xs.subst v s) (acc.subst v s) (out.subst v s) := by
  unfold Paint7Rev; rw [hornDerivable_subst paint7RevBody_valid (tup3 xs acc out) hv s, tup3_subst]

private theorem paint7Rev_eval_subst (t : Term) :
    (paint7RevBody.eval (hornDerivable paint7RevBody)).subst hornV t =
    .or (.ex hv0 (.eq t (tup3 .zero (.var hv0) (.var hv0))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq t (tup3 (push7 dX (.var hv0)) (.var hv1) (.var hv2))) (Paint7Rev (.var hv0) (push7 dO (.var hv1)) (.var hv2))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq t (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2))) (Paint7Rev (.var hv0) (push7 dE (.var hv1)) (.var hv2))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq t (tup3 (push7 dO (.var hv0)) (.var hv1) (.var hv2))) (Paint7Rev (.var hv0) (push7 dO (.var hv1)) (.var hv2)))))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var hornV) (tup3 (push7 dX (.var hv0)) (.var hv1) (.var hv2))) (hornDerivable paint7RevBody (tup3 (.var hv0) (push7 dO (.var hv1)) (.var hv2)))))))
    (.or (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var hornV) (tup3 (push7 dP (.var hv0)) (.var hv1) (.var hv2))) (hornDerivable paint7RevBody (tup3 (.var hv0) (push7 dE (.var hv1)) (.var hv2)))))))
         (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (.var hornV) (tup3 (push7 dO (.var hv0)) (.var hv1) (.var hv2))) (hornDerivable paint7RevBody (tup3 (.var hv0) (push7 dO (.var hv1)) (.var hv2)))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup3_subst, push7_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst paint7RevBody_valid (tup3 (.var hv0) (push7 dO (.var hv1)) (.var hv2)) (x := hornV) (Or.inl (by decide)),
    hornDerivable_subst paint7RevBody_valid (tup3 (.var hv0) (push7 dE (.var hv1)) (.var hv2)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem paint7Rev_congr {Γ : List Form} {x1 a1 o1 x2 a2 o2 : Term}
    (hx1 : TermOutside 900 906 x1) (ha1 : TermOutside 900 906 a1) (ho1 : TermOutside 900 906 o1)
    (hx2 : TermOutside 900 906 x2) (ha2 : TermOutside 900 906 a2) (ho2 : TermOutside 900 906 o2)
    (ex : Prov Γ (.eq x1 x2)) (ea : Prov Γ (.eq a1 a2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Paint7Rev x1 a1 o1)) : Prov Γ (Paint7Rev x2 a2 o2) :=
  hornDerivable_congr_any paint7RevBody_valid (termOutside_tup3 hx1 ha1 ho1) (termOutside_tup3 hx2 ha2 ho2)
    (tup3_congr ex ea eo) h

theorem paint7Rev_nil {Γ : List Form} {acc : Term} (ha : TermBelow 800 acc) :
    Prov Γ (Paint7Rev .zero acc acc) := by
  apply horn_intro paint7RevBody_valid (termBelow_tup3 tb0 ha ha)
  rw [paint7Rev_eval_subst]
  refine orIL (exI_below hv0 acc _ (allBoundIn_eq _ _ _ _) ha ?_)
  simp only [Form.subst, tup3_subst, Term.subst, ↓reduceIte, term_subst_of_not_free acc hv0 acc (termBelow_not_mem ha (by omega))]
  exact eqRefl _

private theorem paint7Rev_cons_aux {Γ : List Form} (di dp : Nat) {t acc out : Term}
    (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev t (push7 dp acc) out)) :
    Prov Γ (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (tup3 (push7 di t) acc out)
      (tup3 (push7 di (.var hv0)) (.var hv1) (.var hv2))) (Paint7Rev (.var hv0) (push7 dp (.var hv1)) (.var hv2)))))) := by
  refine exI_below hv0 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (paint7Rev_boundIn _ _ _)))) ht ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    tup3_subst, push7_subst, paint7Rev_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free acc hv0 t (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv0 t (termBelow_not_mem ho (by omega))]
  refine exI_below hv1 acc _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (paint7Rev_boundIn _ _ _))) ha ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte, tup3_subst, push7_subst,
    paint7Rev_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv1 acc (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free acc hv1 acc (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv1 acc (termBelow_not_mem ho (by omega))]
  refine exI_below hv2 out _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (paint7Rev_boundIn _ _ _)) ho ?_
  simp only [Form.subst, tup3_subst, push7_subst, paint7Rev_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv2 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free acc hv2 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv2 out (termBelow_not_mem ho (by omega))]
  exact andI (eqRefl _) h

theorem paint7Rev_cons_X {Γ : List Form} {t acc out : Term}
    (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev t (push7 dO acc) out)) : Prov Γ (Paint7Rev (push7 dX t) acc out) := by
  apply horn_intro paint7RevBody_valid (termBelow_tup3 (termBelow_push7 dX ht) ha ho)
  rw [paint7Rev_eval_subst]; exact orIR (orIL (paint7Rev_cons_aux dX dO ht ha ho h))

theorem paint7Rev_cons_P {Γ : List Form} {t acc out : Term}
    (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev t (push7 dE acc) out)) : Prov Γ (Paint7Rev (push7 dP t) acc out) := by
  apply horn_intro paint7RevBody_valid (termBelow_tup3 (termBelow_push7 dP ht) ha ho)
  rw [paint7Rev_eval_subst]; exact orIR (orIR (orIL (paint7Rev_cons_aux dP dE ht ha ho h)))

theorem paint7Rev_cons_O {Γ : List Form} {t acc out : Term}
    (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev t (push7 dO acc) out)) : Prov Γ (Paint7Rev (push7 dO t) acc out) := by
  apply horn_intro paint7RevBody_valid (termBelow_tup3 (termBelow_push7 dO ht) ha ho)
  rw [paint7Rev_eval_subst]; exact orIR (orIR (orIR (paint7Rev_cons_aux dO dO ht ha ho h)))

theorem paint7Rev_elim_nil {Γ : List Form} {acc out : Term} (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev .zero acc out)) : Prov Γ (.eq out acc) := by
  have hClosed : Prov [] (.imp (Paint7Rev .zero acc out) (.eq out acc)) := by
    refine impI ?_
    have he : Prov [Paint7Rev .zero acc out] _ := horn_elim paint7RevBody_valid (termBelow_tup3 tb0 ha ho) assumeHead
    rw [paint7Rev_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u [Paint7Rev .zero acc out] := fun u _ _ =>
      freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]) (termBelow_not_mem ha (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 802 → u ∉ (Form.eq out acc).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (termBelow_not_mem ha (by omega))
    have hNFEx : ∀ (a b : Nat) (u : Nat), 800 ≤ u → u ≤ 802 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (tup3 .zero acc out) (tup3 (push7 a (.var hv0)) (.var hv1) (.var hv2))) (Paint7Rev (.var hv0) (push7 b (.var hv1)) (.var hv2)))))).freeVars := fun _ _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · have h2 : u = hv2 := by omega
          subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
    have hAbs : ∀ (a b : Nat) (ha1 : 0 < a) (Δ : List Form),
        FreshInCtx hv0 Δ → FreshInCtx hv1 Δ → FreshInCtx hv2 Δ →
        Prov (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (tup3 .zero acc out) (tup3 (push7 a (.var hv0)) (.var hv1) (.var hv2)))
          (Paint7Rev (.var hv0) (push7 b (.var hv1)) (.var hv2))))) :: Δ) (.eq out acc) := fun a b ha1 Δ hf0 hf1 hf2 => by
      refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) hf0)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) hf1)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) hf2)
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (zero_lt_num ha1)) (eqSymm (andEL (tup3_inj (andEL assumeHead)))))
    refine orE he ?_ (orE assumeHead
      (hAbs dX dO (by decide) _
        (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega))))
      (orE assumeHead
        (hAbs dP dE (by decide) _
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega))))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega))))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega)))))
        (hAbs dO dO (by decide) _
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega))))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega))))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))
            (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega)))))))
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
    exact eqTrans (andER (andER (tup3_inj assumeHead))) (eqSymm (andEL (andER (tup3_inj assumeHead))))
  exact impE (ofDerives hClosed) h

private theorem paint7Rev_elim_cons_gen {Γ : List Form} (di dp : Nat)
    (hdi1 : 0 < di) (hdi7 : di < 7)
    (hMatch : (di = dX ∧ dp = dO) ∨ (di = dP ∧ dp = dE) ∨ (di = dO ∧ dp = dO))
    {t acc out : Term} (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev (push7 di t) acc out)) : Prov Γ (Paint7Rev t (push7 dp acc) out) := by
  let Q := Paint7Rev t (push7 dp acc) out
  have hClosed : Prov [] (.imp (Paint7Rev (push7 di t) acc out) Q) := by
    refine impI ?_
    have he : Prov [Paint7Rev (push7 di t) acc out] _ := horn_elim paint7RevBody_valid (termBelow_tup3 (termBelow_push7 di ht) ha ho) assumeHead
    rw [paint7Rev_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 802 → FreshInCtx u [Paint7Rev (push7 di t) acc out] := fun u _ _ =>
      freshInCtx_cons (paint7Rev_not_free (not_mem_push7 (termBelow_not_mem ht (by omega)))
        (termBelow_not_mem ha (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 802 → u ∉ Q.freeVars := fun u _ _ =>
      paint7Rev_not_free (termBelow_not_mem ht (by omega)) (not_mem_push7 (termBelow_not_mem ha (by omega))) (termBelow_not_mem ho (by omega))
    have hNFEx : ∀ (a b : Nat) (u : Nat), 800 ≤ u → u ≤ 802 →
        u ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (tup3 (push7 di t) acc out) (tup3 (push7 a (.var hv0)) (.var hv1) (.var hv2))) (Paint7Rev (.var hv0) (push7 b (.var hv1)) (.var hv2)))))).freeVars := fun _ _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · by_cases h1 : u = hv1
        · subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
        · have h2 : u = hv2 := by omega
          subst h2; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))
    have hBranch : ∀ (a b : Nat) (ha7 : a < 7) (hEq : di = a → dp = b) (Δ : List Form),
        FreshInCtx hv0 Δ → FreshInCtx hv1 Δ → FreshInCtx hv2 Δ →
        Prov (.ex hv0 (.ex hv1 (.ex hv2 (.and (.eq (tup3 (push7 di t) acc out) (tup3 (push7 a (.var hv0)) (.var hv1) (.var hv2)))
          (Paint7Rev (.var hv0) (push7 b (.var hv1)) (.var hv2))))) :: Δ) Q := fun a b ha7 hEq Δ hf0 hf1 hf2 => by
      refine exE3 hv0 hv1 hv2
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) hf0)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) hf1)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) hf2)
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) assumeHead ?_
      by_cases hda : di = a
      · have hdb : dp = b := hEq hda
        subst hda; subst hdb
        let b0 := Form.and (.eq (tup3 (push7 di t) acc out) (tup3 (push7 di (.var hv0)) (.var hv1) (.var hv2))) (Paint7Rev (.var hv0) (push7 dp (.var hv1)) (.var hv2))
        have hT : Prov (b0 :: .ex hv0 (.ex hv1 (.ex hv2 b0)) :: Δ) _ := tup3_inj (andEL assumeHead)
        exact paint7Rev_congr (to900v hv0) (termOutside_of_below (termBelow_push7 dp (termBelow_var (by decide)))) (to900v hv2)
          (to900 ht) (to900 (termBelow_push7 dp ha)) (to900 ho)
          (eqSymm (push7_inj_same hdi7 (andEL hT))) (push7_congr dp (eqSymm (andEL (andER hT)))) (eqSymm (andER (andER hT))) (andER assumeHead)
      · exact botE (negE (push7_ne_of_ne hdi7 ha7 hda) (andEL (tup3_inj (andEL assumeHead))))
    refine orE he ?_ (orE assumeHead
      (hBranch dX dO (by decide) (fun h => by rcases hMatch with ⟨_, rfl⟩ | ⟨h1, _⟩ | ⟨h1, _⟩; rfl; exact absurd (h.symm.trans h1) (by decide); exact absurd (h.symm.trans h1) (by decide))
        _ (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega))))
      (orE assumeHead
        (hBranch dP dE (by decide) (fun h => by rcases hMatch with ⟨h1, _⟩ | ⟨_, rfl⟩ | ⟨h1, _⟩; exact absurd (h.symm.trans h1) (by decide); rfl; exact absurd (h.symm.trans h1) (by decide))
          _ (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))
              (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega))))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))
              (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega))))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))
              (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega)))))
        (hBranch dO dO (by decide) (fun h => by rcases hMatch with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, rfl⟩; exact absurd (h.symm.trans h1) (by decide); exact absurd (h.symm.trans h1) (by decide); rfl)
          _ (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))
              (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv0 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv0 (by omega) (by omega)) (hNFEx dO dO hv0 (by omega) (by omega)))) (hFr hv0 (by omega) (by omega))))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))
              (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv1 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv1 (by omega) (by omega)) (hNFEx dO dO hv1 (by omega) (by omega)))) (hFr hv1 (by omega) (by omega))))
          (freshInCtx_cons (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))
              (freshInCtx_cons (not_mem_freeVars_or (hNFEx dX dO hv2 (by omega) (by omega)) (not_mem_freeVars_or (hNFEx dP dE hv2 (by omega) (by omega)) (hNFEx dO dO hv2 (by omega) (by omega)))) (hFr hv2 (by omega) (by omega)))))))
    refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
    exact botE (negE (push7T_ne_zero (zero_lt_num hdi1)) (andEL (tup3_inj assumeHead)))
  exact impE (ofDerives hClosed) h

theorem paint7Rev_elim_cons_X {Γ : List Form} {t acc out : Term}
    (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev (push7 dX t) acc out)) : Prov Γ (Paint7Rev t (push7 dO acc) out) :=
  paint7Rev_elim_cons_gen dX dO (by decide) (by decide) (Or.inl ⟨rfl, rfl⟩) ht ha ho h

theorem paint7Rev_elim_cons_P {Γ : List Form} {t acc out : Term}
    (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev (push7 dP t) acc out)) : Prov Γ (Paint7Rev t (push7 dE acc) out) :=
  paint7Rev_elim_cons_gen dP dE (by decide) (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)) ht ha ho h

theorem paint7Rev_elim_cons_O {Γ : List Form} {t acc out : Term}
    (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Paint7Rev (push7 dO t) acc out)) : Prov Γ (Paint7Rev t (push7 dO acc) out) :=
  paint7Rev_elim_cons_gen dO dO (by decide) (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩)) ht ha ho h

theorem paint7Rev_total {Γ : List Form} (outV : Nat) {xs acc : Term}
    (ho : outV < 800) (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho_nf : outV ∉ xs.vars ∧ outV ∉ acc.vars)
    (hP : Prov Γ (PreData7 xs)) : Prov Γ (.ex outV (Paint7Rev xs acc (.var outV))) := by
  let F (x' a' : Term) : Form := .imp (PreData7 x') (.ex hv0 (Paint7Rev x' a' (.var hv0)))
  have hFB : ∀ x' a', AllBoundIn 800 906 (F x' a') := fun _ _ =>
    allBoundIn_imp (preData7_boundIn _) (allBoundIn_ex (by omega) (by omega) (paint7Rev_boundIn _ _ _))
  have hFFV : ∀ x' a' z, z ∈ (F x' a').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars := fun _ _ z hz => by
    simp only [F, Form.ex, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | ⟨h, h0⟩
    · exact Or.inl (preData7_freeVars _ z h)
    · rcases paint7Rev_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' a' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' a').subst v s = F (x'.subst v s) (a'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      preData7_subst _ v (by omega), paint7Rev_subst _ _ _ v (by omega), Term.subst]
  have hEx := impE (strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI ?_
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    let Δ0 := [PreData7 (.var 700), IH]
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    have hFr0 : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u hu) (freshInCtx_nil _))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 621 → u ∉ (Form.ex hv0 (Paint7Rev (.var 700) (.var 710) (.var hv0))).freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (paint7Rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    let stepD (di dp : Nat) (h1 : 0 < di)
        (hCons : ∀ {Δ : List Form} {t a o : Term}, TermBelow 800 t → TermBelow 800 a → TermBelow 800 o →
          Prov Δ (Paint7Rev t (push7 dp a) o) → Prov Δ (Paint7Rev (push7 di t) a o)) :
        Prov (.and (.eq (.var 700) (push7 di (.var 620))) (PreData7 (.var 620)) :: Δ0) (.ex hv0 (Paint7Rev (.var 700) (.var 710) (.var hv0))) := by
      let bC := Form.and (.eq (.var 700) (push7 di (.var 620))) (PreData7 (.var 620))
      have hlt : Prov (bC :: Δ0) (.lt (.var 620) (.var 700)) := ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 h1 (.var 620))
      have hIH := impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 620) (termBelow_push7 dp (tbv 710)) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
      have hbC_nf : ∀ u, (u = hv0 ∨ u = 621) → u ∉ bC.freeVars := fun u hu =>
        not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (preData7_not_free (by simp [Term.vars]; omega))
      refine exE hv0 (freshInCtx_cons (hbC_nf hv0 (Or.inl rfl)) (hFr0 hv0 (Or.inl rfl))) (not_mem_freeVars_ex_self hv0 _) hIH ?_
      refine exE 621 (freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])) (by simp [Term.vars]))
        (freshInCtx_cons (hbC_nf 621 (Or.inr rfl)) (hFr0 621 (Or.inr ⟨by omega, by omega⟩))))
        (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv0) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv0) :: Paint7Rev (.var 620) (push7 dp (.var 710)) (.var hv0) :: bC :: Δ0
      have hP621 : Prov Δ2 _ := paint7Rev_congr (to900v 620) (to900 (termBelow_push7 dp (tbv 710))) (to900v hv0)
        (to900v 620) (to900 (termBelow_push7 dp (tbv 710))) (to900v 621) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      refine exI_below hv0 (.var 621) _ (paint7Rev_boundIn _ _ _) (tbv 621) ?_
      simp only [paint7Rev_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide]
      exact paint7Rev_congr (to900 (termBelow_push7 di (tbv 620))) (to900v 710) (to900v 621)
        (to900v 700) (to900v 710) (to900v 621) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _) (eqRefl _)
        (hCons (tbv 620) (tbv 710) (tbv 621) hP621)
    refine preData7_cases 620 (by decide) (tbv 700) (by simp [Term.vars]) (hFr0 620 (Or.inr ⟨by omega, by omega⟩))
      (hGNF 620 (by omega) (by omega)) assumeHead ?_
      (stepD dX dO (by decide) paint7Rev_cons_X) (stepD dP dE (by decide) paint7Rev_cons_P) (stepD dO dO (by decide) paint7Rev_cons_O)
    refine exI_below hv0 (.var 710) _ (paint7Rev_boundIn _ _ _) (tbv 710) ?_
    simp only [paint7Rev_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide]
    exact paint7Rev_congr (to900 tb0) (to900v 710) (to900v 710) (to900v 700) (to900v 710) (to900v 710)
      (eqSymm assumeHead) (eqRefl _) (eqRefl _) (paint7Rev_nil (tbv 710))) hxs ha) hP
  have hRen : Prov [] (.imp (.ex hv0 (Paint7Rev xs acc (.var hv0))) (.ex outV (Paint7Rev xs acc (.var outV)))) := by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (paint7Rev_not_free (termBelow_not_mem hxs (by omega)) (termBelow_not_mem ha (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_)
    have hb0 : outV ∉ (Paint7Rev xs acc (.var hv0)).freeVars := paint7Rev_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega)
    refine exE outV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb0)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (paint7Rev_congr (to900 hxs) (to900 ha) (to900v hv0) (to900 hxs) (to900 ha) (to900 (termBelow_var ho))
      (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRen) hEx

theorem paint7Rev_unique {Γ : List Form} {xs acc o1 o2 : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hP : Prov Γ (PreData7 xs)) (h1 : Prov Γ (Paint7Rev xs acc o1)) (h2 : Prov Γ (Paint7Rev xs acc o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (x' a' o' : Term) : Form :=
    .imp (PreData7 x') (.imp (Paint7Rev x' a' o') (.all hv0 (.imp (Paint7Rev x' a' (.var hv0)) (.eq o' (.var hv0)))))
  have hFB : ∀ x' a' o', AllBoundIn 800 906 (F x' a' o') := fun _ _ _ =>
    allBoundIn_imp (preData7_boundIn _) (allBoundIn_imp (paint7Rev_boundIn _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (paint7Rev_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))
  have hFFV : ∀ x' a' o' z, z ∈ (F x' a' o').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (preData7_freeVars _ z h)
    · exact paint7Rev_freeVars _ _ _ z h
    · rcases paint7Rev_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases h with h | h
      · exact Or.inr (Or.inr h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' a' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' a' o').subst v s = F (x'.subst v s) (a'.subst v s) (o'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      preData7_subst _ v (by omega), paint7Rev_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (preData7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Paint7Rev (.var 700) (.var 710) (.var hv0), Paint7Rev (.var 700) (.var 710) (.var 711), PreData7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 621 → u ∉ (Form.eq (.var 711) (.var hv0)).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hP2 : Prov Δ1 (Paint7Rev (.var 700) (.var 710) (.var 620)) :=
      paint7Rev_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    let stepD (di dp : Nat) (h1 : 0 < di)
        (hElim : ∀ {Δ : List Form} {t a o : Term}, TermBelow 800 t → TermBelow 800 a → TermBelow 800 o →
          Prov Δ (Paint7Rev (push7 di t) a o) → Prov Δ (Paint7Rev t (push7 dp a) o)) :
        Prov (.and (.eq (.var 700) (push7 di (.var 621))) (PreData7 (.var 621)) :: Δ1) (.eq (.var 711) (.var hv0)) := by
      let Δ2 := Form.and (.eq (.var 700) (push7 di (.var 621))) (PreData7 (.var 621)) :: Δ1
      have h1' : Prov Δ2 _ := hElim (tbv 621) (tbv 710) (tbv 711)
        (paint7Rev_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7 di (tbv 621))) (to900v 710) (to900v 711)
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have h2' : Prov Δ2 _ := hElim (tbv 621) (tbv 710) (tbv 620)
        (paint7Rev_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7 di (tbv 621))) (to900v 710) (to900v 620)
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead hP2))
      have hlt : Prov Δ2 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL assumeHead)) (tail_lt_push7 h1 (.var 621))
      have hIH := impE (impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 621) (termBelow_push7 dp (tbv 710)) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt) (andER assumeHead)) h1'
      have hE := allE_below hv0 (.var 620) _ (allBoundIn_imp (paint7Rev_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) (tbv 620) hIH
      simp only [Form.subst, paint7Rev_subst _ _ _ hv0 (Or.inl (by decide)), push7_subst, Term.subst, ↓reduceIte,
        show (621 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE
      exact eqTrans (impE hE h2') (weakHead assumeHead)
    refine preData7_cases 621 (by decide) (tbv 700) (by simp [Term.vars])
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
      (hGNF 621 (by omega) (by omega)) (weakHead (weakHead (weakHead assumeHead))) ?_
      (stepD dX dO (by decide) paint7Rev_elim_cons_X) (stepD dP dE (by decide) paint7Rev_elim_cons_P) (stepD dO dO (by decide) paint7Rev_elim_cons_O)
    have hE1 : Prov (.eq (.var 700) .zero :: Δ1) _ := paint7Rev_elim_nil (tbv 710) (tbv 711)
      (paint7Rev_congr (to900v 700) (to900v 710) (to900v 711) (to900 tb0) (to900v 710) (to900v 711) assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
    have hE2 : Prov (.eq (.var 700) .zero :: Δ1) _ := paint7Rev_elim_nil (tbv 710) (tbv 620)
      (paint7Rev_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hP2))
    exact eqTrans hE1 (eqTrans (eqSymm hE2) (weakHead assumeHead))) hxs ha ho1
  have hE := allE_below hv0 o2 _ (allBoundIn_imp (paint7Rev_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) ho2 (impE (impE hAll hP) h1)
  simp only [Form.subst, paint7Rev_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 o2 (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free acc hv0 o2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free o1 hv0 o2 (termBelow_not_mem ho1 (by omega))] at hE
  exact impE hE h2

/-- Key `low6` lemma: salvaging `xs` leaves `Paint7Rev` completely unchanged! -/
theorem paint7Rev_salvage {Γ : List Form} {xs s acc out : Term}
    (hxs : TermBelow 800 xs) (hs : TermBelow 800 s) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (hP : Prov Γ (PreData7 xs)) (hS : Prov Γ (Salvage7 xs s)) (hR : Prov Γ (Paint7Rev xs acc out)) :
    Prov Γ (Paint7Rev s acc out) := by
  let F (x' a' o' : Term) : Form :=
    .imp (PreData7 x') (.imp (Paint7Rev x' a' o') (.all hv0 (.imp (Salvage7 x' (.var hv0)) (Paint7Rev (.var hv0) a' o'))))
  have hFB : ∀ x' a' o', AllBoundIn 800 906 (F x' a' o') := fun _ _ _ =>
    allBoundIn_imp (preData7_boundIn _) (allBoundIn_imp (paint7Rev_boundIn _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (salvage7_boundIn _ _) (paint7Rev_boundIn _ _ _))))
  have hFFV : ∀ x' a' o' z, z ∈ (F x' a' o').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (preData7_freeVars _ z h)
    · exact paint7Rev_freeVars _ _ _ z h
    · rcases salvage7_freeVars _ _ z h with h | h
      · exact Or.inl h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases paint7Rev_freeVars _ _ _ z h with h | h | h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
  have hFSub : ∀ x' a' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s',
      (F x' a' o').subst v s' = F (x'.subst v s') (a'.subst v s') (o'.subst v s') := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      preData7_subst _ v (by omega), salvage7_subst _ _ v (by omega), paint7Rev_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 622)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (preData7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Salvage7 (.var 700) (.var hv0), Paint7Rev (.var 700) (.var 710) (.var 711), PreData7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (paint7Rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 622 → u ∉ (Paint7Rev (.var hv0) (.var 710) (.var 711)).freeVars := fun u _ _ =>
      paint7Rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 622 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hS620 : Prov Δ1 (Salvage7 (.var 700) (.var 620)) :=
      salvage7_congr (to900v 700) (to900v hv0) (to900v 700) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    let stepD (di do_ dp : Nat) (h1 : 0 < di)
        (hSE : ∀ {Δ : List Form} (rV : Nat) {t o : Term}, rV < 800 → TermBelow 800 t → TermBelow 800 o →
          (rV ∉ t.vars ∧ rV ∉ o.vars) → Prov Δ (Salvage7 (push7 di t) o) → Prov Δ (.ex rV (.and (.eq o (push7 do_ (.var rV))) (Salvage7 t (.var rV)))))
        (hPE : ∀ {Δ : List Form} {t a o : Term}, TermBelow 800 t → TermBelow 800 a → TermBelow 800 o →
          Prov Δ (Paint7Rev (push7 di t) a o) → Prov Δ (Paint7Rev t (push7 dp a) o))
        (hPC : ∀ {Δ : List Form} {t a o : Term}, TermBelow 800 t → TermBelow 800 a → TermBelow 800 o →
          Prov Δ (Paint7Rev t (push7 dp a) o) → Prov Δ (Paint7Rev (push7 do_ t) a o)) :
        Prov (.and (.eq (.var 700) (push7 di (.var 621))) (PreData7 (.var 621)) :: Δ1) (Paint7Rev (.var hv0) (.var 710) (.var 711)) := by
      let Δ2 := Form.and (.eq (.var 700) (push7 di (.var 621))) (PreData7 (.var 621)) :: Δ1
      have hExS : Prov Δ2 _ := hSE 622 (by decide) (tbv 621) (tbv 620) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (salvage7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7 di (tbv 621))) (to900v 620) (andEL assumeHead) (eqRefl _) (weakHead hS620))
      refine exE 622 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (preData7_not_free (by simp [Term.vars]))) (hFr1 622 (by omega) (by omega))) (hGNF 622 (by omega) (by omega)) hExS ?_
      let Δ3 := Form.and (.eq (.var 620) (push7 do_ (.var 622))) (Salvage7 (.var 621) (.var 622)) :: Δ2
      have hPt : Prov Δ3 (Paint7Rev (.var 621) (push7 dp (.var 710)) (.var 711)) := hPE (tbv 621) (tbv 710) (tbv 711)
        (paint7Rev_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7 di (tbv 621))) (to900v 710) (to900v 711)
          (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hlt : Prov Δ3 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 h1 (.var 621))
      have hIH := impE (impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 621) (termBelow_push7 dp (tbv 710)) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hlt) (andER (weakHead assumeHead))) hPt
      have hE := allE_below hv0 (.var 622) _ (allBoundIn_imp (salvage7_boundIn _ _) (paint7Rev_boundIn _ _ _)) (tbv 622) hIH
      simp only [Form.subst, salvage7_subst _ _ hv0 (Or.inl (by decide)), paint7Rev_subst _ _ _ hv0 (Or.inl (by decide)),
        push7_subst, Term.subst, ↓reduceIte, show (621 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE
      exact paint7Rev_congr (to900 (termBelow_push7 do_ (tbv 622))) (to900v 710) (to900v 711) (to900v hv0) (to900v 710) (to900v 711)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead assumeHead))) (eqRefl _) (eqRefl _)
        (hPC (tbv 622) (tbv 710) (tbv 711) (impE hE (andER assumeHead)))
    refine preData7_cases 621 (by decide) (tbv 700) (by simp [Term.vars]) (hFr1 621 (by omega) (by omega))
      (hGNF 621 (by omega) (by omega)) (weakHead (weakHead (weakHead assumeHead))) ?_
      (stepD dX dX dO (by decide) salvage7_elim_cons_X paint7Rev_elim_cons_X paint7Rev_cons_X)
      (stepD dP dP dE (by decide) salvage7_elim_cons_P paint7Rev_elim_cons_P paint7Rev_cons_P)
      (stepD dO dX dO (by decide) salvage7_elim_cons_O paint7Rev_elim_cons_O paint7Rev_cons_X)
    have hE : Prov (.eq (.var 700) .zero :: Δ1) _ := salvage7_elim_nil (tbv 620)
      (salvage7_congr (to900v 700) (to900v 620) (to900 tb0) (to900v 620) assumeHead (eqRefl _) (weakHead hS620))
    exact paint7Rev_congr (to900v 700) (to900v 710) (to900v 711) (to900v hv0) (to900v 710) (to900v 711)
      (eqTrans assumeHead (eqTrans (eqSymm hE) (weakHead assumeHead))) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead)))) hxs ha ho
  have hE := allE_below hv0 s _ (allBoundIn_imp (salvage7_boundIn _ _) (paint7Rev_boundIn _ _ _)) hs (impE (impE hAll hP) hR)
  simp only [Form.subst, salvage7_subst _ _ hv0 (Or.inl (by decide)), paint7Rev_subst _ _ _ hv0 (Or.inl (by decide)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 s (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free acc hv0 s (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv0 s (termBelow_not_mem ho (by omega))] at hE
  exact impE hE hS

theorem salvage7_push7 {Γ : List Form} {xs ys sx sy xy out : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hsx : TermBelow 800 sx)
    (hsy : TermBelow 800 sy) (hxy : TermBelow 800 xy) (ho : TermBelow 800 out)
    (hP : Prov Γ (PreData7 xs)) (hSx : Prov Γ (Salvage7 xs sx)) (hSy : Prov Γ (Salvage7 ys sy))
    (hP1 : Prov Γ (Push7 xs ys xy)) (hP2 : Prov Γ (Push7 sx sy out)) :
    Prov Γ (Salvage7 xy out) := by
  let F (x' y' sy' : Term) : Form :=
    .imp (PreData7 x') (.imp (Salvage7 y' sy') (.all hv0 (.all hv1 (.all hv2
      (.imp (Salvage7 x' (.var hv0)) (.imp (Push7 x' y' (.var hv1)) (.imp (Push7 (.var hv0) sy' (.var hv2)) (Salvage7 (.var hv1) (.var hv2)))))))))
  have hFB : ∀ x' y' sy', AllBoundIn 800 906 (F x' y' sy') := fun _ _ _ =>
    allBoundIn_imp (preData7_boundIn _) (allBoundIn_imp (salvage7_boundIn _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (salvage7_boundIn _ _))))))))
  have hFFV : ∀ x' y' sy' z, z ∈ (F x' y' sy').freeVars → z ∈ x'.vars ∨ z ∈ y'.vars ∨ z ∈ sy'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨⟨⟨h | h | h | h, h2⟩, h1⟩, h0⟩
    · exact Or.inl (preData7_freeVars _ z h)
    · rcases salvage7_freeVars _ _ z h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases salvage7_freeVars _ _ z h with h | h
      · exact Or.inl h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; exact h1 (by simpa [Term.vars] using h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
      · exact Or.inr (Or.inr h)
      · exfalso; exact h2 (by simpa [Term.vars] using h)
    · rcases salvage7_freeVars _ _ z h with h | h
      · exfalso; exact h1 (by simpa [Term.vars] using h)
      · exfalso; exact h2 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' y' sy' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' y' sy').subst v s = F (x'.subst v s) (y'.subst v s) (sy'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
      preData7_subst _ v (by omega), salvage7_subst _ _ v (by omega), push7_subst_form _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u ≥ 800 ∨ (620 ≤ u ∧ u ≤ 626)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (preData7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl (by omega))) (freshInCtx_nil _))))
      (allI hv1 (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (preData7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv1 (Or.inl (by omega))) (freshInCtx_nil _))))
        (allI hv2 (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (preData7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv2 (Or.inl (by omega))) (freshInCtx_nil _))))
          (impI (impI (impI ?_)))))))
    let Δ0 := [Push7 (.var hv0) (.var 711) (.var hv2), Push7 (.var 700) (.var 710) (.var hv1),
               Salvage7 (.var 700) (.var hv0), Salvage7 (.var 710) (.var 711), PreData7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 626 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (freshInCtx_cons (preData7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 626 → u ∉ (Salvage7 (.var hv1) (.var hv2)).freeVars := fun u _ _ =>
      salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
      (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 622 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 622 (by omega) (by omega))))
      (hGNF 622 (by omega) (by omega)) (ex_eq_var 622 (.var hv2) (by simp [Term.vars])) ?_
    let Δ3 := Form.eq (.var 622) (.var hv2) :: Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr3 : ∀ u, 623 ≤ u → u ≤ 626 → FreshInCtx u Δ3 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))))
    have hSx3 : Prov Δ3 (Salvage7 (.var 700) (.var 620)) :=
      salvage7_congr (to900v 700) (to900v hv0) (to900v 700) (to900v 620) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead)))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hP1_3 : Prov Δ3 (Push7 (.var 700) (.var 710) (.var 621)) :=
      push7_form_congr (to900v 700) (to900v 710) (to900v hv1) (to900v 700) (to900v 710) (to900v 621)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hP2_3 : Prov Δ3 (Push7 (.var 620) (.var 711) (.var 622)) :=
      push7_form_congr (to900v hv0) (to900v 711) (to900v hv2) (to900v 620) (to900v 711) (to900v 622)
        (eqSymm (weakHead (weakHead assumeHead))) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead (weakHead assumeHead)))
    let stepD (di do_ : Nat) (h1 : 0 < di) (h2 : di < 7) (ho1 : 0 < do_) (ho2 : do_ < 7)
        (hSE : ∀ {Δ : List Form} (rV : Nat) {t o : Term}, rV < 800 → TermBelow 800 t → TermBelow 800 o →
          (rV ∉ t.vars ∧ rV ∉ o.vars) → Prov Δ (Salvage7 (push7 di t) o) → Prov Δ (.ex rV (.and (.eq o (push7 do_ (.var rV))) (Salvage7 t (.var rV)))))
        (hSC : ∀ {Δ : List Form} {t o : Term}, TermBelow 800 t → TermBelow 800 o → Prov Δ (Salvage7 t o) → Prov Δ (Salvage7 (push7 di t) (push7 do_ o))) :
        Prov (.and (.eq (.var 700) (push7 di (.var 623))) (PreData7 (.var 623)) :: Δ3) (Salvage7 (.var hv1) (.var hv2)) := by
      let Δ4 := Form.and (.eq (.var 700) (push7 di (.var 623))) (PreData7 (.var 623)) :: Δ3
      have hFr4 : ∀ u, 624 ≤ u → u ≤ 626 → FreshInCtx u Δ4 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (preData7_not_free (by simp [Term.vars]; omega))) (hFr3 u (by omega) (by omega))
      have hExS : Prov Δ4 _ := hSE 624 (by decide) (tbv 623) (tbv 620) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (salvage7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7 di (tbv 623))) (to900v 620) (andEL assumeHead) (eqRefl _) (weakHead hSx3))
      refine exE 624 (hFr4 624 (by omega) (by omega)) (hGNF 624 (by omega) (by omega)) hExS ?_
      let Δ5 := Form.and (.eq (.var 620) (push7 do_ (.var 624))) (Salvage7 (.var 623) (.var 624)) :: Δ4
      have hFr5 : ∀ u, 625 ≤ u → u ≤ 626 → FreshInCtx u Δ5 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega)))
          (salvage7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr4 u (by omega) (by omega))
      have hEx1 : Prov Δ5 _ := push7_elim_cons 625 (by decide) (termBelow_num 800 di) (tbv 623) (tbv 710) (tbv 621)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (zero_lt_num h1) (num_lt_radix h2)
        (push7_form_congr (to900v 700) (to900v 710) (to900v 621) (to900 (termBelow_push7 di (tbv 623))) (to900v 710) (to900v 621)
          (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead hP1_3)))
      refine exE 625 (hFr5 625 (by omega) (by omega)) (hGNF 625 (by omega) (by omega)) hEx1 ?_
      let Δ6 := Form.and (.eq (.var 621) (push7 di (.var 625))) (Push7 (.var 623) (.var 710) (.var 625)) :: Δ5
      have hEx2 : Prov Δ6 _ := push7_elim_cons 626 (by decide) (termBelow_num 800 do_) (tbv 624) (tbv 711) (tbv 622)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (zero_lt_num ho1) (num_lt_radix ho2)
        (push7_form_congr (to900v 620) (to900v 711) (to900v 622) (to900 (termBelow_push7 do_ (tbv 624))) (to900v 711) (to900v 622)
          (andEL (weakHead assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead hP2_3))))
      refine exE 626 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr5 626 (by omega) (by omega)))
        (hGNF 626 (by omega) (by omega)) hEx2 ?_
      let Δ7 := Form.and (.eq (.var 622) (push7 do_ (.var 626))) (Push7 (.var 624) (.var 711) (.var 626)) :: Δ6
      have hlt : Prov Δ7 (.lt (.var 623) (.var 700)) := ltRwR (.var 623) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (tail_lt_push7 h1 (.var 623))
      have hIH := impE (impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 623) (tbv 710) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))) hlt)
        (andER (weakHead (weakHead (weakHead assumeHead)))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      have hE0 := allE_below hv0 (.var 624) _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (salvage7_boundIn _ _)))))) (tbv 624) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        salvage7_subst _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (623 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 625) _ (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (salvage7_boundIn _ _))))) (tbv 625) hE0
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
        salvage7_subst _ _ hv1 (Or.inl (by decide)), push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst,
        show (623 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (624 : Nat) ≠ hv1 by decide] at hE1
      have hE2 := allE_below hv2 (.var 626) _
        (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (salvage7_boundIn _ _)))) (tbv 626) hE1
      simp only [Form.subst, salvage7_subst _ _ hv2 (Or.inl (by decide)), push7_subst_form _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (623 : Nat) ≠ hv2 by decide, show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide,
        show (624 : Nat) ≠ hv2 by decide, show (625 : Nat) ≠ hv2 by decide] at hE2
      have hRec := impE (impE (impE hE2 (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))) (andER assumeHead)
      exact salvage7_congr (to900 (termBelow_push7 di (tbv 625))) (to900 (termBelow_push7 do_ (tbv 626))) (to900v hv1) (to900v hv2)
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (hSC (tbv 625) (tbv 626) hRec)
    refine preData7_cases 623 (by decide) (tbv 700) (by simp [Term.vars]) (hFr3 623 (by omega) (by omega))
      (hGNF 623 (by omega) (by omega)) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_
      (stepD dX dX (by decide) (by decide) (by decide) (by decide) salvage7_elim_cons_X salvage7_cons_X)
      (stepD dP dP (by decide) (by decide) (by decide) (by decide) salvage7_elim_cons_P salvage7_cons_P)
      (stepD dO dX (by decide) (by decide) (by decide) (by decide) salvage7_elim_cons_O salvage7_cons_O)
    have hE0 : Prov (.eq (.var 700) .zero :: Δ3) _ := salvage7_elim_nil (tbv 620)
      (salvage7_congr (to900v 700) (to900v 620) (to900 tb0) (to900v 620) assumeHead (eqRefl _) (weakHead hSx3))
    have hE1 : Prov (.eq (.var 700) .zero :: Δ3) _ := push7_elim_nil (tbv 710) (tbv 621)
      (push7_form_congr (to900v 700) (to900v 710) (to900v 621) (to900 tb0) (to900v 710) (to900v 621) assumeHead (eqRefl _) (eqRefl _) (weakHead hP1_3))
    have hE2 : Prov (.eq (.var 700) .zero :: Δ3) _ := push7_elim_nil (tbv 711) (tbv 622)
      (push7_form_congr (to900v 620) (to900v 711) (to900v 622) (to900 tb0) (to900v 711) (to900v 622) hE0 (eqRefl _) (eqRefl _) (weakHead hP2_3))
    exact salvage7_congr (to900v 710) (to900v 711) (to900v hv1) (to900v hv2)
      (eqTrans (eqSymm hE1) (weakHead (weakHead assumeHead))) (eqTrans (eqSymm hE2) (weakHead assumeHead))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) hxs hys hsy
  have hE0 := allE_below hv0 sx _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (salvage7_boundIn _ _))))))
    hsx (impE (impE hAll hP) hSy)
  simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    salvage7_subst _ _ hv0 (Or.inl (by decide)), push7_subst_form _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv0 sx (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv0 sx (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free sy hv0 sx (termBelow_not_mem hsy (by omega))] at hE0
  have hE1 := allE_below hv1 xy _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (salvage7_boundIn _ _))))) hxy hE0
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    salvage7_subst _ _ hv1 (Or.inl (by decide)), push7_subst_form _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv1 xy (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv1 xy (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free sy hv1 xy (termBelow_not_mem hsy (by omega)),
    term_subst_of_not_free sx hv1 xy (termBelow_not_mem hsx (by omega))] at hE1
  have hE2 := allE_below hv2 out _
    (allBoundIn_imp (salvage7_boundIn _ _) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (salvage7_boundIn _ _)))) ho hE1
  simp only [Form.subst, salvage7_subst _ _ hv2 (Or.inl (by decide)), push7_subst_form _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv2 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv2 out (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free sy hv2 out (termBelow_not_mem hsy (by omega)),
    term_subst_of_not_free sx hv2 out (termBelow_not_mem hsx (by omega)),
    term_subst_of_not_free xy hv2 out (termBelow_not_mem hxy (by omega))] at hE2
  exact impE (impE (impE hE2 hSx) hP1) hP2

/-! ## 3. `Rev7Acc (xs acc out)` and `Rev7 (xs out)` (Radix-7 Reversal over `Nz7`) -/

def rev7AccBody : HornBody :=
  .or (.ex hv0 (.pure (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0)))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.and (.eq (.var hornV) (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
                           (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))))
              (.req (tup3 (.var hv1) (push7T (.var hv0) (.var hv2)) (.var hv3))))))))

theorem rev7AccBody_valid : rev7AccBody.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def Rev7Acc (xs acc out : Term) : Form := hornDerivable rev7AccBody (tup3 xs acc out)
abbrev Rev7 (xs out : Term) : Form := Rev7Acc xs .zero out

theorem rev7Acc_boundIn (xs acc out : Term) : AllBoundIn 800 906 (Rev7Acc xs acc out) :=
  hornDerivable_boundIn rev7AccBody_valid _
theorem rev7Acc_freeVars (xs acc out : Term) (u : Nat) (h : u ∈ (Rev7Acc xs acc out).freeVars) :
    u ∈ xs.vars ∨ u ∈ acc.vars ∨ u ∈ out.vars :=
  mem_tup3_vars (hornDerivable_freeVars rev7AccBody_valid (tup3 xs acc out) u h)
theorem rev7Acc_not_free {xs acc out : Term} {u : Nat} (h1 : u ∉ xs.vars) (h2 : u ∉ acc.vars) (h3 : u ∉ out.vars) :
    u ∉ (Rev7Acc xs acc out).freeVars := fun hm => by
  rcases rev7Acc_freeVars xs acc out u hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
theorem rev7Acc_subst (xs acc out : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (Rev7Acc xs acc out).subst v s = Rev7Acc (xs.subst v s) (acc.subst v s) (out.subst v s) := by
  unfold Rev7Acc; rw [hornDerivable_subst rev7AccBody_valid (tup3 xs acc out) hv s, tup3_subst]

private theorem rev7Acc_eval_subst (t : Term) :
    (rev7AccBody.eval (hornDerivable rev7AccBody)).subst hornV t =
    .or (.ex hv0 (.eq t (tup3 .zero (.var hv0) (.var hv0))))
        (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.and (.eq t (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
                      (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
                (Rev7Acc (.var hv1) (push7T (.var hv0) (.var hv2)) (.var hv3))))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (tup3 .zero (.var hv0) (.var hv0))))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.and (.eq (.var hornV) (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
                  (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix)))
            (hornDerivable rev7AccBody (tup3 (.var hv1) (push7T (.var hv0) (.var hv2)) (.var hv3))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup3_subst, push7T_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, show hv3 ≠ hornV by decide,
    ↓reduceIte, hornDerivable_subst rev7AccBody_valid (tup3 (.var hv1) (push7T (.var hv0) (.var hv2)) (.var hv3)) (x := hornV) (Or.inl (by decide)),
    radix, term_subst_num]
  rfl

theorem rev7Acc_congr {Γ : List Form} {x1 a1 o1 x2 a2 o2 : Term}
    (hx1 : TermOutside 900 906 x1) (ha1 : TermOutside 900 906 a1) (ho1 : TermOutside 900 906 o1)
    (hx2 : TermOutside 900 906 x2) (ha2 : TermOutside 900 906 a2) (ho2 : TermOutside 900 906 o2)
    (ex : Prov Γ (.eq x1 x2)) (ea : Prov Γ (.eq a1 a2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Rev7Acc x1 a1 o1)) : Prov Γ (Rev7Acc x2 a2 o2) :=
  hornDerivable_congr_any rev7AccBody_valid (termOutside_tup3 hx1 ha1 ho1) (termOutside_tup3 hx2 ha2 ho2)
    (tup3_congr ex ea eo) h

theorem rev7_congr {Γ : List Form} {x1 o1 x2 o2 : Term}
    (hx1 : TermOutside 900 906 x1) (ho1 : TermOutside 900 906 o1)
    (hx2 : TermOutside 900 906 x2) (ho2 : TermOutside 900 906 o2)
    (ex : Prov Γ (.eq x1 x2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (Rev7 x1 o1)) : Prov Γ (Rev7 x2 o2) :=
  rev7Acc_congr hx1 (to900 tb0) ho1 hx2 (to900 tb0) ho2 ex (eqRefl _) eo h

theorem rev7Acc_nil {Γ : List Form} {acc : Term} (ha : TermBelow 800 acc) : Prov Γ (Rev7Acc .zero acc acc) := by
  apply horn_intro rev7AccBody_valid (termBelow_tup3 tb0 ha ha)
  rw [rev7Acc_eval_subst]
  refine orIL (exI_below hv0 acc _ (allBoundIn_eq _ _ _ _) ha ?_)
  simp only [Form.subst, tup3_subst, Term.subst, ↓reduceIte, term_subst_of_not_free acc hv0 acc (termBelow_not_mem ha (by omega))]
  exact eqRefl _

theorem rev7Acc_cons {Γ : List Form} {d t acc out : Term}
    (hd : TermBelow 800 d) (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Rev7Acc t (push7T d acc) out)) : Prov Γ (Rev7Acc (push7T d t) acc out) := by
  apply horn_intro rev7AccBody_valid (termBelow_tup3 (termBelow_push7T hd ht) ha ho)
  rw [rev7Acc_eval_subst]
  refine orIR ?_
  refine exI_below hv0 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _)
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) (rev7Acc_boundIn _ _ _))))) hd ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, show hv3 ≠ hv0 by decide,
    ↓reduceIte, tup3_subst, push7T_subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), radix, term_subst_num, Term.subst,
    term_subst_of_not_free d hv0 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv0 d (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free acc hv0 d (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv0 d (termBelow_not_mem ho (by omega))]
  refine exI_below hv1 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (rev7Acc_boundIn _ _ _)))) ht ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    tup3_subst, push7T_subst, rev7Acc_subst _ _ _ hv1 (Or.inl (by decide)), term_subst_num, Term.subst,
    term_subst_of_not_free d hv1 t (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv1 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free acc hv1 t (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv1 t (termBelow_not_mem ho (by omega))]
  refine exI_below hv2 acc _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _)))
      (rev7Acc_boundIn _ _ _))) ha ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
    tup3_subst, push7T_subst, rev7Acc_subst _ _ _ hv2 (Or.inl (by decide)), term_subst_num, Term.subst,
    term_subst_of_not_free d hv2 acc (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv2 acc (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free acc hv2 acc (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv2 acc (termBelow_not_mem ho (by omega))]
  refine exI_below hv3 out _ (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _)
    (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_lt _ _ _ _))) (rev7Acc_boundIn _ _ _)) ho ?_
  simp only [Form.subst, tup3_subst, push7T_subst, rev7Acc_subst _ _ _ hv3 (Or.inl (by decide)), term_subst_num, Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv3 out (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free t hv3 out (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free acc hv3 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free out hv3 out (termBelow_not_mem ho (by omega))]
  exact andI (andI (eqRefl _) (andI hpos hlt)) h

theorem rev7Acc_elim_nil {Γ : List Form} {acc out : Term} (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (h : Prov Γ (Rev7Acc .zero acc out)) : Prov Γ (.eq out acc) := by
  have hClosed : Prov [] (.imp (Rev7Acc .zero acc out) (.eq out acc)) := by
    refine impI ?_
    have he : Prov [Rev7Acc .zero acc out] _ := horn_elim rev7AccBody_valid (termBelow_tup3 tb0 ha ho) assumeHead
    rw [rev7Acc_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u [Rev7Acc .zero acc out] := fun u _ _ =>
      freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (termBelow_not_mem ha (by omega)) (termBelow_not_mem ho (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Form.eq out acc).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem ho (by omega)) (termBelow_not_mem ha (by omega))
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact eqTrans (andER (andER (tup3_inj assumeHead))) (eqSymm (andEL (andER (tup3_inj assumeHead))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hFr hv3 (by omega) (by omega)))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (andEL (andER (andEL assumeHead)))) (eqSymm (andEL (tup3_inj (andEL (andEL assumeHead))))))
  exact impE (ofDerives hClosed) h

theorem rev7Acc_elim_cons {Γ : List Form} {d t acc out : Term}
    (hd : TermBelow 800 d) (ht : TermBelow 800 t) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (h : Prov Γ (Rev7Acc (push7T d t) acc out)) : Prov Γ (Rev7Acc t (push7T d acc) out) := by
  have hClosed : Prov [] (.imp (.lt .zero d) (.imp (.lt d radix) (.imp (Rev7Acc (push7T d t) acc out) (Rev7Acc t (push7T d acc) out)))) := by
    refine impI (impI (impI ?_))
    let Δ0 := [Rev7Acc (push7T d t) acc out, .lt d radix, .lt .zero d]
    have he : Prov Δ0 _ := horn_elim rev7AccBody_valid (termBelow_tup3 (termBelow_push7T hd ht) ha ho) assumeHead
    rw [rev7Acc_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 803 → FreshInCtx u Δ0 := fun u _ _ =>
      freshInCtx_cons (rev7Acc_not_free (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ht (by omega)))
        (termBelow_not_mem ha (by omega)) (termBelow_not_mem ho (by omega)))
        (freshInCtx_cons (by intro hm; simp only [Form.freeVars, radix, term_vars_num, List.mem_append, List.not_mem_nil, or_false] at hm; exact termBelow_not_mem hd (by omega) hm)
          (freshInCtx_cons (by intro hm; simp only [Form.freeVars, Term.vars, List.mem_append, List.not_mem_nil, false_or] at hm; exact termBelow_not_mem hd (by omega) hm) (freshInCtx_nil _)))
    have hG : ∀ u, 800 ≤ u → u ≤ 803 → u ∉ (Rev7Acc t (push7T d acc) out).freeVars := fun u _ _ =>
      rev7Acc_not_free (termBelow_not_mem ht (by omega)) (not_mem_push7T (termBelow_not_mem hd (by omega)) (termBelow_not_mem ha (by omega))) (termBelow_not_mem ho (by omega))
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega))) (hG hv0 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (weakHead (weakHead (weakHead (weakHead assumeHead))))) (andEL (tup3_inj assumeHead)))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (hFr hv0 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (hFr hv1 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (hFr hv2 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (hFr hv3 (by omega) (by omega)))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) (hG hv2 (by omega) (by omega)) (hG hv3 (by omega) (by omega)) assumeHead ?_
      let b0 := Form.and (.and (.eq (tup3 (push7T d t) acc out) (tup3 (push7T (.var hv0) (.var hv1)) (.var hv2) (.var hv3)))
        (.and (.lt .zero (.var hv0)) (.lt (.var hv0) radix))) (Rev7Acc (.var hv1) (push7T (.var hv0) (.var hv2)) (.var hv3))
      let Δ1 := b0 :: .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b0))) :: Δ0
      have hT : Prov Δ1 _ := tup3_inj (andEL (andEL assumeHead))
      have hLtD : Prov Δ1 (.lt d radix) := weakHead (weakHead (weakHead assumeHead))
      have hLtH : Prov Δ1 (.lt (.var hv0) radix) := andER (andER (andEL assumeHead))
      have hInj := push7T_inj hLtD hLtH (andEL hT)
      exact rev7Acc_congr (to900v hv1) (termOutside_of_below (termBelow_push7T (termBelow_var (by decide)) (termBelow_var (by decide)))) (to900v hv3)
        (to900 ht) (to900 (termBelow_push7T hd ha)) (to900 ho)
        (eqSymm (andER hInj)) (push7T_congr (eqSymm (andEL hInj)) (eqSymm (andEL (andER hT)))) (eqSymm (andER (andER hT))) (andER assumeHead)
  exact impE (impE (impE (ofDerives hClosed) hpos) hlt) h

theorem rev7Acc_total {Γ : List Form} (outV : Nat) {xs acc : Term}
    (ho : outV < 800) (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho_nf : outV ∉ xs.vars ∧ outV ∉ acc.vars)
    (hNz : Prov Γ (Nz7 xs)) : Prov Γ (.ex outV (Rev7Acc xs acc (.var outV))) := by
  let F (x' a' : Term) : Form := .imp (Nz7 x') (.ex hv0 (Rev7Acc x' a' (.var hv0)))
  have hFB : ∀ x' a', AllBoundIn 800 906 (F x' a') := fun _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_ex (by omega) (by omega) (rev7Acc_boundIn _ _ _))
  have hFFV : ∀ x' a' z, z ∈ (F x' a').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars := fun _ _ z hz => by
    simp only [F, Form.ex, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | ⟨h, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' a' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' a').subst v s = F (x'.subst v s) (a'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      nz7_subst _ v (by omega), rev7Acc_subst _ _ _ v (by omega), Term.subst]
  have hEx := impE (strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    refine impI ?_
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    let Δ0 := [Nz7 (.var 700), IH]
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 622)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    have hFr0 : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 622)) → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u hu) (freshInCtx_nil _))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 622 → u ∉ (Form.ex hv0 (Rev7Acc (.var 700) (.var 710) (.var hv0))).freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine nz7_cases 620 621 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr0 620 (Or.inr ⟨by omega, by omega⟩)) (hFr0 621 (Or.inr ⟨by omega, by omega⟩))
      (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega)) assumeHead ?_ ?_
    · refine exI_below hv0 (.var 710) _ (rev7Acc_boundIn _ _ _) (tbv 710) ?_
      simp only [rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide]
      exact rev7Acc_congr (to900 tb0) (to900v 710) (to900v 710) (to900v 700) (to900v 710) (to900v 710)
        (eqSymm assumeHead) (eqRefl _) (eqRefl _) (rev7Acc_nil (tbv 710))
    · let bC := Form.and (.and (.eq (.var 700) (push7T (.var 620) (.var 621))) (.and (.lt .zero (.var 620)) (.lt (.var 620) radix))) (Nz7 (.var 621))
      have hlt : Prov (bC :: Δ0) (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL (andEL assumeHead))) (tail_lt_push7T (andEL (andER (andEL assumeHead))))
      have hIH := impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 621) (termBelow_push7T (tbv 620) (tbv 710)) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
      have hbC_nf : ∀ u, (u = hv0 ∨ u = 622) → u ∉ bC.freeVars := fun u hu =>
        not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
          (nz7_not_free (by simp [Term.vars]; omega))
      refine exE hv0 (freshInCtx_cons (hbC_nf hv0 (Or.inl rfl)) (hFr0 hv0 (Or.inl rfl))) (not_mem_freeVars_ex_self hv0 _) hIH ?_
      refine exE 622 (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
        (freshInCtx_cons (hbC_nf 622 (Or.inr rfl)) (hFr0 622 (Or.inr ⟨by omega, by omega⟩))))
        (hGNF 622 (by omega) (by omega)) (ex_eq_var 622 (.var hv0) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 622) (.var hv0) :: Rev7Acc (.var 621) (push7T (.var 620) (.var 710)) (.var hv0) :: bC :: Δ0
      have hR622 : Prov Δ2 _ := rev7Acc_congr (to900v 621) (to900 (termBelow_push7T (tbv 620) (tbv 710))) (to900v hv0)
        (to900v 621) (to900 (termBelow_push7T (tbv 620) (tbv 710))) (to900v 622) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      refine exI_below hv0 (.var 622) _ (rev7Acc_boundIn _ _ _) (tbv 622) ?_
      simp only [rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide]
      exact rev7Acc_congr (to900 (termBelow_push7T (tbv 620) (tbv 621))) (to900v 710) (to900v 622)
        (to900v 700) (to900v 710) (to900v 622) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) (eqRefl _) (eqRefl _)
        (rev7Acc_cons (tbv 620) (tbv 621) (tbv 710) (tbv 622)
          (andEL (andER (andEL (weakHead (weakHead assumeHead))))) (andER (andER (andEL (weakHead (weakHead assumeHead))))) hR622)) hxs ha) hNz
  have hRen : Prov [] (.imp (.ex hv0 (Rev7Acc xs acc (.var hv0))) (.ex outV (Rev7Acc xs acc (.var outV)))) := by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (rev7Acc_not_free (termBelow_not_mem hxs (by omega)) (termBelow_not_mem ha (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_)
    have hb0 : outV ∉ (Rev7Acc xs acc (.var hv0)).freeVars := rev7Acc_not_free ho_nf.1 ho_nf.2 (by simp [Term.vars]; omega)
    refine exE outV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb0)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self outV _) (ex_eq_var outV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self outV _ (rev7Acc_congr (to900 hxs) (to900 ha) (to900v hv0) (to900 hxs) (to900 ha) (to900 (termBelow_var ho))
      (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRen) hEx

theorem rev7_total {Γ : List Form} (outV : Nat) {xs : Term}
    (ho : outV < 800) (hxs : TermBelow 800 xs) (ho_nf : outV ∉ xs.vars)
    (hNz : Prov Γ (Nz7 xs)) : Prov Γ (.ex outV (Rev7 xs (.var outV))) :=
  rev7Acc_total outV ho hxs tb0 ⟨ho_nf, by simp [Term.vars]⟩ hNz

theorem rev7Acc_unique {Γ : List Form} {xs acc o1 o2 : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hNz : Prov Γ (Nz7 xs)) (h1 : Prov Γ (Rev7Acc xs acc o1)) (h2 : Prov Γ (Rev7Acc xs acc o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (x' a' o' : Term) : Form :=
    .imp (Nz7 x') (.imp (Rev7Acc x' a' o') (.all hv0 (.imp (Rev7Acc x' a' (.var hv0)) (.eq o' (.var hv0)))))
  have hFB : ∀ x' a' o', AllBoundIn 800 906 (F x' a' o') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (rev7Acc_boundIn _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_eq _ _ _ _))))
  have hFFV : ∀ x' a' o' z, z ∈ (F x' a' o').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars ∨ z ∈ o'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · exact rev7Acc_freeVars _ _ _ z h
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases h with h | h
      · exact Or.inr (Or.inr h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' a' o' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' a' o').subst v s = F (x'.subst v s) (a'.subst v s) (o'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      nz7_subst _ v (by omega), rev7Acc_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 622)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Rev7Acc (.var 700) (.var 710) (.var hv0), Rev7Acc (.var 700) (.var 710) (.var 711), Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 622 → u ∉ (Form.eq (.var 711) (.var hv0)).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 622 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hR2 : Prov Δ1 (Rev7Acc (.var 700) (.var 710) (.var 620)) :=
      rev7Acc_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    refine nz7_cases 621 622 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega))
      (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · have hE1 : Prov (.eq (.var 700) .zero :: Δ1) _ := rev7Acc_elim_nil (tbv 710) (tbv 711)
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 711) (to900 tb0) (to900v 710) (to900v 711) assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hE2 : Prov (.eq (.var 700) .zero :: Δ1) _ := rev7Acc_elim_nil (tbv 710) (tbv 620)
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hR2))
      exact eqTrans hE1 (eqTrans (eqSymm hE2) (weakHead assumeHead))
    · let Δ2 := Form.and (.and (.eq (.var 700) (push7T (.var 621) (.var 622))) (.and (.lt .zero (.var 621)) (.lt (.var 621) radix))) (Nz7 (.var 622)) :: Δ1
      have h1' : Prov Δ2 _ := rev7Acc_elim_cons (tbv 621) (tbv 622) (tbv 710) (tbv 711) (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 711) (to900 (termBelow_push7T (tbv 621) (tbv 622))) (to900v 710) (to900v 711)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have h2' : Prov Δ2 _ := rev7Acc_elim_cons (tbv 621) (tbv 622) (tbv 710) (tbv 620) (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7T (tbv 621) (tbv 622))) (to900v 710) (to900v 620)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead hR2))
      have hlt : Prov Δ2 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (andEL assumeHead))) (tail_lt_push7T (andEL (andER (andEL assumeHead))))
      have hIH := impE (impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 622) (termBelow_push7T (tbv 621) (tbv 710)) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt) (andER assumeHead)) h1'
      have hE := allE_below hv0 (.var 620) _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) (tbv 620) hIH
      simp only [Form.subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), push7T_subst, Term.subst, ↓reduceIte,
        show (621 : Nat) ≠ hv0 by decide, show (622 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE
      exact eqTrans (impE hE h2') (weakHead assumeHead)) hxs ha ho1
  have hE := allE_below hv0 o2 _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_eq _ _ _ _)) ho2 (impE (impE hAll hNz) h1)
  simp only [Form.subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 o2 (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free acc hv0 o2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free o1 hv0 o2 (termBelow_not_mem ho1 (by omega))] at hE
  exact impE hE h2

theorem rev7_unique {Γ : List Form} {xs o1 o2 : Term}
    (hxs : TermBelow 800 xs) (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hNz : Prov Γ (Nz7 xs)) (h1 : Prov Γ (Rev7 xs o1)) (h2 : Prov Γ (Rev7 xs o2)) :
    Prov Γ (.eq o1 o2) :=
  rev7Acc_unique hxs tb0 ho1 ho2 hNz h1 h2

theorem rev7Acc_nz7 {Γ : List Form} {xs acc out : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (hNx : Prov Γ (Nz7 xs)) (hNa : Prov Γ (Nz7 acc)) (hR : Prov Γ (Rev7Acc xs acc out)) :
    Prov Γ (Nz7 out) := by
  let F (x' a' : Term) : Form := .imp (Nz7 x') (.imp (Nz7 a') (.all hv0 (.imp (Rev7Acc x' a' (.var hv0)) (Nz7 (.var hv0)))))
  have hFB : ∀ x' a', AllBoundIn 800 906 (F x' a') := fun _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (nz7_boundIn _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (nz7_boundIn _))))
  have hFFV : ∀ x' a' z, z ∈ (F x' a').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · exact Or.inr (nz7_freeVars _ z h)
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · exfalso; exact h0 (by simpa [Term.vars] using nz7_freeVars _ z h)
  have hFSub : ∀ x' a' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' a').subst v s = F (x'.subst v s) (a'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, nz7_subst _ v (by omega), rev7Acc_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 622)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
      (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Rev7Acc (.var 700) (.var 710) (.var hv0), Nz7 (.var 710), Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    refine exE 620 (hFr0 620 (by omega) (by omega)) (nz7_not_free (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 622 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hR620 : Prov Δ1 (Rev7Acc (.var 700) (.var 710) (.var 620)) :=
      rev7Acc_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    refine nz7_cases 621 622 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega))
      (nz7_not_free (by simp [Term.vars])) (nz7_not_free (by simp [Term.vars])) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_
    · have hE : Prov (.eq (.var 700) .zero :: Δ1) _ := rev7Acc_elim_nil (tbv 710) (tbv 620)
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hR620))
      exact nz7_congr (to900v 710) (to900v hv0) (eqTrans (eqSymm hE) (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))
    · let Δ2 := Form.and (.and (.eq (.var 700) (push7T (.var 621) (.var 622))) (.and (.lt .zero (.var 621)) (.lt (.var 621) radix))) (Nz7 (.var 622)) :: Δ1
      have hR' : Prov Δ2 _ := rev7Acc_elim_cons (tbv 621) (tbv 622) (tbv 710) (tbv 620) (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7T (tbv 621) (tbv 622))) (to900v 710) (to900v 620)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead hR620))
      have hlt : Prov Δ2 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (andEL assumeHead))) (tail_lt_push7T (andEL (andER (andEL assumeHead))))
      have hIH := impE (impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 622) (termBelow_push7T (tbv 621) (tbv 710)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt)
        (andER assumeHead))
        (nz7_cons (tbv 621) (tbv 710) (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) (weakHead (weakHead (weakHead assumeHead))))
      have hE := allE_below hv0 (.var 620) _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (nz7_boundIn _)) (tbv 620) hIH
      simp only [Form.subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), nz7_subst _ hv0 (Or.inl (by decide)),
        push7T_subst, Term.subst, ↓reduceIte, show (621 : Nat) ≠ hv0 by decide, show (622 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide] at hE
      exact nz7_congr (to900v 620) (to900v hv0) (weakHead assumeHead) (impE hE hR')) hxs ha
  have hE := allE_below hv0 out _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (nz7_boundIn _)) ho (impE (impE hAll hNx) hNa)
  simp only [Form.subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), nz7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free acc hv0 out (termBelow_not_mem ha (by omega))] at hE
  exact impE hE hR

theorem rev7_nz7 {Γ : List Form} {xs out : Term} (hxs : TermBelow 800 xs) (ho : TermBelow 800 out)
    (hNx : Prov Γ (Nz7 xs)) (hR : Prov Γ (Rev7 xs out)) : Prov Γ (Nz7 out) :=
  rev7Acc_nz7 hxs tb0 ho hNx nz7_nil hR

theorem rev7Acc_data7 {Γ : List Form} {xs acc out : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (ho : TermBelow 800 out)
    (hDx : Prov Γ (Data7 xs)) (hDa : Prov Γ (Data7 acc)) (hR : Prov Γ (Rev7Acc xs acc out)) :
    Prov Γ (Data7 out) := by
  let F (x' a' : Term) : Form := .imp (Data7 x') (.imp (Data7 a') (.all hv0 (.imp (Rev7Acc x' a' (.var hv0)) (Data7 (.var hv0)))))
  have hFB : ∀ x' a', AllBoundIn 800 906 (F x' a') := fun _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (data7_boundIn _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (data7_boundIn _))))
  have hFFV : ∀ x' a' z, z ∈ (F x' a').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (data7_freeVars _ z h)
    · exact Or.inr (data7_freeVars _ z h)
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · exfalso; exact h0 (by simpa [Term.vars] using data7_freeVars _ z h)
  have hFSub : ∀ x' a' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' a').subst v s = F (x'.subst v s) (a'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, data7_subst _ v (by omega), rev7Acc_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (data7_not_free (by simp [Term.vars]))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [Rev7Acc (.var 700) (.var 710) (.var hv0), Data7 (.var 710), Data7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    refine exE 620 (hFr0 620 (by omega) (by omega)) (data7_not_free (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hR620 : Prov Δ1 (Rev7Acc (.var 700) (.var 710) (.var 620)) :=
      rev7Acc_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    let stepD (d : Nat) (h1 : 0 < d) (h2 : d < 7)
        (hC : ∀ {Δ : List Form} {t : Term}, TermBelow 800 t → Prov Δ (Data7 t) → Prov Δ (Data7 (push7 d t))) :
        Prov (.and (.eq (.var 700) (push7 d (.var 621))) (Data7 (.var 621)) :: Δ1) (Data7 (.var hv0)) := by
      let Δ2 := Form.and (.eq (.var 700) (push7 d (.var 621))) (Data7 (.var 621)) :: Δ1
      have hR' : Prov Δ2 _ := rev7Acc_elim_cons (termBelow_num 800 d) (tbv 621) (tbv 710) (tbv 620) (zero_lt_num h1) (num_lt_radix h2)
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7 d (tbv 621))) (to900v 710) (to900v 620)
          (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead hR620))
      have hlt : Prov Δ2 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL assumeHead)) (tail_lt_push7 h1 (.var 621))
      have hIH := impE (impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 621) (termBelow_push7 d (tbv 710)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt)
        (andER assumeHead)) (hC (tbv 710) (weakHead (weakHead (weakHead assumeHead))))
      have hE := allE_below hv0 (.var 620) _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (data7_boundIn _)) (tbv 620) hIH
      simp only [Form.subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), data7_subst _ hv0 (Or.inl (by decide)),
        push7_subst, Term.subst, ↓reduceIte, show (621 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide] at hE
      exact data7_congr (to900v 620) (to900v hv0) (weakHead assumeHead) (impE hE hR')
    refine data7_cases 621 (by decide) (tbv 700) (by simp [Term.vars])
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
      (data7_not_free (by simp [Term.vars])) (weakHead (weakHead (weakHead assumeHead))) ?_
      (stepD dX (by decide) (by decide) data7_cons_X) (stepD dP (by decide) (by decide) data7_cons_P)
    have hE : Prov (.eq (.var 700) .zero :: Δ1) _ := rev7Acc_elim_nil (tbv 710) (tbv 620)
      (rev7Acc_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hR620))
    exact data7_congr (to900v 710) (to900v hv0) (eqTrans (eqSymm hE) (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))) hxs ha
  have hE := allE_below hv0 out _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (data7_boundIn _)) ho (impE (impE hAll hDx) hDa)
  simp only [Form.subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), data7_subst _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free acc hv0 out (termBelow_not_mem ha (by omega))] at hE
  exact impE hE hR

theorem rev7_data7 {Γ : List Form} {xs out : Term} (hxs : TermBelow 800 xs) (ho : TermBelow 800 out)
    (hDx : Prov Γ (Data7 xs)) (hR : Prov Γ (Rev7 xs out)) : Prov Γ (Data7 out) :=
  rev7Acc_data7 hxs tb0 ho hDx data7_nil hR

/-- `Rev7Acc xs (Push7 a b) out ↔ ∃ m, Rev7Acc xs a m ∧ Push7 m b out` (specialized to `a = 0`: `Rev7Acc xs acc = Push7 (Rev7 xs) acc`). -/
theorem rev7Acc_push7_acc {Γ : List Form} {xs a b ab ma out : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hab : TermBelow 800 ab) (hma : TermBelow 800 ma) (ho : TermBelow 800 out)
    (hNx : Prov Γ (Nz7 xs)) (hNa : Prov Γ (Nz7 a))
    (hPab : Prov Γ (Push7 a b ab)) (hRa : Prov Γ (Rev7Acc xs a ma)) (hPmo : Prov Γ (Push7 ma b out)) :
    Prov Γ (Rev7Acc xs ab out) := by
  let F (x' a' b' : Term) : Form :=
    .imp (Nz7 x') (.imp (Nz7 a') (.all hv0 (.all hv1 (.all hv2
      (.imp (Push7 a' b' (.var hv0)) (.imp (Rev7Acc x' a' (.var hv1)) (.imp (Push7 (.var hv1) b' (.var hv2)) (Rev7Acc x' (.var hv0) (.var hv2)))))))))
  have hFB : ∀ x' a' b', AllBoundIn 800 906 (F x' a' b') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (nz7_boundIn _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _))))))))
  have hFFV : ∀ x' a' b' z, z ∈ (F x' a' b').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars ∨ z ∈ b'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨⟨⟨h | h | h | h, h2⟩, h1⟩, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · exact Or.inr (Or.inl (nz7_freeVars _ z h))
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; exact h1 (by simpa [Term.vars] using h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exfalso; exact h1 (by simpa [Term.vars] using h)
      · exact Or.inr (Or.inr h)
      · exfalso; exact h2 (by simpa [Term.vars] using h)
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
      · exfalso; exact h2 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' a' b' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' a' b').subst v s = F (x'.subst v s) (a'.subst v s) (b'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
      nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), rev7Acc_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u ≥ 800 ∨ (620 ≤ u ∧ u ≤ 624)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
      (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl (by omega))) (freshInCtx_nil _))))
      (allI hv1 (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv1 (Or.inl (by omega))) (freshInCtx_nil _))))
        (allI hv2 (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv2 (Or.inl (by omega))) (freshInCtx_nil _))))
          (impI (impI (impI ?_)))))))
    let Δ0 := [Push7 (.var hv1) (.var 711) (.var hv2), Rev7Acc (.var 700) (.var 710) (.var hv1),
               Push7 (.var 710) (.var 711) (.var hv0), Nz7 (.var 710), Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 624 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 624 → u ∉ (Rev7Acc (.var 700) (.var hv0) (.var hv2)).freeVars := fun u _ _ =>
      rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
      (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 622 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 622 (by omega) (by omega))))
      (hGNF 622 (by omega) (by omega)) (ex_eq_var 622 (.var hv2) (by simp [Term.vars])) ?_
    let Δ3 := Form.eq (.var 622) (.var hv2) :: Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr3 : ∀ u, 623 ≤ u → u ≤ 624 → FreshInCtx u Δ3 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))))
    have hPab3 : Prov Δ3 (Push7 (.var 710) (.var 711) (.var 620)) :=
      push7_form_congr (to900v 710) (to900v 711) (to900v hv0) (to900v 710) (to900v 711) (to900v 620)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hRa3 : Prov Δ3 (Rev7Acc (.var 700) (.var 710) (.var 621)) :=
      rev7Acc_congr (to900v 700) (to900v 710) (to900v hv1) (to900v 700) (to900v 710) (to900v 621)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hPmo3 : Prov Δ3 (Push7 (.var 621) (.var 711) (.var 622)) :=
      push7_form_congr (to900v hv1) (to900v 711) (to900v hv2) (to900v 621) (to900v 711) (to900v 622)
        (eqSymm (weakHead assumeHead)) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead (weakHead assumeHead)))
    refine nz7_cases 623 624 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr3 623 (by omega) (by omega)) (hFr3 624 (by omega) (by omega))
      (hGNF 623 (by omega) (by omega)) (hGNF 624 (by omega) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) ?_ ?_
    · have hE : Prov (.eq (.var 700) .zero :: Δ3) _ := rev7Acc_elim_nil (tbv 710) (tbv 621)
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 621) (to900 tb0) (to900v 710) (to900v 621) assumeHead (eqRefl _) (eqRefl _) (weakHead hRa3))
      have hEq620 : Prov (.eq (.var 700) .zero :: Δ3) (.eq (.var 620) (.var 622)) :=
        push7_unique (tbv 710) (tbv 711) (tbv 620) (tbv 622)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (weakHead hPab3)
          (push7_form_congr (to900v 621) (to900v 711) (to900v 622) (to900v 710) (to900v 711) (to900v 622) hE (eqRefl _) (eqRefl _) (weakHead hPmo3))
      exact rev7Acc_congr (to900 tb0) (to900v 620) (to900v 620) (to900v 700) (to900v hv0) (to900v hv2)
        (eqSymm assumeHead) (weakHead (weakHead (weakHead assumeHead))) (eqTrans hEq620 (weakHead assumeHead)) (rev7Acc_nil (tbv 620))
    · let Δ4 := Form.and (.and (.eq (.var 700) (push7T (.var 623) (.var 624))) (.and (.lt .zero (.var 623)) (.lt (.var 623) radix))) (Nz7 (.var 624)) :: Δ3
      have hRa' : Prov Δ4 _ := rev7Acc_elim_cons (tbv 623) (tbv 624) (tbv 710) (tbv 621)
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
        (rev7Acc_congr (to900v 700) (to900v 710) (to900v 621) (to900 (termBelow_push7T (tbv 623) (tbv 624))) (to900v 710) (to900v 621)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead hRa3))
      have hPab' : Prov Δ4 _ := push7_cons (tbv 623) (tbv 710) (tbv 711) (tbv 620)
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) (weakHead hPab3)
      have hlt : Prov Δ4 (.lt (.var 624) (.var 700)) := ltRwR (.var 624) (eqSymm (andEL (andEL assumeHead))) (tail_lt_push7T (andEL (andER (andEL assumeHead))))
      have hIH := impE (impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 624) (termBelow_push7T (tbv 623) (tbv 710)) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) hlt)
        (andER assumeHead))
        (nz7_cons (tbv 623) (tbv 710) (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
      have hE0 := allE_below hv0 (push7T (.var 623) (.var 620)) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _))))))
        (termBelow_push7T (tbv 623) (tbv 620)) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        push7_subst_form _ _ _ hv0 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), push7T_subst, Term.subst,
        show (623 : Nat) ≠ hv0 by decide, show (624 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 621) _
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _)))))
        (tbv 621) hE0
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
        push7_subst_form _ _ _ hv1 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv1 (Or.inl (by decide)), push7T_subst, Term.subst,
        show (623 : Nat) ≠ hv1 by decide, show (624 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide,
        show (711 : Nat) ≠ hv1 by decide, show (620 : Nat) ≠ hv1 by decide] at hE1
      have hE2 := allE_below hv2 (.var 622) _
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _)))) (tbv 622) hE1
      simp only [Form.subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv2 (Or.inl (by decide)), push7T_subst, Term.subst, ↓reduceIte,
        show (623 : Nat) ≠ hv2 by decide, show (624 : Nat) ≠ hv2 by decide, show (710 : Nat) ≠ hv2 by decide,
        show (711 : Nat) ≠ hv2 by decide, show (620 : Nat) ≠ hv2 by decide, show (621 : Nat) ≠ hv2 by decide] at hE2
      have hRec := impE (impE (impE hE2 hPab') hRa') (weakHead hPmo3)
      exact rev7Acc_congr (to900 (termBelow_push7T (tbv 623) (tbv 624))) (to900v 620) (to900v 622)
        (to900v 700) (to900v hv0) (to900v hv2)
        (eqSymm (andEL (andEL assumeHead))) (weakHead (weakHead (weakHead assumeHead))) (weakHead assumeHead)
        (rev7Acc_cons (tbv 623) (tbv 624) (tbv 620) (tbv 622) (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead))) hRec)) hxs ha hb
  have hE0 := allE_below hv0 ab _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _))))))
    hab (impE (impE hAll hNx) hNa)
  simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    push7_subst_form _ _ _ hv0 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv0 ab (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free a hv0 ab (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv0 ab (termBelow_not_mem hb (by omega))] at hE0
  have hE1 := allE_below hv1 ma _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _))))) hma hE0
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    push7_subst_form _ _ _ hv1 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv1 ma (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free a hv1 ma (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv1 ma (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free ab hv1 ma (termBelow_not_mem hab (by omega))] at hE1
  have hE2 := allE_below hv2 out _
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _)))) ho hE1
  simp only [Form.subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv2 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free a hv2 out (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free b hv2 out (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free ab hv2 out (termBelow_not_mem hab (by omega)),
    term_subst_of_not_free ma hv2 out (termBelow_not_mem hma (by omega))] at hE2
  exact impE (impE (impE hE2 hPab) hRa) hPmo

/-- Corollary: `Rev7Acc xs acc out` when `Rev7 xs r` and `Push7 r acc out`. -/
theorem rev7Acc_eq_push7 {Γ : List Form} {xs acc r out : Term}
    (hxs : TermBelow 800 xs) (ha : TermBelow 800 acc) (hr : TermBelow 800 r) (ho : TermBelow 800 out)
    (hNx : Prov Γ (Nz7 xs)) (hR : Prov Γ (Rev7 xs r)) (hP : Prov Γ (Push7 r acc out)) :
    Prov Γ (Rev7Acc xs acc out) :=
  rev7Acc_push7_acc hxs tb0 ha ha hr ho hNx nz7_nil (push7_nil ha) hR hP

/-- Corollary: `Rev7 (push7T d t)` = `Push7 (Rev7 t) (push7T d 0)`. -/
theorem rev7_cons_push7 {Γ : List Form} {d t rt out : Term}
    (hd : TermBelow 800 d) (ht : TermBelow 800 t) (hrt : TermBelow 800 rt) (ho : TermBelow 800 out)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hNt : Prov Γ (Nz7 t)) (hRt : Prov Γ (Rev7 t rt)) (hP : Prov Γ (Push7 rt (push7T d .zero) out)) :
    Prov Γ (Rev7 (push7T d t) out) :=
  rev7Acc_cons hd ht tb0 ho hpos hlt (rev7Acc_eq_push7 ht (termBelow_push7T hd tb0) hrt ho hNt hRt hP)

/-- `Rev7 (Push7 xs ys) = Push7 (Rev7 ys) (Rev7 xs)`. -/
theorem rev7_push7 {Γ : List Form} {xs ys xy rx ry out : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hxy : TermBelow 800 xy)
    (hrx : TermBelow 800 rx) (hry : TermBelow 800 ry) (ho : TermBelow 800 out)
    (hNx : Prov Γ (Nz7 xs)) (hNy : Prov Γ (Nz7 ys))
    (hPxy : Prov Γ (Push7 xs ys xy)) (hRx : Prov Γ (Rev7 xs rx)) (hRy : Prov Γ (Rev7 ys ry))
    (hPout : Prov Γ (Push7 ry rx out)) : Prov Γ (Rev7 xy out) := by
  let F (x' y' ry' : Term) : Form :=
    .imp (Nz7 x') (.imp (Nz7 y') (.imp (Rev7 y' ry') (.all hv0 (.all hv1 (.all hv2
      (.imp (Push7 x' y' (.var hv0)) (.imp (Rev7 x' (.var hv1)) (.imp (Push7 ry' (.var hv1) (.var hv2)) (Rev7 (.var hv0) (.var hv2))))))))))
  have hFB : ∀ x' y' ry', AllBoundIn 800 906 (F x' y' ry') := fun _ _ _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (nz7_boundIn _) (allBoundIn_imp (rev7Acc_boundIn _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _)))))))))
  have hFFV : ∀ x' y' ry' z, z ∈ (F x' y' ry').freeVars → z ∈ x'.vars ∨ z ∈ y'.vars ∨ z ∈ ry'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | h | ⟨⟨⟨h | h | h | h, h2⟩, h1⟩, h0⟩
    · exact Or.inl (nz7_freeVars _ z h)
    · exact Or.inr (Or.inl (nz7_freeVars _ z h))
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exact Or.inr (Or.inl h)
      · simp [Term.vars] at h
      · exact Or.inr (Or.inr h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · simp [Term.vars] at h
      · exfalso; exact h1 (by simpa [Term.vars] using h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inr (Or.inr h)
      · exfalso; exact h1 (by simpa [Term.vars] using h)
      · exfalso; exact h2 (by simpa [Term.vars] using h)
    · rcases rev7Acc_freeVars _ _ _ z h with h | h | h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
      · simp [Term.vars] at h
      · exfalso; exact h2 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' y' ry' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' y' ry').subst v s = F (x'.subst v s) (y'.subst v s) (ry'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, show hv2 ≠ v by omega, ↓reduceIte,
      nz7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), rev7Acc_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u ≥ 800 ∨ (620 ≤ u ∧ u ≤ 627)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    have hFrCtx : ∀ u, u ≥ 800 → FreshInCtx u [Rev7 (.var 710) (.var 711), Nz7 (.var 710), Nz7 (.var 700), IH] := fun u hu =>
      freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inl hu)) (freshInCtx_nil _))))
    refine impI (impI (impI (allI hv0 (hFrCtx hv0 (by omega)) (allI hv1 (hFrCtx hv1 (by omega)) (allI hv2 (hFrCtx hv2 (by omega)) (impI (impI (impI ?_))))))))
    let Δ0 := [Push7 (.var 711) (.var hv1) (.var hv2), Rev7 (.var 700) (.var hv1), Push7 (.var 700) (.var 710) (.var hv0),
               Rev7 (.var 710) (.var 711), Nz7 (.var 710), Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 627 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega))
                (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 627 → u ∉ (Rev7 (.var hv0) (.var hv2)).freeVars := fun u _ _ =>
      rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
      (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
    refine exE 622 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 622 (by omega) (by omega))))
      (hGNF 622 (by omega) (by omega)) (ex_eq_var 622 (.var hv2) (by simp [Term.vars])) ?_
    let Δ3 := Form.eq (.var 622) (.var hv2) :: Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr3 : ∀ u, 623 ≤ u → u ≤ 627 → FreshInCtx u Δ3 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))))
    have hPxy3 : Prov Δ3 (Push7 (.var 700) (.var 710) (.var 620)) :=
      push7_form_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    have hRx3 : Prov Δ3 (Rev7 (.var 700) (.var 621)) :=
      rev7_congr (to900v 700) (to900v hv1) (to900v 700) (to900v 621)
        (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hPout3 : Prov Δ3 (Push7 (.var 711) (.var 621) (.var 622)) :=
      push7_form_congr (to900v 711) (to900v hv1) (to900v hv2) (to900v 711) (to900v 621) (to900v 622)
        (eqRefl _) (eqSymm (weakHead assumeHead)) (eqSymm assumeHead) (weakHead (weakHead (weakHead assumeHead)))
    refine nz7_cases 623 624 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr3 623 (by omega) (by omega)) (hFr3 624 (by omega) (by omega))
      (hGNF 623 (by omega) (by omega)) (hGNF 624 (by omega) (by omega))
      (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) ?_ ?_
    · have hE0 : Prov (.eq (.var 700) .zero :: Δ3) _ := push7_elim_nil (tbv 710) (tbv 620)
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hPxy3))
      have hE1 : Prov (.eq (.var 700) .zero :: Δ3) _ := rev7Acc_elim_nil tb0 (tbv 621)
        (rev7_congr (to900v 700) (to900v 621) (to900 tb0) (to900v 621) assumeHead (eqRefl _) (weakHead hRx3))
      have hNzRy : Prov (.eq (.var 700) .zero :: Δ3) (Nz7 (.var 711)) :=
        rev7_nz7 (tbv 710) (tbv 711) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hE2 : Prov (.eq (.var 700) .zero :: Δ3) (.eq (.var 622) (.var 711)) :=
        push7_unique (tbv 711) tb0 (tbv 622) (tbv 711) hNzRy
          (push7_form_congr (to900v 711) (to900v 621) (to900v 622) (to900v 711) (to900 tb0) (to900v 622) (eqRefl _) hE1 (eqRefl _) (weakHead hPout3))
          (push7_zero_right (tbv 711) hNzRy)
      exact rev7_congr (to900v 710) (to900v 711) (to900v hv0) (to900v hv2)
        (eqTrans (eqSymm hE0) (weakHead (weakHead (weakHead assumeHead))))
        (eqTrans (eqSymm hE2) (weakHead assumeHead))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    · let Δ4 := Form.and (.and (.eq (.var 700) (push7T (.var 623) (.var 624))) (.and (.lt .zero (.var 623)) (.lt (.var 623) radix))) (Nz7 (.var 624)) :: Δ3
      have hFr4 : ∀ u, 625 ≤ u → u ≤ 627 → FreshInCtx u Δ4 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
          (nz7_not_free (by simp [Term.vars]; omega))) (hFr3 u (by omega) (by omega))
      -- `Push7 (push7T 623 624) 710 620` -> `∃ 625, 620 = push7T 623 625 ∧ Push7 624 710 625`
      have hExXy : Prov Δ4 _ := push7_elim_cons 625 (by decide) (tbv 623) (tbv 624) (tbv 710) (tbv 620)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (andEL (andER (andEL assumeHead))) (andER (andER (andEL assumeHead)))
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7T (tbv 623) (tbv 624))) (to900v 710) (to900v 620)
          (andEL (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead hPxy3))
      refine exE 625 (hFr4 625 (by omega) (by omega)) (hGNF 625 (by omega) (by omega)) hExXy ?_
      let Δ5 := Form.and (.eq (.var 620) (push7T (.var 623) (.var 625))) (Push7 (.var 624) (.var 710) (.var 625)) :: Δ4
      have hFr5 : ∀ u, 626 ≤ u → u ≤ 627 → FreshInCtx u Δ5 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (hFr4 u (by omega) (by omega))
      -- Let `626 = Rev7 624` and `627 = Push7 711 626`
      have hExRt : Prov Δ5 _ := rev7_total 626 (by decide) (tbv 624) (by simp [Term.vars]) (andER (weakHead assumeHead))
      refine exE 626 (hFr5 626 (by omega) (by omega)) (hGNF 626 (by omega) (by omega)) hExRt ?_
      let Δ6 := Rev7 (.var 624) (.var 626) :: Δ5
      have hNzRy : Prov Δ6 (Nz7 (.var 711)) :=
        rev7_nz7 (tbv 710) (tbv 711)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
      have hExMid : Prov Δ6 _ := push7_total 627 (by decide) (tbv 711) (tbv 626) ⟨by simp [Term.vars], by simp [Term.vars]⟩ hNzRy
      refine exE 627 (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr5 627 (by omega) (by omega)))
        (hGNF 627 (by omega) (by omega)) hExMid ?_
      let Δ7 := Push7 (.var 711) (.var 626) (.var 627) :: Δ6
      -- By IH on `624 < 700`: `Rev7 625 627`!
      have hlt : Prov Δ7 (.lt (.var 624) (.var 700)) := ltRwR (.var 624) (eqSymm (andEL (andEL (weakHead (weakHead (weakHead assumeHead))))))
        (tail_lt_push7T (andEL (andER (andEL (weakHead (weakHead (weakHead assumeHead)))))))
      have hIH := impE (impE (impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 624) (tbv 710) (tbv 711)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))) hlt)
        (andER (weakHead (weakHead (weakHead assumeHead)))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))
      have hE0 := allE_below hv0 (.var 625) _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _)))))) (tbv 625) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
        push7_subst_form _ _ _ hv0 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
        show (624 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 626) _ (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _))))) (tbv 626) hE0
      simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
        push7_subst_form _ _ _ hv1 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
        show (624 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (625 : Nat) ≠ hv1 by decide] at hE1
      have hE2 := allE_below hv2 (.var 627) _
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _)))) (tbv 627) hE1
      simp only [Form.subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (624 : Nat) ≠ hv2 by decide, show (710 : Nat) ≠ hv2 by decide, show (711 : Nat) ≠ hv2 by decide,
        show (625 : Nat) ≠ hv2 by decide, show (626 : Nat) ≠ hv2 by decide] at hE2
      have hRev625 : Prov Δ7 (Rev7 (.var 625) (.var 627)) :=
        impE (impE (impE hE2 (andER (weakHead (weakHead assumeHead)))) (weakHead assumeHead)) assumeHead
      -- Also `Push7 626 [623] 621`: from `Rev7 (push7T 623 624) 621`, `Rev7Acc 624 [623] 621`, and `Push7 626 [623] ?`
      have hNz626 : Prov Δ7 (Nz7 (.var 626)) := rev7_nz7 (tbv 624) (tbv 626) (andER (weakHead (weakHead (weakHead assumeHead)))) (weakHead assumeHead)
      have hExP : Prov Δ7 _ := push7_total 628 (by decide) (tbv 626) (termBelow_push7T (tbv 623) tb0)
        ⟨by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])⟩ hNz626
      have hFr628 : FreshInCtx 628 Δ7 :=
        freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
              (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
              (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
                (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
                (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                  (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)))
                (nz7_not_free (by simp [Term.vars])))
                (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
                  (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
                    (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
                      (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                        (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                          (freshInCtx_cons (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                            (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                              (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
                                (freshInCtx_cons (nz7_not_free (by simp [Term.vars]))
                                  (freshInCtx_cons (not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars], not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
                                    intro hm; rcases hFFV _ _ _ 628 hm with h | h | h <;> simp [Term.vars] at h))))⟩)) (freshInCtx_nil _))))))))))))))
      refine exE 628 hFr628 (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hExP ?_
      let Δ8 := Push7 (.var 626) (push7T (.var 623) .zero) (.var 628) :: Δ7
      have hRx628 : Prov Δ8 (Rev7 (push7T (.var 623) (.var 624)) (.var 628)) :=
        rev7_cons_push7 (tbv 623) (tbv 624) (tbv 626) (tbv 628)
          (andEL (andER (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (andER (andER (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (andER (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead assumeHead)) assumeHead
      have hEq628 : Prov Δ8 (.eq (.var 628) (.var 621)) :=
        rev7_unique (termBelow_push7T (tbv 623) (tbv 624)) (tbv 628) (tbv 621)
          (nz7_cons (tbv 623) (tbv 624) (andEL (andER (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
            (andER (andER (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))))) (andER (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          hRx628
          (rev7_congr (to900v 700) (to900v 621) (to900 (termBelow_push7T (tbv 623) (tbv 624))) (to900v 621)
            (andEL (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead (weakHead hRx3))))))
      have hP626 : Prov Δ8 (Push7 (.var 626) (push7T (.var 623) .zero) (.var 621)) :=
        push7_form_congr (to900v 626) (to900 (termBelow_push7T (tbv 623) tb0)) (to900v 628)
          (to900v 626) (to900 (termBelow_push7T (tbv 623) tb0)) (to900v 621) (eqRefl _) (eqRefl _) hEq628 assumeHead
      have hP627 : Prov Δ8 (Push7 (.var 627) (push7T (.var 623) .zero) (.var 622)) :=
        push7_assoc (tbv 711) (tbv 626) (termBelow_push7T (tbv 623) tb0) (tbv 627) (tbv 621) (tbv 622)
          (weakHead (weakHead hNzRy)) (weakHead assumeHead) hP626 (weakHead (weakHead (weakHead (weakHead (weakHead hPout3)))))
      have hNz625 : Prov Δ8 (Nz7 (.var 625)) :=
        push7_nz7 (tbv 624) (tbv 710) (tbv 625) (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))))
          (andER (weakHead (weakHead (weakHead assumeHead))))
      have hFin : Prov Δ8 (Rev7 (push7T (.var 623) (.var 625)) (.var 622)) :=
        rev7_cons_push7 (tbv 623) (tbv 625) (tbv 627) (tbv 622)
          (andEL (andER (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          (andER (andER (andEL (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
          hNz625 (weakHead hRev625) hP627
      exact rev7_congr (to900 (termBelow_push7T (tbv 623) (tbv 625))) (to900v 622) (to900v hv0) (to900v hv2)
        (eqTrans (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hFin) hxs hys hry
  have hE0 := allE_below hv0 xy _ (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _))))))
    hxy (impE (impE (impE hAll hNx) hNy) hRy)
  simp only [Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    push7_subst_form _ _ _ hv0 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv0 xy (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv0 xy (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ry hv0 xy (termBelow_not_mem hry (by omega))] at hE0
  have hE1 := allE_below hv1 rx _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _))))) hrx hE0
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
    push7_subst_form _ _ _ hv1 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv1 rx (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv1 rx (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ry hv1 rx (termBelow_not_mem hry (by omega)),
    term_subst_of_not_free xy hv1 rx (termBelow_not_mem hxy (by omega))] at hE1
  have hE2 := allE_below hv2 out _
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (push7_boundIn _ _ _) (rev7Acc_boundIn _ _ _)))) ho hE1
  simp only [Form.subst, push7_subst_form _ _ _ hv2 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv2 out (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv2 out (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ry hv2 out (termBelow_not_mem hry (by omega)),
    term_subst_of_not_free xy hv2 out (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free rx hv2 out (termBelow_not_mem hrx (by omega))] at hE2
  exact impE (impE (impE hE2 hPxy) hRx) hPout

/-- Involution: `Rev7 xs rx → Rev7 rx xs`. -/
theorem rev7_rev7 {Γ : List Form} {xs rx : Term} (hxs : TermBelow 800 xs) (hrx : TermBelow 800 rx)
    (hNx : Prov Γ (Nz7 xs)) (hR : Prov Γ (Rev7 xs rx)) : Prov Γ (Rev7 rx xs) := by
  let F (x' : Term) : Form := .imp (Nz7 x') (.all hv0 (.imp (Rev7 x' (.var hv0)) (Rev7 (.var hv0) x')))
  have hFB : ∀ x', AllBoundIn 800 906 (F x') := fun _ =>
    allBoundIn_imp (nz7_boundIn _) (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (rev7Acc_boundIn _ _ _) (rev7Acc_boundIn _ _ _)))
  have hFSub : ∀ x' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x').subst v s = F (x'.subst v s) := fun _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, nz7_subst _ v (by omega), rev7Acc_subst _ _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn0 (Γ := Γ) F hFB hFSub (by
    let IH := Form.bAll 709 (.var 700) (F (.var 709))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 624)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_imp (nz7_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_all (by by_cases h0 : u = hv0; exact Or.inl h0; exact Or.inr (not_mem_freeVars_imp
          (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)))))⟩)
    refine impI (allI hv0 (freshInCtx_cons (nz7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _))) (impI ?_))
    let Δ0 := [Rev7 (.var 700) (.var hv0), Nz7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 624 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (freshInCtx_cons (nz7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 624 → u ∉ (Rev7 (.var hv0) (.var 700)).freeVars := fun u _ _ =>
      rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 624 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hR620 : Prov Δ1 (Rev7 (.var 700) (.var 620)) :=
      rev7_congr (to900v 700) (to900v hv0) (to900v 700) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    refine nz7_cases 621 622 (by decide) (by decide) (by decide) (tbv 700) (by simp [Term.vars]) (by simp [Term.vars])
      (hFr1 621 (by omega) (by omega)) (hFr1 622 (by omega) (by omega))
      (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) (weakHead (weakHead assumeHead)) ?_ ?_
    · have hE : Prov (.eq (.var 700) .zero :: Δ1) _ := rev7Acc_elim_nil tb0 (tbv 620)
        (rev7_congr (to900v 700) (to900v 620) (to900 tb0) (to900v 620) assumeHead (eqRefl _) (weakHead hR620))
      exact rev7_congr (to900 tb0) (to900 tb0) (to900v hv0) (to900v 700)
        (eqTrans (eqSymm hE) (weakHead assumeHead)) (eqSymm assumeHead) (rev7Acc_nil tb0)
    · let Δ2 := Form.and (.and (.eq (.var 700) (push7T (.var 621) (.var 622))) (.and (.lt .zero (.var 621)) (.lt (.var 621) radix))) (Nz7 (.var 622)) :: Δ1
      have hFr2 : ∀ u, 623 ≤ u → u ≤ 624 → FreshInCtx u Δ2 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7T (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)))
          (nz7_not_free (by simp [Term.vars]; omega))) (hFr1 u (by omega) (by omega))
      have hExRt : Prov Δ2 _ := rev7_total 623 (by decide) (tbv 622) (by simp [Term.vars]) (andER assumeHead)
      refine exE 623 (hFr2 623 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) hExRt ?_
      let Δ3 := Rev7 (.var 622) (.var 623) :: Δ2
      have hNz623 : Prov Δ3 (Nz7 (.var 623)) := rev7_nz7 (tbv 622) (tbv 623) (andER (weakHead assumeHead)) assumeHead
      have hExP : Prov Δ3 _ := push7_total 624 (by decide) (tbv 623) (termBelow_push7T (tbv 621) tb0)
        ⟨by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])⟩ hNz623
      refine exE 624 (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr2 624 (by omega) (by omega)))
        (hGNF 624 (by omega) (by omega)) hExP ?_
      let Δ4 := Push7 (.var 623) (push7T (.var 621) .zero) (.var 624) :: Δ3
      have hEq624 : Prov Δ4 (.eq (.var 624) (.var 620)) :=
        rev7_unique (termBelow_push7T (tbv 621) (tbv 622)) (tbv 624) (tbv 620)
          (nz7_cons (tbv 621) (tbv 622) (andEL (andER (andEL (weakHead (weakHead assumeHead)))))
            (andER (andER (andEL (weakHead (weakHead assumeHead))))) (andER (weakHead (weakHead assumeHead))))
          (rev7_cons_push7 (tbv 621) (tbv 622) (tbv 623) (tbv 624)
            (andEL (andER (andEL (weakHead (weakHead assumeHead))))) (andER (andER (andEL (weakHead (weakHead assumeHead)))))
            (andER (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead)
          (rev7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7T (tbv 621) (tbv 622))) (to900v 620)
            (andEL (andEL (weakHead (weakHead assumeHead)))) (eqRefl _) (weakHead (weakHead (weakHead hR620))))
      have hlt : Prov Δ4 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead)))))
        (tail_lt_push7T (andEL (andER (andEL (weakHead (weakHead assumeHead))))))
      have hIH := impE (inst_ball_fn0 F hFB (fun a v hv s => hFSub a v (by omega) s)
        (tbv 622) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hlt) (andER (weakHead (weakHead assumeHead)))
      have hE := allE_below hv0 (.var 623) _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (rev7Acc_boundIn _ _ _)) (tbv 623) hIH
      simp only [Form.subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (622 : Nat) ≠ hv0 by decide] at hE
      have hRev623 : Prov Δ4 (Rev7 (.var 623) (.var 622)) := impE hE (weakHead assumeHead)
      have hRevSingle : Prov Δ4 (Rev7 (push7T (.var 621) .zero) (push7T (.var 621) .zero)) :=
        rev7Acc_cons (tbv 621) tb0 tb0 (termBelow_push7T (tbv 621) tb0)
          (andEL (andER (andEL (weakHead (weakHead assumeHead))))) (andER (andER (andEL (weakHead (weakHead assumeHead)))))
          (rev7Acc_nil (termBelow_push7T (tbv 621) tb0))
      have hPOut : Prov Δ4 (Push7 (push7T (.var 621) .zero) (.var 622) (push7T (.var 621) (.var 622))) :=
        push7_cons (tbv 621) tb0 (tbv 622) (tbv 622)
          (andEL (andER (andEL (weakHead (weakHead assumeHead))))) (andER (andER (andEL (weakHead (weakHead assumeHead))))) (push7_nil (tbv 622))
      have hFin := rev7_push7 (tbv 623) (termBelow_push7T (tbv 621) tb0) (tbv 624) (tbv 622) (termBelow_push7T (tbv 621) tb0) (termBelow_push7T (tbv 621) (tbv 622))
        (weakHead hNz623)
        (nz7_cons (tbv 621) tb0 (andEL (andER (andEL (weakHead (weakHead assumeHead))))) (andER (andER (andEL (weakHead (weakHead assumeHead))))) nz7_nil)
        assumeHead hRev623 hRevSingle hPOut
      exact rev7_congr (to900v 624) (to900 (termBelow_push7T (tbv 621) (tbv 622))) (to900v hv0) (to900v 700)
        (eqTrans hEq624 (weakHead (weakHead (weakHead assumeHead)))) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) hFin) hxs
  have hE := allE_below hv0 rx _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (rev7Acc_boundIn _ _ _)) hrx (impE hAll hNx)
  simp only [Form.subst, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 rx (termBelow_not_mem hxs (by omega))] at hE
  exact impE hE hR

theorem rev7_pushRun {Γ : List Form} {d n r : Term}
    (hd : TermBelow 800 d) (hn : TermBelow 800 n) (hr : TermBelow 800 r)
    (hpos : Prov Γ (.lt .zero d)) (hlt : Prov Γ (.lt d radix))
    (hPR : Prov Γ (PushRun d n .zero r)) : Prov Γ (Rev7 r r) := by
  let F (n' d' : Term) : Form :=
    .imp (.lt .zero d') (.imp (.lt d' radix) (.all hv0 (.imp (PushRun d' n' .zero (.var hv0)) (Rev7 (.var hv0) (.var hv0)))))
  have hFB : ∀ n' d', AllBoundIn 800 906 (F n' d') := fun _ _ =>
    allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (rev7Acc_boundIn _ _ _))))
  have hFSub : ∀ n' d' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' d').subst v s = F (n'.subst v s) (d'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      pushRun_subst _ _ _ _ v (by omega), rev7Acc_subst _ _ _ v (by omega), radix, term_subst_num, Term.subst]
  have hAll := nat_ind_fn1 (Γ := Γ) F hFB hFSub
    (by
      refine impI (impI (allI hv0 (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_nil _))) (impI ?_)))
      refine exE 620 (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_nil _))))
        (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := [Form.eq (.var 620) (.var hv0), PushRun (.var 710) .zero .zero (.var hv0), .lt (.var 710) radix, .lt .zero (.var 710)]
      have hE : Prov Δ1 _ := pushRun_elim_zero (tbv 710) tb0 (tbv 620)
        (pushRun_congr (to900v 710) (to900 tb0) (to900 tb0) (to900v hv0) (to900v 710) (to900 tb0) (to900 tb0) (to900v 620)
          (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
      exact rev7_congr (to900 tb0) (to900 tb0) (to900v hv0) (to900v hv0)
        (eqTrans (eqSymm hE) assumeHead) (eqTrans (eqSymm hE) assumeHead) (rev7Acc_nil tb0))
    (by
      let H := Form.all 710 (F (.var 700) (.var 710))
      have hFrH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ H.freeVars := fun u hu =>
        not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (not_mem_freeVars_imp (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)
            (not_mem_freeVars_all (by by_cases h0 : u = hv0; exact Or.inl h0; exact Or.inr (not_mem_freeVars_imp
              (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
              (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))))))))
      refine impI (impI (allI hv0 (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm) (freshInCtx_cons (hFrH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
      let Δ0 := [PushRun (.var 710) (.succ (.var 700)) .zero (.var hv0), .lt (.var 710) radix, .lt .zero (.var 710), H]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm; omega)
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega) (freshInCtx_cons (hFrH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
      refine exE 620 (hFr0 620 (by omega) (by omega)) (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
      have hPR1 : Prov Δ1 (PushRun (.var 710) (.succ (.var 700)) .zero (.var 620)) :=
        pushRun_congr (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v hv0)
          (to900v 710) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 620) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      have hExR : Prov Δ1 _ := pushRun_elim_succ 621 (by decide) (tbv 710) (tbv 700) tb0 (tbv 620)
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hPR1
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hExR ?_
      let Δ2 := Form.and (.eq (.var 620) (push7T (.var 710) (.var 621))) (PushRun (.var 710) (.var 700) .zero (.var 621)) :: Δ1
      have hPos : Prov Δ2 (.lt .zero (.var 710)) := weakHead (weakHead (weakHead (weakHead assumeHead)))
      have hLt : Prov Δ2 (.lt (.var 710) radix) := weakHead (weakHead (weakHead assumeHead))
      have hIH : Prov Δ2 _ := impE (impE (inst_all_fn1 (F (.var 700)) (fun _ => hFB _ _)
        (fun a v hv s => by rw [hFSub _ a v (by omega) s]; simp only [Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) hPos) hLt
      have hE := allE_below hv0 (.var 621) _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (rev7Acc_boundIn _ _ _)) (tbv 621) hIH
      simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)),
        Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide] at hE
      have hRev621 : Prov Δ2 (Rev7 (.var 621) (.var 621)) := impE hE (andER assumeHead)
      have hNz621 : Prov Δ2 (Nz7 (.var 621)) := pushRun_nz7 (tbv 710) (tbv 700) tb0 (tbv 621) hPos hLt nz7_nil (andER assumeHead)
      -- `PushRun 710 (succ 700) 0 620` and `PushRun 710 700 (push7T 710 0) ?` -> `Push7 621 (push7T 710 0) 620`!
      have hEx2 : Prov Δ2 _ := pushRun_total 622 (by decide) (tbv 710) (tbv 700) (termBelow_push7T (tbv 710) tb0)
        ⟨by simp [Term.vars], by simp [Term.vars], not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])⟩
      have hFr622 : FreshInCtx 622 Δ2 :=
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7T (by simp [Term.vars]) (by simp [Term.vars])))
          (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
                (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                  (freshInCtx_cons (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                    (not_mem_freeVars_imp (by intro hm; simp [Form.freeVars, radix, Term.vars, term_vars_num] at hm)
                      (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp
                        (pushRun_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
                        (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))) (freshInCtx_nil _))))))
      refine exE 622 hFr622 (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hEx2 ?_
      let Δ3 := PushRun (.var 710) (.var 700) (push7T (.var 710) .zero) (.var 622) :: Δ2
      have hEq622 : Prov Δ3 (.eq (.var 622) (.var 620)) :=
        pushRun_unique (tbv 710) (termBelow_succ (tbv 700)) tb0 (tbv 622) (tbv 620)
          (pushRun_snoc (tbv 710) (tbv 700) tb0 (tbv 622) assumeHead) (weakHead (weakHead hPR1))
      have hP : Prov Δ3 (Push7 (.var 621) (push7T (.var 710) .zero) (push7T (.var 710) (.var 621))) :=
        push7_form_congr (to900v 621) (to900 (termBelow_push7T (tbv 710) tb0)) (to900v 622)
          (to900v 621) (to900 (termBelow_push7T (tbv 710) tb0)) (to900 (termBelow_push7T (tbv 710) (tbv 621)))
          (eqRefl _) (eqRefl _) (eqTrans hEq622 (andEL (weakHead assumeHead)))
          (push7_pushRun (tbv 710) (tbv 700) (tbv 621) (termBelow_push7T (tbv 710) tb0) (tbv 622)
            (weakHead hPos) (weakHead hLt) (andER (weakHead assumeHead)) assumeHead)
      exact rev7_congr (to900 (termBelow_push7T (tbv 710) (tbv 621))) (to900 (termBelow_push7T (tbv 710) (tbv 621))) (to900v hv0) (to900v hv0)
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead assumeHead)))
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead assumeHead)))
        (rev7_cons_push7 (tbv 710) (tbv 621) (tbv 621) (termBelow_push7T (tbv 710) (tbv 621))
          (weakHead hPos) (weakHead hLt) (weakHead hNz621) (weakHead hRev621) hP)) hn hd
  have hE := allE_below hv0 r _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (rev7Acc_boundIn _ _ _)) hr (impE (impE hAll hpos) hlt)
  simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)),
    Term.subst, ↓reduceIte,
    term_subst_of_not_free d hv0 r (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free n hv0 r (termBelow_not_mem hn (by omega))] at hE
  exact impE hE hPR

theorem rev7_ne_zero {Γ : List Form} {xs rx : Term} (hxs : TermBelow 800 xs) (hrx : TermBelow 800 rx)
    (hNx : Prov Γ (Nz7 xs)) (hne : Prov Γ (.neg (.eq xs .zero))) (hR : Prov Γ (Rev7 xs rx)) :
    Prov Γ (.neg (.eq rx .zero)) := by
  refine negI ?_
  have hInv : Prov (.eq rx .zero :: Γ) (Rev7 .zero xs) :=
    rev7_congr (to900 hrx) (to900 hxs) (to900 tb0) (to900 hxs) assumeHead (eqRefl _) (rev7_rev7 hxs hrx (weakHead hNx) (weakHead hR))
  exact negE (weakHead hne) (rev7Acc_elim_nil tb0 hxs hInv)

/-! ## 4. `XCount7 (xs cnt)` (Number of `dX` Digits in `Data7 xs`) -/

def xCount7Body : HornBody :=
  .or (.pure (.eq (.var hornV) (tup2 .zero .zero)))
  (.or (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (tup2 (push7 dX (.var hv0)) (.succ (.var hv1)))))
                               (.req (tup2 (.var hv0) (.var hv1))))))
       (.ex hv0 (.ex hv1 (.and (.pure (.eq (.var hornV) (tup2 (push7 dP (.var hv0)) (.var hv1))))
                               (.req (tup2 (.var hv0) (.var hv1)))))))

theorem xCount7Body_valid : xCount7Body.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    valid_pure_qf rfl (by decide), valid_req (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def XCount7 (xs cnt : Term) : Form := hornDerivable xCount7Body (tup2 xs cnt)

theorem xCount7_boundIn (xs cnt : Term) : AllBoundIn 800 906 (XCount7 xs cnt) :=
  hornDerivable_boundIn xCount7Body_valid _
theorem xCount7_freeVars (xs cnt : Term) (u : Nat) (h : u ∈ (XCount7 xs cnt).freeVars) :
    u ∈ xs.vars ∨ u ∈ cnt.vars :=
  mem_tup2_vars (hornDerivable_freeVars xCount7Body_valid (tup2 xs cnt) u h)
theorem xCount7_not_free {xs cnt : Term} {u : Nat} (h1 : u ∉ xs.vars) (h2 : u ∉ cnt.vars) :
    u ∉ (XCount7 xs cnt).freeVars := fun hm =>
  (xCount7_freeVars xs cnt u hm).elim h1 h2
theorem xCount7_subst (xs cnt : Term) (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (XCount7 xs cnt).subst v s = XCount7 (xs.subst v s) (cnt.subst v s) := by
  unfold XCount7; rw [hornDerivable_subst xCount7Body_valid (tup2 xs cnt) hv s, tup2_subst]

private theorem xCount7_eval_subst (t : Term) :
    (xCount7Body.eval (hornDerivable xCount7Body)).subst hornV t =
    .or (.eq t (tup2 .zero .zero))
    (.or (.ex hv0 (.ex hv1 (.and (.eq t (tup2 (push7 dX (.var hv0)) (.succ (.var hv1)))) (XCount7 (.var hv0) (.var hv1)))))
         (.ex hv0 (.ex hv1 (.and (.eq t (tup2 (push7 dP (.var hv0)) (.var hv1))) (XCount7 (.var hv0) (.var hv1)))))) := by
  change (Form.or (.eq (.var hornV) (tup2 .zero .zero))
    (.or (.ex hv0 (.ex hv1 (.and (.eq (.var hornV) (tup2 (push7 dX (.var hv0)) (.succ (.var hv1)))) (hornDerivable xCount7Body (tup2 (.var hv0) (.var hv1))))))
         (.ex hv0 (.ex hv1 (.and (.eq (.var hornV) (tup2 (push7 dP (.var hv0)) (.var hv1))) (hornDerivable xCount7Body (tup2 (.var hv0) (.var hv1)))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst, tup2_subst, push7_subst, Term.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, ↓reduceIte,
    hornDerivable_subst xCount7Body_valid (tup2 (.var hv0) (.var hv1)) (x := hornV) (Or.inl (by decide))]
  rfl

theorem xCount7_congr {Γ : List Form} {x1 c1 x2 c2 : Term}
    (hx1 : TermOutside 900 906 x1) (hc1 : TermOutside 900 906 c1)
    (hx2 : TermOutside 900 906 x2) (hc2 : TermOutside 900 906 c2)
    (ex : Prov Γ (.eq x1 x2)) (ec : Prov Γ (.eq c1 c2))
    (h : Prov Γ (XCount7 x1 c1)) : Prov Γ (XCount7 x2 c2) :=
  hornDerivable_congr_any xCount7Body_valid (termOutside_tup2 hx1 hc1) (termOutside_tup2 hx2 hc2) (tup2_congr ex ec) h

theorem xCount7_nil {Γ : List Form} : Prov Γ (XCount7 .zero .zero) := by
  apply horn_intro xCount7Body_valid (termBelow_tup2 tb0 tb0)
  rw [xCount7_eval_subst]; exact orIL (eqRefl _)

theorem xCount7_cons_X {Γ : List Form} {t c : Term} (ht : TermBelow 800 t) (hc : TermBelow 800 c)
    (h : Prov Γ (XCount7 t c)) : Prov Γ (XCount7 (push7 dX t) (.succ c)) := by
  apply horn_intro xCount7Body_valid (termBelow_tup2 (termBelow_push7 dX ht) (termBelow_succ hc))
  rw [xCount7_eval_subst]
  refine orIR (orIL (exI_below hv0 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (xCount7_boundIn _ _))) ht ?_))
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, tup2_subst, push7_subst,
    xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free c hv0 t (termBelow_not_mem hc (by omega))]
  refine exI_below hv1 c _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (xCount7_boundIn _ _)) hc ?_
  simp only [Form.subst, tup2_subst, push7_subst, xCount7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv1 c (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free c hv1 c (termBelow_not_mem hc (by omega))]
  exact andI (eqRefl _) h

theorem xCount7_cons_P {Γ : List Form} {t c : Term} (ht : TermBelow 800 t) (hc : TermBelow 800 c)
    (h : Prov Γ (XCount7 t c)) : Prov Γ (XCount7 (push7 dP t) c) := by
  apply horn_intro xCount7Body_valid (termBelow_tup2 (termBelow_push7 dP ht) hc)
  rw [xCount7_eval_subst]
  refine orIR (orIR (exI_below hv0 t _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (xCount7_boundIn _ _))) ht ?_))
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, tup2_subst, push7_subst,
    xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free t hv0 t (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free c hv0 t (termBelow_not_mem hc (by omega))]
  refine exI_below hv1 c _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (xCount7_boundIn _ _)) hc ?_
  simp only [Form.subst, tup2_subst, push7_subst, xCount7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free t hv1 c (termBelow_not_mem ht (by omega)),
    term_subst_of_not_free c hv1 c (termBelow_not_mem hc (by omega))]
  exact andI (eqRefl _) h

theorem xCount7_elim_nil {Γ : List Form} {c : Term} (hc : TermBelow 800 c)
    (h : Prov Γ (XCount7 .zero c)) : Prov Γ (.eq c .zero) := by
  have hClosed : Prov [] (.imp (XCount7 .zero c) (.eq c .zero)) := by
    refine impI ?_
    have he : Prov [XCount7 .zero c] _ := horn_elim xCount7Body_valid (termBelow_tup2 tb0 hc) assumeHead
    rw [xCount7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 801 → FreshInCtx u [XCount7 .zero c] := fun u _ _ =>
      freshInCtx_cons (xCount7_not_free (by simp [Term.vars]) (termBelow_not_mem hc (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 801 → u ∉ (Form.eq c .zero).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (termBelow_not_mem hc (by omega)) (by simp [Term.vars])
    have hNFEx : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 801 → u ∉ (Form.ex hv0 (.ex hv1 p)).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · have h1 : u = hv1 := by omega
        subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
    refine orE he (andER (pair_inj assumeHead)) (orE assumeHead ?_ ?_)
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv0 (by omega) (by omega)) (hNFEx _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv1 (by omega) (by omega)) (hNFEx _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (zero_lt_num (d := dX) (by decide))) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv0 (by omega) (by omega)) (hNFEx _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv1 (by omega) (by omega)) (hNFEx _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7T_ne_zero (zero_lt_num (d := dP) (by decide))) (eqSymm (andEL (pair_inj (andEL assumeHead)))))
  exact impE (ofDerives hClosed) h

theorem xCount7_elim_cons_X {Γ : List Form} (rV : Nat) {t c : Term}
    (hrV : rV < 800) (ht : TermBelow 800 t) (hc : TermBelow 800 c) (hr_nf : rV ∉ t.vars ∧ rV ∉ c.vars)
    (h : Prov Γ (XCount7 (push7 dX t) c)) : Prov Γ (.ex rV (.and (.eq c (.succ (.var rV))) (XCount7 t (.var rV)))) := by
  let Q := Form.ex rV (.and (.eq c (.succ (.var rV))) (XCount7 t (.var rV)))
  have hClosed : Prov [] (.imp (XCount7 (push7 dX t) c) Q) := by
    refine impI ?_
    have he : Prov [XCount7 (push7 dX t) c] _ := horn_elim xCount7Body_valid (termBelow_tup2 (termBelow_push7 dX ht) hc) assumeHead
    rw [xCount7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 801 → FreshInCtx u [XCount7 (push7 dX t) c] := fun u _ _ =>
      freshInCtx_cons (xCount7_not_free (not_mem_push7 (termBelow_not_mem ht (by omega))) (termBelow_not_mem hc (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 801 → u ∉ Q.freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (termBelow_not_mem hc (by omega)) (by simp [Term.vars]; omega))
        (xCount7_not_free (termBelow_not_mem ht (by omega)) (by simp [Term.vars]; omega))))
    have hNFEx : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 801 → u ∉ (Form.ex hv0 (.ex hv1 p)).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · have h1 : u = hv1 := by omega
        subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
    refine orE he (botE (negE (push7T_ne_zero (zero_lt_num (d := dX) (by decide))) (andEL (pair_inj assumeHead)))) (orE assumeHead ?_ ?_)
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv0 (by omega) (by omega)) (hNFEx _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv1 (by omega) (by omega)) (hNFEx _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      let bX := Form.and (.eq (tup2 (push7 dX t) c) (tup2 (push7 dX (.var hv0)) (.succ (.var hv1)))) (XCount7 (.var hv0) (.var hv1))
      let bP := Form.and (.eq (tup2 (push7 dX t) c) (tup2 (push7 dP (.var hv0)) (.var hv1))) (XCount7 (.var hv0) (.var hv1))
      have hbX : rV ∉ bX.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_push7 hr_nf.1) hr_nf.2) (not_mem_tup2_vars (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))
        (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hbP : rV ∉ bP.freeVars := not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup2_vars (not_mem_push7 hr_nf.1) hr_nf.2) (not_mem_tup2_vars (not_mem_push7 (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))
        (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      refine exE rV (freshInCtx_cons hbX (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hbX))))
        (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hbX)))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hbP)))))
          (freshInCtx_cons (xCount7_not_free (not_mem_push7 hr_nf.1) hr_nf.2) (freshInCtx_nil _)))))
        (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var hv1) (by simp [Term.vars]; omega)) ?_
      let Δ1 := Form.eq (.var rV) (.var hv1) :: bX :: .ex hv0 (.ex hv1 bX) :: .or (.ex hv0 (.ex hv1 bX)) (.ex hv0 (.ex hv1 bP)) :: [XCount7 (push7 dX t) c]
      have hP : Prov Δ1 _ := pair_inj (andEL (weakHead assumeHead))
      exact exI_self rV _ (andI (eqTrans (andER hP) (congrSucc (eqSymm assumeHead)))
        (xCount7_congr (to900v hv0) (to900v hv1) (to900 ht) (to900 (termBelow_var hrV))
          (eqSymm (push7_inj_same (by decide) (andEL hP))) (eqSymm assumeHead) (andER (weakHead assumeHead))))
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv0 (by omega) (by omega)) (hNFEx _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv1 (by omega) (by omega)) (hNFEx _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7_ne_of_ne (a := dX) (b := dP) (by decide) (by decide) (by decide)) (andEL (pair_inj (andEL assumeHead))))
  exact impE (ofDerives hClosed) h

theorem xCount7_elim_cons_P {Γ : List Form} {t c : Term} (ht : TermBelow 800 t) (hc : TermBelow 800 c)
    (h : Prov Γ (XCount7 (push7 dP t) c)) : Prov Γ (XCount7 t c) := by
  have hClosed : Prov [] (.imp (XCount7 (push7 dP t) c) (XCount7 t c)) := by
    refine impI ?_
    have he : Prov [XCount7 (push7 dP t) c] _ := horn_elim xCount7Body_valid (termBelow_tup2 (termBelow_push7 dP ht) hc) assumeHead
    rw [xCount7_eval_subst] at he
    have hFr : ∀ u, 800 ≤ u → u ≤ 801 → FreshInCtx u [XCount7 (push7 dP t) c] := fun u _ _ =>
      freshInCtx_cons (xCount7_not_free (not_mem_push7 (termBelow_not_mem ht (by omega))) (termBelow_not_mem hc (by omega))) (freshInCtx_nil _)
    have hG : ∀ u, 800 ≤ u → u ≤ 801 → u ∉ (XCount7 t c).freeVars := fun u _ _ =>
      xCount7_not_free (termBelow_not_mem ht (by omega)) (termBelow_not_mem hc (by omega))
    have hNFEx : ∀ (p : Form) (u : Nat), 800 ≤ u → u ≤ 801 → u ∉ (Form.ex hv0 (.ex hv1 p)).freeVars := fun _ u _ _ => by
      by_cases h0 : u = hv0
      · subst h0; exact not_mem_freeVars_ex_self hv0 _
      · have h1 : u = hv1 := by omega
        subst h1; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))
    refine orE he (botE (negE (push7T_ne_zero (zero_lt_num (d := dP) (by decide))) (andEL (pair_inj assumeHead)))) (orE assumeHead ?_ ?_)
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv0 (by omega) (by omega)) (hNFEx _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv1 (by omega) (by omega)) (hNFEx _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (push7_ne_of_ne (a := dP) (b := dX) (by decide) (by decide) (by decide)) (andEL (pair_inj (andEL assumeHead))))
    · refine exE2 hv0 hv1
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv0 (by omega) (by omega)) (hNFEx _ hv0 (by omega) (by omega))) (hFr hv0 (by omega) (by omega))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (hNFEx _ hv1 (by omega) (by omega)) (hNFEx _ hv1 (by omega) (by omega))) (hFr hv1 (by omega) (by omega))))
        (hG hv0 (by omega) (by omega)) (hG hv1 (by omega) (by omega)) assumeHead ?_
      let bX := Form.and (.eq (tup2 (push7 dP t) c) (tup2 (push7 dX (.var hv0)) (.succ (.var hv1)))) (XCount7 (.var hv0) (.var hv1))
      let bP := Form.and (.eq (tup2 (push7 dP t) c) (tup2 (push7 dP (.var hv0)) (.var hv1))) (XCount7 (.var hv0) (.var hv1))
      let Δ1 := bP :: .ex hv0 (.ex hv1 bP) :: .or (.ex hv0 (.ex hv1 bX)) (.ex hv0 (.ex hv1 bP)) :: [XCount7 (push7 dP t) c]
      have hP : Prov Δ1 _ := pair_inj (andEL assumeHead)
      exact xCount7_congr (to900v hv0) (to900v hv1) (to900 ht) (to900 hc)
        (eqSymm (push7_inj_same (by decide) (andEL hP))) (eqSymm (andER hP)) (andER assumeHead)
  exact impE (ofDerives hClosed) h

theorem xCount7_total {Γ : List Form} (cV : Nat) {xs : Term}
    (hc : cV < 800) (hxs : TermBelow 800 xs) (hc_nf : cV ∉ xs.vars)
    (hD : Prov Γ (Data7 xs)) : Prov Γ (.ex cV (XCount7 xs (.var cV))) := by
  let F (a : Term) : Form := .imp (Data7 a) (.ex hv0 (XCount7 a (.var hv0)))
  have hFB : ∀ a, AllBoundIn 800 906 (F a) := fun _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_ex (by omega) (by omega) (xCount7_boundIn _ _))
  have hFSub : ∀ a v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F a).subst v s = F (a.subst v s) := fun _ v hv _ => by
    simp only [F, Form.ex, Form.subst, show hv0 ≠ v by omega, ↓reduceIte,
      data7_subst _ v (by omega), xCount7_subst _ _ v (by omega), Term.subst]
  have hEx := impE (strong_ind_fn0 (Γ := Γ) F hFB hFSub (by
    refine impI ?_
    let IH := Form.bAll 709 (.var 700) (F (.var 709))
    let Δ0 := [Data7 (.var 700), IH]
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_imp (data7_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_ex (by by_cases h0 : u = hv0; exact Or.inl h0; exact Or.inr (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))⟩)
    have hFr0 : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u hu) (freshInCtx_nil _))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 621 → u ∉ (Form.ex hv0 (XCount7 (.var 700) (.var hv0))).freeVars := fun u _ _ =>
      not_mem_freeVars_ex (Or.inr (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    refine data7_cases 620 (by decide) (tbv 700) (by simp [Term.vars]) (hFr0 620 (Or.inr ⟨by omega, by omega⟩))
      (hGNF 620 (by omega) (by omega)) assumeHead ?_ ?_ ?_
    · refine exI_below hv0 .zero _ (xCount7_boundIn _ _) tb0 ?_
      simp only [xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide]
      exact xCount7_congr (to900 tb0) (to900 tb0) (to900v 700) (to900 tb0) (eqSymm assumeHead) (eqRefl _) xCount7_nil
    · let bC := Form.and (.eq (.var 700) (push7 dX (.var 620))) (Data7 (.var 620))
      have hlt : Prov (bC :: Δ0) (.lt (.var 620) (.var 700)) := ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dX) (by decide) (.var 620))
      have hIH := impE (inst_ball_fn0 F hFB (fun a v hv s => hFSub a v (by omega) s) (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
      have hbC_nf : ∀ u, (u = hv0 ∨ u = 621) → u ∉ bC.freeVars := fun u hu =>
        not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega))
      refine exE hv0 (freshInCtx_cons (hbC_nf hv0 (Or.inl rfl)) (hFr0 hv0 (Or.inl rfl))) (not_mem_freeVars_ex_self hv0 _) hIH ?_
      refine exE 621 (freshInCtx_cons (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (hbC_nf 621 (Or.inr rfl)) (hFr0 621 (Or.inr ⟨by omega, by omega⟩))))
        (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv0) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv0) :: XCount7 (.var 620) (.var hv0) :: bC :: Δ0
      have hC621 : Prov Δ2 _ := xCount7_congr (to900v 620) (to900v hv0) (to900v 620) (to900v 621) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      refine exI_below hv0 (.succ (.var 621)) _ (xCount7_boundIn _ _) (termBelow_succ (tbv 621)) ?_
      simp only [xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide]
      exact xCount7_congr (to900 (termBelow_push7 dX (tbv 620))) (to900 (termBelow_succ (tbv 621))) (to900v 700) (to900 (termBelow_succ (tbv 621)))
        (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _) (xCount7_cons_X (tbv 620) (tbv 621) hC621)
    · let bC := Form.and (.eq (.var 700) (push7 dP (.var 620))) (Data7 (.var 620))
      have hlt : Prov (bC :: Δ0) (.lt (.var 620) (.var 700)) := ltRwR (.var 620) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 620))
      have hIH := impE (inst_ball_fn0 F hFB (fun a v hv s => hFSub a v (by omega) s) (tbv 620) (weakHead (weakHead assumeHead)) hlt) (andER assumeHead)
      have hbC_nf : ∀ u, (u = hv0 ∨ u = 621) → u ∉ bC.freeVars := fun u hu =>
        not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega))
      refine exE hv0 (freshInCtx_cons (hbC_nf hv0 (Or.inl rfl)) (hFr0 hv0 (Or.inl rfl))) (not_mem_freeVars_ex_self hv0 _) hIH ?_
      refine exE 621 (freshInCtx_cons (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (hbC_nf 621 (Or.inr rfl)) (hFr0 621 (Or.inr ⟨by omega, by omega⟩))))
        (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv0) (by simp [Term.vars])) ?_
      let Δ2 := Form.eq (.var 621) (.var hv0) :: XCount7 (.var 620) (.var hv0) :: bC :: Δ0
      have hC621 : Prov Δ2 _ := xCount7_congr (to900v 620) (to900v hv0) (to900v 620) (to900v 621) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
      refine exI_below hv0 (.var 621) _ (xCount7_boundIn _ _) (tbv 621) ?_
      simp only [xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide]
      exact xCount7_congr (to900 (termBelow_push7 dP (tbv 620))) (to900v 621) (to900v 700) (to900v 621)
        (eqSymm (andEL (weakHead (weakHead assumeHead)))) (eqRefl _) (xCount7_cons_P (tbv 620) (tbv 621) hC621)) hxs) hD
  have hRen : Prov [] (.imp (.ex hv0 (XCount7 xs (.var hv0))) (.ex cV (XCount7 xs (.var cV)))) := by
    refine impI (exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (xCount7_not_free (termBelow_not_mem hxs (by omega)) (by simp [Term.vars]; omega)))) assumeHead ?_)
    have hb0 : cV ∉ (XCount7 xs (.var hv0)).freeVars := xCount7_not_free hc_nf (by simp [Term.vars]; omega)
    refine exE cV (freshInCtx_cons hb0 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb0)) (freshInCtx_nil _)))
      (not_mem_freeVars_ex_self cV _) (ex_eq_var cV (.var hv0) (by simp [Term.vars]; omega)) ?_
    exact exI_self cV _ (xCount7_congr (to900 hxs) (to900v hv0) (to900 hxs) (to900 (termBelow_var hc))
      (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
  exact impE (ofDerives hRen) hEx

theorem xCount7_unique {Γ : List Form} {xs c1 c2 : Term}
    (hxs : TermBelow 800 xs) (hc1 : TermBelow 800 c1) (hc2 : TermBelow 800 c2)
    (hD : Prov Γ (Data7 xs)) (h1 : Prov Γ (XCount7 xs c1)) (h2 : Prov Γ (XCount7 xs c2)) :
    Prov Γ (.eq c1 c2) := by
  let F (x' a' : Term) : Form := .imp (Data7 x') (.imp (XCount7 x' a') (.all hv0 (.imp (XCount7 x' (.var hv0)) (.eq a' (.var hv0)))))
  have hFB : ∀ x' a', AllBoundIn 800 906 (F x' a') := fun _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (xCount7_boundIn _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (xCount7_boundIn _ _) (allBoundIn_eq _ _ _ _))))
  have hFFV : ∀ x' a' z, z ∈ (F x' a').freeVars → z ∈ x'.vars ∨ z ∈ a'.vars := fun _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨h | h, h0⟩
    · exact Or.inl (data7_freeVars _ z h)
    · exact xCount7_freeVars _ _ z h
    · rcases xCount7_freeVars _ _ z h with h | h
      · exact Or.inl h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases h with h | h
      · exact Or.inr h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
  have hFSub : ∀ x' a' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x' a').subst v s = F (x'.subst v s) (a'.subst v s) := fun _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, data7_subst _ v (by omega), xCount7_subst _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn1 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (F (.var 709) (.var 710)))
    have hFrIH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 623)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ u hm with h | h <;> simp [Term.vars] at h <;> omega))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl rfl)) (freshInCtx_nil _)))) (impI ?_)))
    let Δ0 := [XCount7 (.var 700) (.var hv0), XCount7 (.var 700) (.var 710), Data7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 623 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 623 → u ∉ (Form.eq (.var 710) (.var hv0)).freeVars := fun u _ _ =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr1 : ∀ u, 621 ≤ u → u ≤ 623 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega))
    have hC2 : Prov Δ1 (XCount7 (.var 700) (.var 620)) :=
      xCount7_congr (to900v 700) (to900v hv0) (to900v 700) (to900v 620) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead)
    refine data7_cases 621 (by decide) (tbv 700) (by simp [Term.vars]) (hFr1 621 (by omega) (by omega))
      (hGNF 621 (by omega) (by omega)) (weakHead (weakHead (weakHead assumeHead))) ?_ ?_ ?_
    · have hE1 : Prov (.eq (.var 700) .zero :: Δ1) _ := xCount7_elim_nil (tbv 710)
        (xCount7_congr (to900v 700) (to900v 710) (to900 tb0) (to900v 710) assumeHead (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have hE2 : Prov (.eq (.var 700) .zero :: Δ1) _ := xCount7_elim_nil (tbv 620)
        (xCount7_congr (to900v 700) (to900v 620) (to900 tb0) (to900v 620) assumeHead (eqRefl _) (weakHead hC2))
      exact eqTrans hE1 (eqTrans (eqSymm hE2) (weakHead assumeHead))
    · let Δ2 := Form.and (.eq (.var 700) (push7 dX (.var 621))) (Data7 (.var 621)) :: Δ1
      have hFr2 : ∀ u, 622 ≤ u → u ≤ 623 → FreshInCtx u Δ2 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))
          (hFr1 u (by omega) (by omega))
      have hEx1 : Prov Δ2 _ := xCount7_elim_cons_X 622 (by decide) (tbv 621) (tbv 710) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (xCount7_congr (to900v 700) (to900v 710) (to900 (termBelow_push7 dX (tbv 621))) (to900v 710) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      refine exE 622 (hFr2 622 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) hEx1 ?_
      let Δ3 := Form.and (.eq (.var 710) (.succ (.var 622))) (XCount7 (.var 621) (.var 622)) :: Δ2
      have hEx2 : Prov Δ3 _ := xCount7_elim_cons_X 623 (by decide) (tbv 621) (tbv 620) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (xCount7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7 dX (tbv 621))) (to900v 620) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead hC2)))
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr2 623 (by omega) (by omega))) (hGNF 623 (by omega) (by omega)) hEx2 ?_
      let Δ4 := Form.and (.eq (.var 620) (.succ (.var 623))) (XCount7 (.var 621) (.var 623)) :: Δ3
      have hlt : Prov Δ4 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (tail_lt_push7 (d := dX) (by decide) (.var 621))
      have hIH := impE (impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 621) (tbv 622) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hlt)
        (andER (weakHead (weakHead assumeHead)))) (andER (weakHead assumeHead))
      have hE := allE_below hv0 (.var 623) _ (allBoundIn_imp (xCount7_boundIn _ _) (allBoundIn_eq _ _ _ _)) (tbv 623) hIH
      simp only [Form.subst, xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (621 : Nat) ≠ hv0 by decide, show (622 : Nat) ≠ hv0 by decide] at hE
      exact eqTrans (andEL (weakHead assumeHead)) (eqTrans (congrSucc (impE hE (andER assumeHead))) (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead (weakHead assumeHead)))))
    · let Δ2 := Form.and (.eq (.var 700) (push7 dP (.var 621))) (Data7 (.var 621)) :: Δ1
      have h1' : Prov Δ2 _ := xCount7_elim_cons_P (tbv 621) (tbv 710)
        (xCount7_congr (to900v 700) (to900v 710) (to900 (termBelow_push7 dP (tbv 621))) (to900v 710) (andEL assumeHead) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))))
      have h2' : Prov Δ2 _ := xCount7_elim_cons_P (tbv 621) (tbv 620)
        (xCount7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7 dP (tbv 621))) (to900v 620) (andEL assumeHead) (eqRefl _) (weakHead hC2))
      have hlt : Prov Δ2 (.lt (.var 621) (.var 700)) := ltRwR (.var 621) (eqSymm (andEL assumeHead)) (tail_lt_push7 (d := dP) (by decide) (.var 621))
      have hIH := impE (impE (inst_ball_fn1 F hFB hFFV (fun a b v hv s => hFSub a b v (by omega) s)
        (tbv 621) (tbv 710) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) hlt) (andER assumeHead)) h1'
      have hE := allE_below hv0 (.var 620) _ (allBoundIn_imp (xCount7_boundIn _ _) (allBoundIn_eq _ _ _ _)) (tbv 620) hIH
      simp only [Form.subst, xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (621 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide] at hE
      exact eqTrans (impE hE h2') (weakHead assumeHead)) hxs hc1
  have hE := allE_below hv0 c2 _ (allBoundIn_imp (xCount7_boundIn _ _) (allBoundIn_eq _ _ _ _)) hc2 (impE (impE hAll hD) h1)
  simp only [Form.subst, xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv0 c2 (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free c1 hv0 c2 (termBelow_not_mem hc1 (by omega))] at hE
  exact impE hE h2

theorem xCount7_push7 {Γ : List Form} {xs ys xy cx cy : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hxy : TermBelow 800 xy)
    (hcx : TermBelow 800 cx) (hcy : TermBelow 800 cy)
    (hDx : Prov Γ (Data7 xs)) (hP : Prov Γ (Push7 xs ys xy))
    (hCx : Prov Γ (XCount7 xs cx)) (hCy : Prov Γ (XCount7 ys cy)) :
    Prov Γ (XCount7 xy (.add cx cy)) := by
  let F (x' y' cy' : Term) : Form :=
    .imp (Data7 x') (.imp (XCount7 y' cy') (.all hv0 (.all hv1
      (.imp (Push7 x' y' (.var hv0)) (.imp (XCount7 x' (.var hv1)) (XCount7 (.var hv0) (.add (.var hv1) cy')))))))
  have hFB : ∀ x' y' cy', AllBoundIn 800 906 (F x' y' cy') := fun _ _ _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_imp (xCount7_boundIn _ _)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _))))))
  have hFFV : ∀ x' y' cy' z, z ∈ (F x' y' cy').freeVars → z ∈ x'.vars ∨ z ∈ y'.vars ∨ z ∈ cy'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with h | h | ⟨⟨h | h | h, h1⟩, h0⟩
    · exact Or.inl (data7_freeVars _ z h)
    · rcases xCount7_freeVars _ _ z h with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases push7_freeVars _ _ _ z h with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exfalso; exact h0 (by simpa [Term.vars] using h)
    · rcases xCount7_freeVars _ _ z h with h | h
      · exact Or.inl h
      · exfalso; exact h1 (by simpa [Term.vars] using h)
    · rcases xCount7_freeVars _ _ z h with h | h
      · exfalso; exact h0 (by simpa [Term.vars] using h)
      · simp only [Term.vars, List.mem_append] at h
        rcases h with h | h
        · exfalso; exact h1 (by simpa [Term.vars] using h)
        · exact Or.inr (Or.inr h)
  have hFSub : ∀ x' y' cy' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F x' y' cy').subst v s = F (x'.subst v s) (y'.subst v s) (cy'.subst v s) := fun _ _ _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
      data7_subst _ v (by omega), push7_subst_form _ _ _ v (by omega), xCount7_subst _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn2 (Γ := Γ) F hFB hFFV hFSub (by
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (F (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, (u ≥ 800 ∨ (620 ≤ u ∧ u ≤ 624)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_all (Or.inr (not_mem_freeVars_all (Or.inr (by
        intro hm; rcases hFFV _ _ _ u hm with h | h | h <;> simp [Term.vars] at h <;> omega))))⟩)
    refine impI (impI (allI hv0 (freshInCtx_cons (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
      (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl (by omega))) (freshInCtx_nil _))))
      (allI hv1 (freshInCtx_cons (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv1 (Or.inl (by omega))) (freshInCtx_nil _))))
        (impI (impI ?_)))))
    let Δ0 := [XCount7 (.var 700) (.var hv1), Push7 (.var 700) (.var 710) (.var hv0), XCount7 (.var 710) (.var 711), Data7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 624 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (push7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _)))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 624 → u ∉ (XCount7 (.var hv0) (.add (.var hv1) (.var 711))).freeVars := fun u _ _ =>
      xCount7_not_free (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
      (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr2 : ∀ u, 622 ≤ u → u ≤ 624 → FreshInCtx u Δ2 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega)))
    have hP620 : Prov Δ2 (Push7 (.var 700) (.var 710) (.var 620)) :=
      push7_form_congr (to900v 700) (to900v 710) (to900v hv0) (to900v 700) (to900v 710) (to900v 620)
        (eqRefl _) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))
    have hC621 : Prov Δ2 (XCount7 (.var 700) (.var 621)) :=
      xCount7_congr (to900v 700) (to900v hv1) (to900v 700) (to900v 621) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead assumeHead))
    refine data7_cases 622 (by decide) (tbv 700) (by simp [Term.vars]) (hFr2 622 (by omega) (by omega))
      (hGNF 622 (by omega) (by omega)) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) ?_ ?_ ?_
    · have hE0 : Prov (.eq (.var 700) .zero :: Δ2) _ := push7_elim_nil (tbv 710) (tbv 620)
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 tb0) (to900v 710) (to900v 620) assumeHead (eqRefl _) (eqRefl _) (weakHead hP620))
      have hE1 : Prov (.eq (.var 700) .zero :: Δ2) _ := xCount7_elim_nil (tbv 621)
        (xCount7_congr (to900v 700) (to900v 621) (to900 tb0) (to900v 621) assumeHead (eqRefl _) (weakHead hC621))
      exact xCount7_congr (to900v 710) (to900v 711) (to900v hv0) (termOutside_of_below (termBelow_add (termBelow_var (N := 900) (x := hv1) (by decide)) (termBelow_var (N := 900) (x := 711) (by decide))))
        (eqTrans (eqSymm hE0) (weakHead (weakHead assumeHead)))
        (eqTrans (eqSymm (zeroAdd (.var 711))) (congrAdd (eqTrans (eqSymm hE1) (weakHead assumeHead)) (eqRefl _)))
        (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
    · let Δ3 := Form.and (.eq (.var 700) (push7 dX (.var 622))) (Data7 (.var 622)) :: Δ2
      have hFr3 : ∀ u, 623 ≤ u → u ≤ 624 → FreshInCtx u Δ3 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))
          (hFr2 u (by omega) (by omega))
      have hExP : Prov Δ3 _ := push7_elim_cons 623 (by decide) (termBelow_num 800 dX) (tbv 622) (tbv 710) (tbv 620)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (zero_lt_num (by decide)) (num_lt_radix (by decide))
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7 dX (tbv 622))) (to900v 710) (to900v 620) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead hP620))
      refine exE 623 (hFr3 623 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) hExP ?_
      let Δ4 := Form.and (.eq (.var 620) (push7 dX (.var 623))) (Push7 (.var 622) (.var 710) (.var 623)) :: Δ3
      have hExC : Prov Δ4 _ := xCount7_elim_cons_X 624 (by decide) (tbv 622) (tbv 621) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (xCount7_congr (to900v 700) (to900v 621) (to900 (termBelow_push7 dX (tbv 622))) (to900v 621) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead hC621)))
      refine exE 624 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars])))
        (push7_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) (hFr3 624 (by omega) (by omega)))
        (hGNF 624 (by omega) (by omega)) hExC ?_
      let Δ5 := Form.and (.eq (.var 621) (.succ (.var 624))) (XCount7 (.var 622) (.var 624)) :: Δ4
      have hlt : Prov Δ5 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (tail_lt_push7 (d := dX) (by decide) (.var 622))
      have hIH := impE (impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 622) (tbv 710) (tbv 711) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) hlt)
        (andER (weakHead (weakHead assumeHead)))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
      have hE0 := allE_below hv0 (.var 623) _ (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)))) (tbv 623) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, push7_subst_form _ _ _ hv0 (Or.inl (by decide)),
        xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, show (622 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 624) _ (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _))) (tbv 624) hE0
      simp only [Form.subst, push7_subst_form _ _ _ hv1 (Or.inl (by decide)), xCount7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (622 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (623 : Nat) ≠ hv1 by decide] at hE1
      have hRec := impE (impE hE1 (andER (weakHead assumeHead))) (andER assumeHead)
      exact xCount7_congr (to900 (termBelow_push7 dX (tbv 623))) (to900 (termBelow_succ (termBelow_add (tbv 624) (tbv 711))))
        (to900v hv0) (termOutside_of_below (termBelow_add (termBelow_var (N := 900) (x := hv1) (by decide)) (termBelow_var (N := 900) (x := 711) (by decide))))
        (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (eqTrans (eqSymm (succAdd (.var 624) (.var 711))) (congrAdd (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _)))
        (xCount7_cons_X (tbv 623) (termBelow_add (tbv 624) (tbv 711)) hRec)
    · let Δ3 := Form.and (.eq (.var 700) (push7 dP (.var 622))) (Data7 (.var 622)) :: Δ2
      have hExP : Prov Δ3 _ := push7_elim_cons 623 (by decide) (termBelow_num 800 dP) (tbv 622) (tbv 710) (tbv 620)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ (zero_lt_num (by decide)) (num_lt_radix (by decide))
        (push7_form_congr (to900v 700) (to900v 710) (to900v 620) (to900 (termBelow_push7 dP (tbv 622))) (to900v 710) (to900v 620) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead hP620))
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_push7 (by simp [Term.vars]))) (data7_not_free (by simp [Term.vars])))
        (hFr2 623 (by omega) (by omega))) (hGNF 623 (by omega) (by omega)) hExP ?_
      let Δ4 := Form.and (.eq (.var 620) (push7 dP (.var 623))) (Push7 (.var 622) (.var 710) (.var 623)) :: Δ3
      have hC' : Prov Δ4 _ := xCount7_elim_cons_P (tbv 622) (tbv 621)
        (xCount7_congr (to900v 700) (to900v 621) (to900 (termBelow_push7 dP (tbv 622))) (to900v 621) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead hC621)))
      have hlt : Prov Δ4 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (weakHead assumeHead))) (tail_lt_push7 (d := dP) (by decide) (.var 622))
      have hIH := impE (impE (inst_ball_fn2 F hFB hFFV (fun a b c v hv s => hFSub a b c v (by omega) s)
        (tbv 622) (tbv 710) (tbv 711) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) hlt)
        (andER (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hE0 := allE_below hv0 (.var 623) _ (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)))) (tbv 623) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, push7_subst_form _ _ _ hv0 (Or.inl (by decide)),
        xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, show (622 : Nat) ≠ hv0 by decide, show (710 : Nat) ≠ hv0 by decide, show (711 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 621) _ (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _))) (tbv 621) hE0
      simp only [Form.subst, push7_subst_form _ _ _ hv1 (Or.inl (by decide)), xCount7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (622 : Nat) ≠ hv1 by decide, show (710 : Nat) ≠ hv1 by decide, show (711 : Nat) ≠ hv1 by decide, show (623 : Nat) ≠ hv1 by decide] at hE1
      have hRec := impE (impE hE1 (andER assumeHead)) hC'
      exact xCount7_congr (to900 (termBelow_push7 dP (tbv 623))) (to900 (termBelow_add (tbv 621) (tbv 711)))
        (to900v hv0) (termOutside_of_below (termBelow_add (termBelow_var (N := 900) (x := hv1) (by decide)) (termBelow_var (N := 900) (x := 711) (by decide))))
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead (weakHead (weakHead assumeHead))))
        (congrAdd (weakHead (weakHead assumeHead)) (eqRefl _)) (xCount7_cons_P (tbv 623) (termBelow_add (tbv 621) (tbv 711)) hRec)) hxs hys hcy
  have hE0 := allE_below hv0 xy _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)))) hxy (impE (impE hAll hDx) hCy)
  simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, push7_subst_form _ _ _ hv0 (Or.inl (by decide)),
    xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free xs hv0 xy (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv0 xy (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free cy hv0 xy (termBelow_not_mem hcy (by omega))] at hE0
  have hE1 := allE_below hv1 cx _ (allBoundIn_imp (push7_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _))) hcx hE0
  simp only [Form.subst, push7_subst_form _ _ _ hv1 (Or.inl (by decide)), xCount7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv1 cx (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys hv1 cx (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free cy hv1 cx (termBelow_not_mem hcy (by omega)),
    term_subst_of_not_free xy hv1 cx (termBelow_not_mem hxy (by omega))] at hE1
  exact impE (impE hE1 hP) hCx

theorem xCount7_rev7 {Γ : List Form} {xs rx c : Term}
    (hxs : TermBelow 800 xs) (hrx : TermBelow 800 rx) (hc : TermBelow 800 c)
    (hDx : Prov Γ (Data7 xs)) (hR : Prov Γ (Rev7 xs rx)) (hC : Prov Γ (XCount7 xs c)) :
    Prov Γ (XCount7 rx c) := by
  let F (x' : Term) : Form := .imp (Data7 x') (.all hv0 (.all hv1 (.imp (Rev7 x' (.var hv0)) (.imp (XCount7 x' (.var hv1)) (XCount7 (.var hv0) (.var hv1))))))
  have hFB : ∀ x', AllBoundIn 800 906 (F x') := fun _ =>
    allBoundIn_imp (data7_boundIn _) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)))))
  have hFSub : ∀ x' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x').subst v s = F (x'.subst v s) := fun _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, show hv1 ≠ v by omega, ↓reduceIte,
      data7_subst _ v (by omega), rev7Acc_subst _ _ _ v (by omega), xCount7_subst _ _ v (by omega), Term.subst]
  have hAll := strong_ind_fn0 (Γ := Γ) F hFB hFSub (by
    let IH := Form.bAll 709 (.var 700) (F (.var 709))
    have hFrIH : ∀ u, (u ≥ 800 ∨ (620 ≤ u ∧ u ≤ 625)) → u ∉ IH.freeVars := fun u hu =>
      not_mem_freeVars_bAll (Or.inr ⟨by simp [Term.vars]; omega, not_mem_freeVars_imp (data7_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_all (by by_cases h0 : u = hv0; exact Or.inl h0; exact Or.inr (not_mem_freeVars_all (by
          by_cases h1 : u = hv1; exact Or.inl h1; exact Or.inr (not_mem_freeVars_imp
            (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
            (not_mem_freeVars_imp (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))⟩)
    refine impI (allI hv0 (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv0 (Or.inl (by omega))) (freshInCtx_nil _)))
      (allI hv1 (freshInCtx_cons (data7_not_free (by simp [Term.vars])) (freshInCtx_cons (hFrIH hv1 (Or.inl (by omega))) (freshInCtx_nil _))) (impI (impI ?_))))
    let Δ0 := [XCount7 (.var 700) (.var hv1), Rev7 (.var 700) (.var hv0), Data7 (.var 700), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 625 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (data7_not_free (by simp [Term.vars]; omega)) (freshInCtx_cons (hFrIH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 625 → u ∉ (XCount7 (.var hv0) (.var hv1)).freeVars := fun u _ _ =>
      xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
    refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
      (hGNF 621 (by omega) (by omega)) (ex_eq_var 621 (.var hv1) (by simp [Term.vars])) ?_
    let Δ2 := Form.eq (.var 621) (.var hv1) :: Form.eq (.var 620) (.var hv0) :: Δ0
    have hFr2 : ∀ u, 622 ≤ u → u ≤ 625 → FreshInCtx u Δ2 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega)))
    have hR620 : Prov Δ2 (Rev7 (.var 700) (.var 620)) :=
      rev7_congr (to900v 700) (to900v hv0) (to900v 700) (to900v 620) (eqRefl _) (eqSymm (weakHead assumeHead)) (weakHead (weakHead (weakHead assumeHead)))
    have hC621 : Prov Δ2 (XCount7 (.var 700) (.var 621)) :=
      xCount7_congr (to900v 700) (to900v hv1) (to900v 700) (to900v 621) (eqRefl _) (eqSymm assumeHead) (weakHead (weakHead assumeHead))
    refine data7_cases 622 (by decide) (tbv 700) (by simp [Term.vars]) (hFr2 622 (by omega) (by omega))
      (hGNF 622 (by omega) (by omega)) (weakHead (weakHead (weakHead (weakHead assumeHead)))) ?_ ?_ ?_
    · have hE0 : Prov (.eq (.var 700) .zero :: Δ2) _ := rev7Acc_elim_nil tb0 (tbv 620)
        (rev7_congr (to900v 700) (to900v 620) (to900 tb0) (to900v 620) assumeHead (eqRefl _) (weakHead hR620))
      have hE1 : Prov (.eq (.var 700) .zero :: Δ2) _ := xCount7_elim_nil (tbv 621)
        (xCount7_congr (to900v 700) (to900v 621) (to900 tb0) (to900v 621) assumeHead (eqRefl _) (weakHead hC621))
      exact xCount7_congr (to900 tb0) (to900 tb0) (to900v hv0) (to900v hv1)
        (eqTrans (eqSymm hE0) (weakHead (weakHead assumeHead))) (eqTrans (eqSymm hE1) (weakHead assumeHead)) xCount7_nil
    · let Δ3 := Form.and (.eq (.var 700) (push7 dX (.var 622))) (Data7 (.var 622)) :: Δ2
      have hFr3 : ∀ u, 623 ≤ u → u ≤ 625 → FreshInCtx u Δ3 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))
          (hFr2 u (by omega) (by omega))
      have hExRt : Prov Δ3 _ := rev7_total 623 (by decide) (tbv 622) (by simp [Term.vars]) (data7_to_nz7 (tbv 622) (andER assumeHead))
      refine exE 623 (hFr3 623 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) hExRt ?_
      let Δ4 := Rev7 (.var 622) (.var 623) :: Δ3
      have hFr4 : ∀ u, 624 ≤ u → u ≤ 625 → FreshInCtx u Δ4 := fun u hlo hhi =>
        freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega)) (hFr3 u (by omega) (by omega))
      have hExC : Prov Δ4 _ := xCount7_elim_cons_X 624 (by decide) (tbv 622) (tbv 621) ⟨by simp [Term.vars], by simp [Term.vars]⟩
        (xCount7_congr (to900v 700) (to900v 621) (to900 (termBelow_push7 dX (tbv 622))) (to900v 621) (andEL (weakHead assumeHead)) (eqRefl _) (weakHead (weakHead hC621)))
      refine exE 624 (hFr4 624 (by omega) (by omega)) (hGNF 624 (by omega) (by omega)) hExC ?_
      let Δ5 := Form.and (.eq (.var 621) (.succ (.var 624))) (XCount7 (.var 622) (.var 624)) :: Δ4
      have hD623 : Prov Δ5 (Data7 (.var 623)) := rev7_data7 (tbv 622) (tbv 623) (andER (weakHead (weakHead assumeHead))) (weakHead assumeHead)
      have hExP : Prov Δ5 _ := push7_total 625 (by decide) (tbv 623) (termBelow_push7 dX tb0)
        ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩ (data7_to_nz7 (tbv 623) hD623)
      refine exE 625 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
        (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars]))) (hFr4 625 (by omega) (by omega)))
        (hGNF 625 (by omega) (by omega)) hExP ?_
      let Δ6 := Push7 (.var 623) (push7 dX .zero) (.var 625) :: Δ5
      have hEq625 : Prov Δ6 (.eq (.var 625) (.var 620)) :=
        rev7_unique (termBelow_push7 dX (tbv 622)) (tbv 625) (tbv 620)
          (data7_to_nz7 (termBelow_push7 dX (tbv 622)) (data7_cons_X (tbv 622) (andER (weakHead (weakHead (weakHead assumeHead))))))
          (rev7_cons_push7 (termBelow_num 800 dX) (tbv 622) (tbv 623) (tbv 625) (zero_lt_num (by decide)) (num_lt_radix (by decide))
            (data7_to_nz7 (tbv 622) (andER (weakHead (weakHead (weakHead assumeHead))))) (weakHead (weakHead assumeHead)) assumeHead)
          (rev7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7 dX (tbv 622))) (to900v 620)
            (andEL (weakHead (weakHead (weakHead assumeHead)))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead hR620)))))
      have hlt : Prov Δ6 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (tail_lt_push7 (d := dX) (by decide) (.var 622))
      have hIH := impE (inst_ball_fn0 F hFB (fun a v hv s => hFSub a v (by omega) s)
        (tbv 622) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) hlt)
        (andER (weakHead (weakHead (weakHead assumeHead))))
      have hE0 := allE_below hv0 (.var 623) _ (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)))) (tbv 623) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)),
        xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, show (622 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 624) _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _))) (tbv 624) hE0
      simp only [Form.subst, rev7Acc_subst _ _ _ hv1 (Or.inl (by decide)), xCount7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (622 : Nat) ≠ hv1 by decide, show (623 : Nat) ≠ hv1 by decide] at hE1
      have hC623 : Prov Δ6 (XCount7 (.var 623) (.var 624)) := impE (impE hE1 (weakHead (weakHead assumeHead))) (andER (weakHead assumeHead))
      have hC625 := xCount7_push7 (tbv 623) (termBelow_push7 dX tb0) (tbv 625) (tbv 624) (termBelow_succ tb0)
        (weakHead hD623) assumeHead hC623 (xCount7_cons_X tb0 tb0 xCount7_nil)
      exact xCount7_congr (to900v 625) (to900 (termBelow_add (tbv 624) (termBelow_succ tb0))) (to900v hv0) (to900v hv1)
        (eqTrans hEq625 (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        (eqTrans (addSucc (.var 624) .zero) (eqTrans (congrSucc (addZero (.var 624))) (eqTrans (eqSymm (andEL (weakHead assumeHead))) (weakHead (weakHead (weakHead (weakHead assumeHead))))))) hC625
    · let Δ3 := Form.and (.eq (.var 700) (push7 dP (.var 622))) (Data7 (.var 622)) :: Δ2
      have hFr3 : ∀ u, 623 ≤ u → u ≤ 624 → FreshInCtx u Δ3 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_push7 (by simp [Term.vars]; omega))) (data7_not_free (by simp [Term.vars]; omega)))
          (hFr2 u (by omega) (by omega))
      have hExRt : Prov Δ3 _ := rev7_total 623 (by decide) (tbv 622) (by simp [Term.vars]) (data7_to_nz7 (tbv 622) (andER assumeHead))
      refine exE 623 (hFr3 623 (by omega) (by omega)) (hGNF 623 (by omega) (by omega)) hExRt ?_
      let Δ4 := Rev7 (.var 622) (.var 623) :: Δ3
      have hD623 : Prov Δ4 (Data7 (.var 623)) := rev7_data7 (tbv 622) (tbv 623) (andER (weakHead assumeHead)) assumeHead
      have hExP : Prov Δ4 _ := push7_total 624 (by decide) (tbv 623) (termBelow_push7 dP tb0)
        ⟨by simp [Term.vars], not_mem_push7 (by simp [Term.vars])⟩ (data7_to_nz7 (tbv 623) hD623)
      refine exE 624 (freshInCtx_cons (rev7Acc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (hFr3 624 (by omega) (by omega)))
        (hGNF 624 (by omega) (by omega)) hExP ?_
      let Δ5 := Push7 (.var 623) (push7 dP .zero) (.var 624) :: Δ4
      have hEq624 : Prov Δ5 (.eq (.var 624) (.var 620)) :=
        rev7_unique (termBelow_push7 dP (tbv 622)) (tbv 624) (tbv 620)
          (data7_to_nz7 (termBelow_push7 dP (tbv 622)) (data7_cons_P (tbv 622) (andER (weakHead (weakHead assumeHead)))))
          (rev7_cons_push7 (termBelow_num 800 dP) (tbv 622) (tbv 623) (tbv 624) (zero_lt_num (by decide)) (num_lt_radix (by decide))
            (data7_to_nz7 (tbv 622) (andER (weakHead (weakHead assumeHead)))) (weakHead assumeHead) assumeHead)
          (rev7_congr (to900v 700) (to900v 620) (to900 (termBelow_push7 dP (tbv 622))) (to900v 620)
            (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead hR620))))
      have hC' : Prov Δ5 (XCount7 (.var 622) (.var 621)) := xCount7_elim_cons_P (tbv 622) (tbv 621)
        (xCount7_congr (to900v 700) (to900v 621) (to900 (termBelow_push7 dP (tbv 622))) (to900v 621)
          (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead hC621))))
      have hlt : Prov Δ5 (.lt (.var 622) (.var 700)) := ltRwR (.var 622) (eqSymm (andEL (weakHead (weakHead assumeHead)))) (tail_lt_push7 (d := dP) (by decide) (.var 622))
      have hIH := impE (inst_ball_fn0 F hFB (fun a v hv s => hFSub a v (by omega) s)
        (tbv 622) (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) hlt)
        (andER (weakHead (weakHead assumeHead)))
      have hE0 := allE_below hv0 (.var 623) _ (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)))) (tbv 623) hIH
      simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)),
        xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, show (622 : Nat) ≠ hv0 by decide] at hE0
      have hE1 := allE_below hv1 (.var 621) _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _))) (tbv 621) hE0
      simp only [Form.subst, rev7Acc_subst _ _ _ hv1 (Or.inl (by decide)), xCount7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (622 : Nat) ≠ hv1 by decide, show (623 : Nat) ≠ hv1 by decide] at hE1
      have hC623 : Prov Δ5 (XCount7 (.var 623) (.var 621)) := impE (impE hE1 (weakHead assumeHead)) hC'
      have hC624 := xCount7_push7 (tbv 623) (termBelow_push7 dP tb0) (tbv 624) (tbv 621) tb0
        (weakHead hD623) assumeHead hC623 (xCount7_cons_P tb0 tb0 xCount7_nil)
      exact xCount7_congr (to900v 624) (to900 (termBelow_add (tbv 621) tb0)) (to900v hv0) (to900v hv1)
        (eqTrans hEq624 (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (eqTrans (addZero (.var 621)) (weakHead (weakHead (weakHead assumeHead)))) hC624) hxs
  have hE0 := allE_below hv0 rx _ (allBoundIn_all (by omega) (by omega)
    (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _)))) hrx (impE hAll hDx)
  simp only [Form.subst, show hv1 ≠ hv0 by decide, ↓reduceIte, rev7Acc_subst _ _ _ hv0 (Or.inl (by decide)),
    xCount7_subst _ _ hv0 (Or.inl (by decide)), Term.subst, term_subst_of_not_free xs hv0 rx (termBelow_not_mem hxs (by omega))] at hE0
  have hE1 := allE_below hv1 c _ (allBoundIn_imp (rev7Acc_boundIn _ _ _) (allBoundIn_imp (xCount7_boundIn _ _) (xCount7_boundIn _ _))) hc hE0
  simp only [Form.subst, rev7Acc_subst _ _ _ hv1 (Or.inl (by decide)), xCount7_subst _ _ hv1 (Or.inl (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free xs hv1 c (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free rx hv1 c (termBelow_not_mem hrx (by omega))] at hE1
  exact impE (impE hE1 hR) hC

theorem xCount7_pushRun_dX {Γ : List Form} {n r : Term} (hn : TermBelow 800 n) (hr : TermBelow 800 r)
    (hPR : Prov Γ (PushRun (.num dX) n .zero r)) : Prov Γ (XCount7 r n) := by
  let F (n' : Term) : Form := .all hv0 (.imp (PushRun (.num dX) n' .zero (.var hv0)) (XCount7 (.var hv0) n'))
  have hFB : ∀ n', AllBoundIn 800 906 (F n') := fun _ =>
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (xCount7_boundIn _ _))
  have hFSub : ∀ n' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n').subst v s = F (n'.subst v s) := fun _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, pushRun_subst _ _ _ _ v (by omega),
      xCount7_subst _ _ v (by omega), term_subst_num, Term.subst]
  have hAll := nat_ind_fn0 (Γ := Γ) F hFB hFSub
    (by
      refine allI hv0 (freshInCtx_nil _) (impI ?_)
      refine exE 620 (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))
        (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := [Form.eq (.var 620) (.var hv0), PushRun (.num dX) .zero .zero (.var hv0)]
      have hE : Prov Δ1 _ := pushRun_elim_zero (termBelow_num 800 dX) tb0 (tbv 620)
        (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 tb0) (to900 tb0) (to900v hv0)
          (to900 (termBelow_num 800 dX)) (to900 tb0) (to900 tb0) (to900v 620) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
      exact xCount7_congr (to900 tb0) (to900 tb0) (to900v hv0) (to900 tb0) (eqTrans (eqSymm hE) assumeHead) (eqRefl _) xCount7_nil)
    (by
      have hFrH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ (F (.var 700)).freeVars := fun u hu =>
        not_mem_freeVars_all (by by_cases h0 : u = hv0; exact Or.inl h0; exact Or.inr (not_mem_freeVars_imp
          (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
      refine allI hv0 (freshInCtx_cons (hFrH hv0 (Or.inl rfl)) (freshInCtx_nil _)) (impI ?_)
      let Δ0 := [PushRun (.num dX) (.succ (.var 700)) .zero (.var hv0), F (.var 700)]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (hFrH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))
      have hGNF : ∀ u, 620 ≤ u → u ≤ 621 → u ∉ (XCount7 (.var hv0) (.succ (.var 700))).freeVars := fun u _ _ =>
        xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
      have hExR : Prov Δ1 _ := pushRun_elim_succ 621 (by decide) (termBelow_num 800 dX) (tbv 700) tb0 (tbv 620)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v hv0)
          (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 620) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega)) hExR ?_
      let Δ2 := Form.and (.eq (.var 620) (push7 dX (.var 621))) (PushRun (.num dX) (.var 700) .zero (.var 621)) :: Δ1
      have hE : Prov Δ2 _ := allE_below hv0 (.var 621) _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (xCount7_boundIn _ _))
        (tbv 621) (weakHead (weakHead (weakHead assumeHead)))
      simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), xCount7_subst _ _ hv0 (Or.inl (by decide)),
        term_subst_num, Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide] at hE
      exact xCount7_congr (to900 (termBelow_push7 dX (tbv 621))) (to900 (termBelow_succ (tbv 700))) (to900v hv0) (to900 (termBelow_succ (tbv 700)))
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead assumeHead)) (eqRefl _) (xCount7_cons_X (tbv 621) (tbv 700) (impE hE (andER assumeHead)))) hn
  have hE := allE_below hv0 r _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (xCount7_boundIn _ _)) hr hAll
  simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), xCount7_subst _ _ hv0 (Or.inl (by decide)),
    term_subst_num, Term.subst, ↓reduceIte, term_subst_of_not_free n hv0 r (termBelow_not_mem hn (by omega))] at hE
  exact impE hE hPR

theorem xCount7_pushRun_dP {Γ : List Form} {n r : Term} (hn : TermBelow 800 n) (hr : TermBelow 800 r)
    (hPR : Prov Γ (PushRun (.num dP) n .zero r)) : Prov Γ (XCount7 r .zero) := by
  let F (n' : Term) : Form := .all hv0 (.imp (PushRun (.num dP) n' .zero (.var hv0)) (XCount7 (.var hv0) .zero))
  have hFB : ∀ n', AllBoundIn 800 906 (F n') := fun _ =>
    allBoundIn_all (by omega) (by omega) (allBoundIn_imp (pushRun_boundIn _ _ _ _) (xCount7_boundIn _ _))
  have hFSub : ∀ n' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n').subst v s = F (n'.subst v s) := fun _ v hv _ => by
    simp only [F, Form.subst, show hv0 ≠ v by omega, ↓reduceIte, pushRun_subst _ _ _ _ v (by omega),
      xCount7_subst _ _ v (by omega), term_subst_num, Term.subst]
  have hAll := nat_ind_fn0 (Γ := Γ) F hFB hFSub
    (by
      refine allI hv0 (freshInCtx_nil _) (impI ?_)
      refine exE 620 (freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _))
        (xCount7_not_free (by simp [Term.vars]) (by simp [Term.vars])) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := [Form.eq (.var 620) (.var hv0), PushRun (.num dP) .zero .zero (.var hv0)]
      have hE : Prov Δ1 _ := pushRun_elim_zero (termBelow_num 800 dP) tb0 (tbv 620)
        (pushRun_congr (to900 (termBelow_num 800 dP)) (to900 tb0) (to900 tb0) (to900v hv0)
          (to900 (termBelow_num 800 dP)) (to900 tb0) (to900 tb0) (to900v 620) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
      exact xCount7_congr (to900 tb0) (to900 tb0) (to900v hv0) (to900 tb0) (eqTrans (eqSymm hE) assumeHead) (eqRefl _) xCount7_nil)
    (by
      have hFrH : ∀ u, (u = hv0 ∨ (620 ≤ u ∧ u ≤ 621)) → u ∉ (F (.var 700)).freeVars := fun u hu =>
        not_mem_freeVars_all (by by_cases h0 : u = hv0; exact Or.inl h0; exact Or.inr (not_mem_freeVars_imp
          (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]))))
      refine allI hv0 (freshInCtx_cons (hFrH hv0 (Or.inl rfl)) (freshInCtx_nil _)) (impI ?_)
      let Δ0 := [PushRun (.num dP) (.succ (.var 700)) .zero (.var hv0), F (.var 700)]
      have hFr0 : ∀ u, 620 ≤ u → u ≤ 621 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
          (freshInCtx_cons (hFrH u (Or.inr ⟨hlo, hhi⟩)) (freshInCtx_nil _))
      have hGNF : ∀ u, 620 ≤ u → u ≤ 621 → u ∉ (XCount7 (.var hv0) .zero).freeVars := fun u _ _ =>
        xCount7_not_free (by simp [Term.vars]; omega) (by simp [Term.vars])
      refine exE 620 (hFr0 620 (by omega) (by omega)) (hGNF 620 (by omega) (by omega)) (ex_eq_var 620 (.var hv0) (by simp [Term.vars])) ?_
      let Δ1 := Form.eq (.var 620) (.var hv0) :: Δ0
      have hExR : Prov Δ1 _ := pushRun_elim_succ 621 (by decide) (termBelow_num 800 dP) (tbv 700) tb0 (tbv 620)
        ⟨by rw [term_vars_num]; simp, by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (pushRun_congr (to900 (termBelow_num 800 dP)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v hv0)
          (to900 (termBelow_num 800 dP)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 620) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (weakHead assumeHead))
      refine exE 621 (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 621 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega)) hExR ?_
      let Δ2 := Form.and (.eq (.var 620) (push7 dP (.var 621))) (PushRun (.num dP) (.var 700) .zero (.var 621)) :: Δ1
      have hE : Prov Δ2 _ := allE_below hv0 (.var 621) _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (xCount7_boundIn _ _))
        (tbv 621) (weakHead (weakHead (weakHead assumeHead)))
      simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), xCount7_subst _ _ hv0 (Or.inl (by decide)),
        term_subst_num, Term.subst, ↓reduceIte, show (700 : Nat) ≠ hv0 by decide] at hE
      exact xCount7_congr (to900 (termBelow_push7 dP (tbv 621))) (to900 tb0) (to900v hv0) (to900 tb0)
        (eqTrans (eqSymm (andEL assumeHead)) (weakHead assumeHead)) (eqRefl _) (xCount7_cons_P (tbv 621) tb0 (impE hE (andER assumeHead)))) hn
  have hE := allE_below hv0 r _ (allBoundIn_imp (pushRun_boundIn _ _ _ _) (xCount7_boundIn _ _)) hr hAll
  simp only [Form.subst, pushRun_subst _ _ _ _ hv0 (Or.inl (by decide)), xCount7_subst _ _ hv0 (Or.inl (by decide)),
    term_subst_num, Term.subst, ↓reduceIte, term_subst_of_not_free n hv0 r (termBelow_not_mem hn (by omega))] at hE
  exact impE hE hPR

/-! ## 5. Bridging `Radix7Tape.initExtracted` to `PushRun (.num dX) (.var 0) .zero` + `AtRow` -/

private theorem inputCell_subst (x : Nat) (hx : 26 ≤ x) (s i w : Term) :
    (inputCell i w).subst x s = inputCell (i.subst x s) (w.subst x s) :=
  subst_slot x s 24 25 i w (by omega) (by omega) (by omega)

private theorem inputCell_safe (x : Nat) (s i w : Term) (h11 : 11 ∉ s.vars) :
    SafeSubst x s (inputCell i w) :=
  safeSubst_slot x s 24 25 i w h11

private theorem inputCell_not_free {u : Nat} (hu24 : u ≠ 24) (hu25 : u ≠ 25)
    {i w : Term} (hi : u ∉ i.vars) (hw : u ∉ w.vars) : u ∉ (inputCell i w).freeVars :=
  not_mem_freeVars_slot u 24 25 i w hu24 hu25 hi hw

private theorem inputCell_unique {Γ : List Form} {i w1 w2 : Term}
    (hi : 11 ∉ i.vars) (hw1 : 11 ∉ w1.vars) (hw2 : 11 ∉ w2.vars)
    (h1 : Prov Γ (inputCell i w1)) (h2 : Prov Γ (inputCell i w2)) : Prov Γ (.eq w1 w2) :=
  impE (ofDerives (TMLibPA.TraceBeta.stock_beta_functional (.var 24) (.var 25) i w1 w2
    (by simp [Term.vars]) (by simp [Term.vars]) hi hw1 hw2)) (andI h1 h2)

/-- Cleanly turns `Radix7Tape.initExtracted` into `∃ rV, PushRun dX v0 0 rV ∧ AtRow 0 qFETCH 0 (push7 dG rV)`. -/
theorem initExtracted_to_atRow {Γ : List Form} (rV : Nat) (hr40 : 40 ≤ rV) (hr800 : rV < 800)
    (hInit : Prov Γ initExtracted) :
    Prov Γ (.ex rV (.and (PushRun (.num dX) (.var 0) .zero (.var rV))
                         (AtRow .zero (.num qFETCH) .zero (push7 dG (.var rV))))) := by
  let Q := Form.ex rV (.and (PushRun (.num dX) (.var 0) .zero (.var rV))
                            (AtRow .zero (.num qFETCH) .zero (push7 dG (.var rV))))
  have hClosed : Prov [] (.imp initExtracted Q) := by
    refine impI ?_
    have hQ24 : ∀ u, 24 ≤ u → u ≤ 28 → u ∉ Q.freeVars := fun u hlo hhi =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]; omega) (by simp [Term.vars]) (by simp [Term.vars]; omega))
        (not_mem_freeVars_atRow (by omega) (by simp [Term.vars]) (by rw [term_vars_num]; simp) (by simp [Term.vars])
          (not_mem_push7 (by simp [Term.vars]; omega)))))
    refine exE2 24 25 (freshInCtx_cons (initExtracted_not_free (by omega)) (freshInCtx_nil _))
      (freshInCtx_cons (initExtracted_not_free (by omega)) (freshInCtx_nil _))
      (hQ24 24 (by omega) (by omega)) (hQ24 25 (by omega) (by omega)) assumeHead ?_
    let body := Form.and (inputCell .zero .zero)
      (.and (.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm)
        (.ex 27 (.and (inputCell (.var 0) (.var 27))
                      (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))))
    let Δ0 := [body, initExtracted]
    have hCell0 : Prov Δ0 (inputCell .zero .zero) := andEL assumeHead
    have hSteps : Prov Δ0 (.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm) := andEL (andER assumeHead)
    have hEnd : Prov Δ0 (.ex 27 (.and (inputCell (.var 0) (.var 27))
        (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))) := andER (andER assumeHead)
    -- Induction on `i` (`var 700`): `i ≤ v0 → ∀ 600, inputCell i v600 → PushRun dX i 0 v600`
    let P (i : Term) : Form := .imp (.le i (.var 0)) (.all 600 (.imp (inputCell i (.var 600)) (PushRun (.num dX) i .zero (.var 600))))
    have hPSub : ∀ i, (P (.var 700)).subst 700 i = P i := fun i => by
      simp only [P, Form.le, Form.subst, Term.subst, ↓reduceIte,
        show (0 : Nat) ≠ 700 by decide, show (600 : Nat) ≠ 700 by decide,
        inputCell_subst 700 (by decide), pushRun_subst _ _ _ _ 700 (Or.inl (by decide)), term_subst_num]
    have hPSafe : ∀ i, 11 ∉ i.vars → 600 ∉ i.vars → TermBelow 800 i → SafeSubst 700 i (P (.var 700)) := fun i hi11 hi600 hi800 => by
      refine ⟨trivial, ?_⟩
      simp only [SafeSubst]
      refine Or.inr ⟨hi600, inputCell_safe 700 i (.var 700) (.var 600) hi11,
        safe_of_boundIn_below (lo := 800) (hi := 906) (pushRun_boundIn _ _ _ _) hi800⟩
    have hStepLocal_nf : ∀ u, 40 ≤ u → u ∉ (Form.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm).freeVars := fun u hu => by
      have hall : (Form.bAll 26 (.var 0) (inputStepLocal (.var 26)).toForm).freeVars.all (fun v => decide (v < 40)) = true := by decide
      intro hm; have := of_decide_eq_true (List.all_eq_true.mp hall u hm); omega
    have hEnd_nf : ∀ u, 40 ≤ u → u ∉ (Form.ex 27 (.and (inputCell (.var 0) (.var 27))
        (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))).freeVars := fun u hu => by
      have hall : (Form.ex 27 (.and (inputCell (.var 0) (.var 27))
        (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩))).freeVars.all (fun v => decide (v < 40)) = true := by decide
      intro hm; have := of_decide_eq_true (List.all_eq_true.mp hall u hm); omega
    have hFrΔ0 : ∀ u, 40 ≤ u → FreshInCtx u Δ0 := fun u hu =>
      freshInCtx_cons (not_mem_freeVars_and (inputCell_not_free (by omega) (by omega) (by simp [Term.vars]) (by simp [Term.vars]))
        (not_mem_freeVars_and (hStepLocal_nf u hu) (hEnd_nf u hu)))
        (freshInCtx_cons (initExtracted_not_free (by omega)) (freshInCtx_nil _))
    have hInd : Prov Δ0 (.all 700 (P (.var 700))) := by
      refine indOn 700 (P (.var 700)) (hFrΔ0 700 (by omega)) ?_ ?_
      · rw [hPSub .zero]
        refine impI (allI 600 (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm) (hFrΔ0 600 (by omega))) (impI ?_))
        have hEq0 : Prov (inputCell .zero (.var 600) :: Form.le .zero (.var 0) :: Δ0) (.eq (.var 600) .zero) :=
          inputCell_unique (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) assumeHead (weakHead (weakHead hCell0))
        exact pushRun_congr (to900 (termBelow_num 800 dX)) (to900 tb0) (to900 tb0) (to900 tb0)
          (to900 (termBelow_num 800 dX)) (to900 tb0) (to900 tb0) (to900v 600) (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm hEq0)
          (pushRun_zero (termBelow_num 800 dX) tb0)
      · rw [hPSub (.succ (.var 700))]
        refine impI (allI 600 ?_ (impI ?_))
        · refine freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
            (freshInCtx_cons (not_mem_freeVars_imp (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
              (not_mem_freeVars_all (Or.inl rfl))) (hFrΔ0 600 (by omega)))
        · let ΔS := inputCell (.succ (.var 700)) (.var 600) :: Form.le (.succ (.var 700)) (.var 0) :: P (.var 700) :: Δ0
          have hLt0 : Prov ΔS (.lt (.var 700) (.var 0)) := ltOfSuccLe (weakHead assumeHead)
          have hLe0 : Prov ΔS (.le (.var 700) (.var 0)) := leOfLt hLt0
          -- Instantiate `∀ 26 < v0, inputStepLocal v26` at `v700`
          have hSafe26 : SafeSubst 26 (.var 700) (inputStepLocal (.var 26)).toForm := by
            apply safe_of_not_bound
            intro y hy hm
            simp only [Term.vars, List.mem_singleton] at hm; subst hm
            have hall : (boundVars (inputStepLocal (.var 26)).toForm).all (fun v => decide (v < 40)) = true := by decide
            have := of_decide_eq_true (List.all_eq_true.mp hall 700 hy); omega
          have hSt := bAllE 26 (.var 0) (.var 700) (inputStepLocal (.var 26)).toForm (by simp [Term.vars]) hSafe26
            (weakHead (weakHead (weakHead hSteps))) hLt0
          have hStEq : (inputStepLocal (.var 26)).toForm.subst 26 (.var 700) = (inputStepLocal (.var 700)).toForm := by
            unfold inputStepLocal TMLibPA.Trace3Seed.withSlot
            simp only [BeeperPA.PAControls.PosForm.toForm, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst,
              show (27 : Nat) ≠ 26 by decide, show (28 : Nat) ≠ 26 by decide, show (24 : Nat) ≠ 26 by decide, ↓reduceIte,
              subst_slot 26 (.var 700) 24 25 _ _ (by decide) (by decide) (by decide), push7_subst]
          rw [hStEq] at hSt
          -- Unpack `bEx 27 ... (bEx 28 ...)`
          have hFr27 : FreshInCtx 27 ΔS := by
            have hP27 : 27 ∉ (P (.var 700)).freeVars := not_mem_freeVars_imp (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
              (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (inputCell_not_free (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]))
                (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))
            have hB27 : 27 ∉ body.freeVars := by
              have hall : body.freeVars.all (fun v => decide (v ≠ 27)) = true := by decide
              intro hm; exact absurd (of_decide_eq_true (List.all_eq_true.mp hall 27 hm)) (by decide)
            exact freshInCtx_cons (inputCell_not_free (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
                (freshInCtx_cons hP27 (freshInCtx_cons hB27 (freshInCtx_cons (initExtracted_not_free (by decide)) (freshInCtx_nil _)))))
          have hFr28 : FreshInCtx 28 ΔS := by
            have hP28 : 28 ∉ (P (.var 700)).freeVars := not_mem_freeVars_imp (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
              (not_mem_freeVars_all (Or.inr (not_mem_freeVars_imp (inputCell_not_free (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]))
                (pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))
            have hB28 : 28 ∉ body.freeVars := by
              have hall : body.freeVars.all (fun v => decide (v ≠ 28)) = true := by decide
              intro hm; exact absurd (of_decide_eq_true (List.all_eq_true.mp hall 28 hm)) (by decide)
            exact freshInCtx_cons (inputCell_not_free (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm)
                (freshInCtx_cons hP28 (freshInCtx_cons hB28 (freshInCtx_cons (initExtracted_not_free (by decide)) (freshInCtx_nil _)))))
          have hG27 : 27 ∉ (PushRun (.num dX) (.succ (.var 700)) .zero (.var 600)).freeVars :=
            pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          have hG28 : 28 ∉ (PushRun (.num dX) (.succ (.var 700)) .zero (.var 600)).freeVars :=
            pushRun_not_free (by rw [term_vars_num]; simp) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
          refine exE 27 hFr27 hG27 hSt ?_
          let f27 := Form.and (.lt (.var 27) (.succ (.var 24)))
              (.and (inputCell (.var 700) (.var 27))
                (.bEx 28 (.succ (.var 24)) (.and (inputCell (.succ (.var 700)) (.var 28)) (.eq (.var 28) (push7 dX (.var 27))))))
          have hIn28 : Prov (f27 :: ΔS) (.bEx 28 (.succ (.var 24)) (.and (inputCell (.succ (.var 700)) (.var 28)) (.eq (.var 28) (push7 dX (.var 27))))) :=
            andER (andER assumeHead)
          have hFr28' : FreshInCtx 28 (f27 :: ΔS) :=
            freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm)
              (not_mem_freeVars_and (inputCell_not_free (by decide) (by decide) (by simp [Term.vars]) (by simp [Term.vars]))
                (not_mem_freeVars_bEx (Or.inl rfl)))) hFr28
          refine exE 28 hFr28' hG28 hIn28 ?_
          let f28 := Form.and (.lt (.var 28) (.succ (.var 24))) (.and (inputCell (.succ (.var 700)) (.var 28)) (.eq (.var 28) (push7 dX (.var 27))))
          let ΔSS := f28 :: f27 :: ΔS
          have hCellI : Prov ΔSS (inputCell (.var 700) (.var 27)) := andEL (andER (weakHead assumeHead))
          have hCellS : Prov ΔSS (inputCell (.succ (.var 700)) (.var 28)) := andEL (andER assumeHead)
          have hEq28 : Prov ΔSS (.eq (.var 28) (push7 dX (.var 27))) := andER (andER assumeHead)
          have hEq600 : Prov ΔSS (.eq (.var 600) (.var 28)) :=
            inputCell_unique (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
              (weakHead (weakHead assumeHead)) hCellS
          have hIHAll : Prov ΔSS (.all 600 (.imp (inputCell (.var 700) (.var 600)) (PushRun (.num dX) (.var 700) .zero (.var 600)))) :=
            impE (weakHead (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead hLe0))
          have hSafe600 : SafeSubst 600 (.var 27) (.imp (inputCell (.var 700) (.var 600)) (PushRun (.num dX) (.var 700) .zero (.var 600))) :=
            ⟨inputCell_safe 600 (.var 27) (.var 700) (.var 600) (by simp [Term.vars]),
             safe_of_boundIn_below (lo := 800) (hi := 906) (pushRun_boundIn _ _ _ _) (tbv 27)⟩
          have hIH27 := allE 600 (.var 27) _ hSafe600 hIHAll
          simp only [Form.subst, inputCell_subst 600 (by decide), pushRun_subst _ _ _ _ 600 (Or.inl (by decide)),
            term_subst_num, Term.subst, ↓reduceIte, show (700 : Nat) ≠ 600 by decide] at hIH27
          have hPR27 : Prov ΔSS (PushRun (.num dX) (.var 700) .zero (.var 27)) := impE hIH27 hCellI
          exact pushRun_congr (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900 (termBelow_push7 dX (tbv 27)))
            (to900 (termBelow_num 800 dX)) (to900 (termBelow_succ (tbv 700))) (to900 tb0) (to900v 600)
            (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm (eqTrans hEq600 hEq28))
            (pushRun_succ (termBelow_num 800 dX) (tbv 700) tb0 (tbv 27) hPR27)
    -- Instantiate `hInd` at `v0`!
    have hAtV0 := allE 700 (.var 0) (P (.var 700)) (hPSafe (.var 0) (by simp [Term.vars]) (by simp [Term.vars]) (tbv 0)) hInd
    rw [hPSub (.var 0)] at hAtV0
    have hAllV0 : Prov Δ0 (.all 600 (.imp (inputCell (.var 0) (.var 600)) (PushRun (.num dX) (.var 0) .zero (.var 600)))) :=
      impE hAtV0 (leRefl (.var 0))
    -- Unpack `hEnd`: `∃ 27, inputCell v0 v27 ∧ row 0 ⟨qFETCH, 0, 7 * v27⟩`
    have hFr27_0 : FreshInCtx 27 Δ0 := by
      have hB27 : 27 ∉ body.freeVars := by
        have hall : body.freeVars.all (fun v => decide (v ≠ 27)) = true := by decide
        intro hm; exact absurd (of_decide_eq_true (List.all_eq_true.mp hall 27 hm)) (by decide)
      exact freshInCtx_cons hB27 (freshInCtx_cons (initExtracted_not_free (by decide)) (freshInCtx_nil _))
    refine exE 27 hFr27_0 (hQ24 27 (by omega) (by omega)) hEnd ?_
    -- Alias `v27` to `rV` (`40 ≤ rV < 800`)!
    let fEnd := Form.and (inputCell (.var 0) (.var 27)) (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩)
    have hFrRV : FreshInCtx rV (fEnd :: Δ0) :=
      freshInCtx_cons (not_mem_freeVars_and (inputCell_not_free (by omega) (by omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (by
          have hall : (row .zero ⟨.num qFETCH, .zero, .mul radix (.var 27)⟩).freeVars.all (fun v => decide (v < 40)) = true := by decide
          intro hm; have := of_decide_eq_true (List.all_eq_true.mp hall rV hm); omega)) (hFrΔ0 rV hr40)
    refine exE rV hFrRV (not_mem_freeVars_ex_self rV _) (ex_eq_var rV (.var 27) (by simp [Term.vars]; omega)) ?_
    let ΔF := Form.eq (.var rV) (.var 27) :: fEnd :: Δ0
    have hSafe600 : SafeSubst 600 (.var 27) (.imp (inputCell (.var 0) (.var 600)) (PushRun (.num dX) (.var 0) .zero (.var 600))) :=
      ⟨inputCell_safe 600 (.var 27) (.var 0) (.var 600) (by simp [Term.vars]),
       safe_of_boundIn_below (lo := 800) (hi := 906) (pushRun_boundIn _ _ _ _) (tbv 27)⟩
    have hPR27 : Prov ΔF _ := allE 600 (.var 27) _ hSafe600 (weakHead (weakHead hAllV0))
    simp only [Form.subst, inputCell_subst 600 (by decide), pushRun_subst _ _ _ _ 600 (Or.inl (by decide)),
      term_subst_num, Term.subst, ↓reduceIte, show (0 : Nat) ≠ 600 by decide] at hPR27
    have hPRrV : Prov ΔF (PushRun (.num dX) (.var 0) .zero (.var rV)) :=
      pushRun_congr (to900 (termBelow_num 800 dX)) (to900v 0) (to900 tb0) (to900v 27)
        (to900 (termBelow_num 800 dX)) (to900v 0) (to900 tb0) (to900 (termBelow_var hr800))
        (eqRefl _) (eqRefl _) (eqRefl _) (eqSymm assumeHead) (impE hPR27 (andEL (weakHead assumeHead)))
    have hAt0 : Prov ΔF (AtRow .zero (.num qFETCH) .zero (.mul radix (.var 27))) :=
      andI (zeroLe (.var 1)) (andER (weakHead assumeHead))
    have hEqR : Prov ΔF (.eq (.mul radix (.var 27)) (push7 dG (.var rV))) :=
      eqTrans (eqSymm (zeroAdd (.mul radix (.var 27)))) (congrAdd (eqRefl .zero) (congrMulR radix (eqSymm assumeHead)))
    have hAtRV : Prov ΔF (AtRow .zero (.num qFETCH) .zero (push7 dG (.var rV))) :=
      atRow_congr (by simp [Term.vars]) (by simp [Term.vars]) (by rw [term_vars_num]; simp) (by rw [term_vars_num]; simp)
        (by simp [Term.vars]) (by simp [Term.vars])
        (by simp [radix, Term.vars, term_vars_num]) (not_mem_push7 (by simp [Term.vars]; omega))
        (eqRefl _) (eqRefl _) (eqRefl _) hEqR hAt0
    exact exI_self rV _ (andI hPRrV hAtRV)
  exact impE (ofDerives hClosed) hInit

end Stair28ToHardy.RadixOps2PA

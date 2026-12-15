import Stair28ToHardy.PlanCyclePA

/-!
# `TruncStreamCycle`, `splitTrailingZeros`, and `CandStepWorm` in PA

Provides the periodic truncated-stream relation `TruncStreamCycle(B0, cur, j, out)`,
trailing-zero decomposition `splitTrailingZeros`, and the canonical worm-step relation
`CandStepWorm(W, WNext)` shared between `GuardSimulationPA` and `WormBattlePA`.
-/
namespace Stair28ToHardy.CycleCandPA

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA Stair28ToHardy.WormOpsPA
open Stair28ToHardy.BattleOpsPA Stair28ToHardy.PlanCyclePA
set_option autoImplicit false

/-! ## 1. `TruncStreamCycle(B0, cur, j, out)` -/

/-- Periodic truncated stream on a nonempty word `B0` starting from nonempty suffix `cur`:
    - Clause 0: `cur = consT x xs ∧ j ≤ x ∧ out = consT j .zero`
    - Clause 1: `cur = consT x .zero ∧ j = (succ x) + j' ∧ TSC(B0, B0, j', rest) ∧ out = consT x rest`
    - Clause 2: `cur = consT x (consT y ys) ∧ j = (succ x) + j' ∧ TSC(B0, consT y ys, j', rest) ∧ out = consT x rest` -/
def tscBody : HornBody :=
  .or
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.pure (.and (.eq (.var hornV) (tup4 (.var hv0) (consT (.var hv1) (.var hv2)) (.var hv3) (consT (.var hv3) .zero)))
                   (.le (.var hv3) (.var hv1))))))))
    (.or
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.pure (.eq (.var hornV) (tup4 (.var hv0) (consT (.var hv1) .zero) (.add (.succ (.var hv1)) (.var hv2)) (consT (.var hv1) (.var hv3)))))
              (.req (tup4 (.var hv0) (.var hv0) (.var hv2) (.var hv3))))))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.pure (.eq (.var hornV) (tup4 (.var hv0) (consT (.var hv1) (consT (.var hv2) (.var hv3))) (.add (.succ (.var hv1)) (.var hv4)) (consT (.var hv1) (.var hv5)))))
              (.req (tup4 (.var hv0) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5)))))))))))

theorem tscBody_valid : tscBody.Valid [] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
   ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact valid_pure_and_qf
      (valid_pure_eq (vars_in_bound_var (Or.inl rfl))
        (vars_in_bound_tup4 (vars_in_bound_var (by decide))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
          (vars_in_bound_var (by decide))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) vars_in_bound_zero)))
      (valid_pure_le (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_tup4 (vars_in_bound_var (by decide))
        (vars_in_bound_consT (vars_in_bound_var (by decide)) vars_in_bound_zero)
        (vars_in_bound_add (vars_in_bound_succ (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide)))
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_tup4 (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))
      (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact valid_pure_eq (vars_in_bound_var (Or.inl rfl))
      (vars_in_bound_tup4 (vars_in_bound_var (by decide))
        (vars_in_bound_consT (vars_in_bound_var (by decide))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
        (vars_in_bound_add (vars_in_bound_succ (vars_in_bound_var (by decide))) (vars_in_bound_var (by decide)))
        (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
  · exact valid_req (vars_in_bound_tup4 (vars_in_bound_var (by decide))
      (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
      (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))

def TruncStreamCycle (B0 cur j out : Term) : Form :=
  hornDerivable tscBody (tup4 B0 cur j out)

theorem tsc_boundIn (B0 cur j out : Term) : AllBoundIn 800 906 (TruncStreamCycle B0 cur j out) :=
  hornDerivable_boundIn tscBody_valid (tup4 B0 cur j out)

theorem tsc_freeVars (B0 cur j out : Term) :
    ∀ z ∈ (TruncStreamCycle B0 cur j out).freeVars,
      z ∈ B0.vars ∨ z ∈ cur.vars ∨ z ∈ j.vars ∨ z ∈ out.vars := fun z hz => by
  have hm := hornDerivable_freeVars tscBody_valid (tup4 B0 cur j out) z hz
  rcases (pairT_vars B0 _ z).mp hm with h1 | h2
  · exact Or.inl h1
  · rcases (pairT_vars cur _ z).mp h2 with h2 | h3
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr ((pairT_vars j out z).mp h3))

theorem tsc_not_free {B0 cur j out : Term} {z : Nat}
    (h1 : z ∉ B0.vars) (h2 : z ∉ cur.vars) (h3 : z ∉ j.vars) (h4 : z ∉ out.vars) :
    z ∉ (TruncStreamCycle B0 cur j out).freeVars := fun hm => by
  rcases tsc_freeVars B0 cur j out z hm with h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h

theorem tsc_subst (B0 cur j out : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (TruncStreamCycle B0 cur j out).subst x s =
    TruncStreamCycle (B0.subst x s) (cur.subst x s) (j.subst x s) (out.subst x s) := by
  simpa only [TruncStreamCycle, tup4, tup3, pairT_subst] using
    hornDerivable_subst tscBody_valid (tup4 B0 cur j out) hx s

theorem tsc_eval_subst (t : Term) :
    (tscBody.eval (hornDerivable tscBody)).subst hornV t =
    .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq t (tup4 (.var hv0) (consT (.var hv1) (.var hv2)) (.var hv3) (consT (.var hv3) .zero)))
                (.le (.var hv3) (.var hv1)))))))
        (.or
          (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
            (.and (.eq t (tup4 (.var hv0) (consT (.var hv1) .zero) (.add (.succ (.var hv1)) (.var hv2)) (consT (.var hv1) (.var hv3))))
                  (TruncStreamCycle (.var hv0) (.var hv0) (.var hv2) (.var hv3)))))))
          (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
            (.and (.eq t (tup4 (.var hv0) (consT (.var hv1) (consT (.var hv2) (.var hv3))) (.add (.succ (.var hv1)) (.var hv4)) (consT (.var hv1) (.var hv5))))
                  (TruncStreamCycle (.var hv0) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5)))))))))) := by
  change (Form.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.eq (.var hornV) (tup4 (.var hv0) (consT (.var hv1) (.var hv2)) (.var hv3) (consT (.var hv3) .zero)))
            (.le (.var hv3) (.var hv1)))))))
    (.or
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.eq (.var hornV) (tup4 (.var hv0) (consT (.var hv1) .zero) (.add (.succ (.var hv1)) (.var hv2)) (consT (.var hv1) (.var hv3))))
              (TruncStreamCycle (.var hv0) (.var hv0) (.var hv2) (.var hv3)))))))
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
        (.and (.eq (.var hornV) (tup4 (.var hv0) (consT (.var hv1) (consT (.var hv2) (.var hv3))) (.add (.succ (.var hv1)) (.var hv4)) (consT (.var hv1) (.var hv5))))
              (TruncStreamCycle (.var hv0) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5))))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.le, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide,
    show hv3 ≠ hornV by decide, show hv4 ≠ hornV by decide, show hv5 ≠ hornV by decide, ↓reduceIte,
    tup4, pairT_subst, consT_subst, tsc_subst _ _ _ _ hornV (Or.inl (by decide)), Term.subst]

theorem tsc_congr {Γ : List Form} {b1 c1 j1 o1 b2 c2 j2 o2 : Term}
    (hb1 : TermOutside 900 906 b1) (hc1 : TermOutside 900 906 c1) (hj1 : TermOutside 900 906 j1) (ho1 : TermOutside 900 906 o1)
    (hb2 : TermOutside 900 906 b2) (hc2 : TermOutside 900 906 c2) (hj2 : TermOutside 900 906 j2) (ho2 : TermOutside 900 906 o2)
    (eb : Prov Γ (.eq b1 b2)) (ec : Prov Γ (.eq c1 c2)) (ej : Prov Γ (.eq j1 j2)) (eo : Prov Γ (.eq o1 o2))
    (h : Prov Γ (TruncStreamCycle b1 c1 j1 o1)) : Prov Γ (TruncStreamCycle b2 c2 j2 o2) :=
  hornDerivable_congr_any tscBody_valid
    (termOutside_tup4 hb1 hc1 hj1 ho1) (termOutside_tup4 hb2 hc2 hj2 ho2)
    (tup4_congr eb ec ej eo) h

theorem tsc_le {Γ : List Form} {B0 x xs j : Term}
    (hB : TermBelow 800 B0) (hx : TermBelow 800 x) (hxs : TermBelow 800 xs) (hj : TermBelow 800 j)
    (hle : Prov Γ (.le j x)) :
    Prov Γ (TruncStreamCycle B0 (consT x xs) j (consT j .zero)) := by
  refine horn_intro tscBody_valid
    (termBelow_tup4 hB (termBelow_consT hx hxs) hj (termBelow_consT hj tb0)) ?_
  rw [tsc_eval_subst]
  refine orIL ?_
  refine exI_below hv0 B0 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _))))) hB ?_
  simp only [Form.ex, Form.and, Form.le, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide,
    show hv3 ≠ hv0 by decide, ↓reduceIte, tup4, pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 hv0 B0 (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv0 B0 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free xs hv0 B0 (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free j hv0 B0 (termBelow_not_mem hj (by omega))]
  refine exI_below hv1 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _)))) hx ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 hv1 x (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv1 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free xs hv1 x (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free j hv1 x (termBelow_not_mem hj (by omega))]
  refine exI_below hv2 xs _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _))) hxs ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte, pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 hv2 xs (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv2 xs (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free xs hv2 xs (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free j hv2 xs (termBelow_not_mem hj (by omega))]
  refine exI_below hv3 j _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _)) hj ?_
  simp only [Form.subst, ↓reduceIte, pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free B0 hv3 j (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv3 j (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free xs hv3 j (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free j hv3 j (termBelow_not_mem hj (by omega))]
  exact andI (eqRefl _) hle

theorem tsc_gt_single {Γ : List Form} {B0 x j' rest : Term}
    (hB : TermBelow 800 B0) (hx : TermBelow 800 x) (hj' : TermBelow 800 j') (hr : TermBelow 800 rest)
    (h : Prov Γ (TruncStreamCycle B0 B0 j' rest)) :
    Prov Γ (TruncStreamCycle B0 (consT x .zero) (.add (.succ x) j') (consT x rest)) := by
  refine horn_intro tscBody_valid
    (termBelow_tup4 hB (termBelow_consT hx tb0) (termBelow_add (termBelow_succ hx) hj') (termBelow_consT hx hr)) ?_
  rw [tsc_eval_subst]
  refine orIR (orIL ?_)
  refine exI_below hv0 B0 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (tsc_boundIn _ _ _ _))))) hB ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide,
    show hv3 ≠ hv0 by decide, ↓reduceIte, tup4, pairT_subst, consT_subst,
    tsc_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv0 B0 (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv0 B0 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free j' hv0 B0 (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv0 B0 (termBelow_not_mem hr (by omega))]
  refine exI_below hv1 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (tsc_boundIn _ _ _ _)))) hx ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    pairT_subst, consT_subst, tsc_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv1 x (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv1 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free j' hv1 x (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv1 x (termBelow_not_mem hr (by omega))]
  refine exI_below hv2 j' _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (tsc_boundIn _ _ _ _))) hj' ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
    pairT_subst, consT_subst, tsc_subst _ _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv2 j' (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv2 j' (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free j' hv2 j' (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv2 j' (termBelow_not_mem hr (by omega))]
  refine exI_below hv3 rest _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (tsc_boundIn _ _ _ _)) hr ?_
  simp only [Form.subst, ↓reduceIte, pairT_subst, consT_subst,
    tsc_subst _ _ _ _ hv3 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv3 rest (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv3 rest (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free j' hv3 rest (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv3 rest (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) h

theorem tsc_gt_cons {Γ : List Form} {B0 x y ys j' rest : Term}
    (hB : TermBelow 800 B0) (hx : TermBelow 800 x) (hy : TermBelow 800 y) (hys : TermBelow 800 ys)
    (hj' : TermBelow 800 j') (hr : TermBelow 800 rest)
    (h : Prov Γ (TruncStreamCycle B0 (consT y ys) j' rest)) :
    Prov Γ (TruncStreamCycle B0 (consT x (consT y ys)) (.add (.succ x) j') (consT x rest)) := by
  refine horn_intro tscBody_valid
    (termBelow_tup4 hB (termBelow_consT hx (termBelow_consT hy hys)) (termBelow_add (termBelow_succ hx) hj') (termBelow_consT hx hr)) ?_
  rw [tsc_eval_subst]
  refine orIR (orIR ?_)
  have hB0 : ∀ a b c d e f, AllBoundIn 800 906
      (.and (.eq (tup4 B0 (consT x (consT y ys)) (.add (.succ x) j') (consT x rest))
                 (tup4 a (consT b (consT c d)) (.add (.succ b) e) (consT b f)))
            (TruncStreamCycle a (consT c d) e f)) := fun _ _ _ _ _ _ =>
    allBoundIn_and (allBoundIn_eq _ _ _ _) (tsc_boundIn _ _ _ _)
  refine exI_below hv0 B0 _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)))))) hB ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide,
    show hv3 ≠ hv0 by decide, show hv4 ≠ hv0 by decide, show hv5 ≠ hv0 by decide, ↓reduceIte,
    tup4, pairT_subst, consT_subst, tsc_subst _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv0 B0 (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv0 B0 (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv0 B0 (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free ys hv0 B0 (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free j' hv0 B0 (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv0 B0 (termBelow_not_mem hr (by omega))]
  refine exI_below hv1 x _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _))))) hx ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, show hv4 ≠ hv1 by decide,
    show hv5 ≠ hv1 by decide, ↓reduceIte, pairT_subst, consT_subst, tsc_subst _ _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv1 x (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv1 x (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv1 x (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free ys hv1 x (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free j' hv1 x (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv1 x (termBelow_not_mem hr (by omega))]
  refine exI_below hv2 y _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)))) hy ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, show hv4 ≠ hv2 by decide, show hv5 ≠ hv2 by decide, ↓reduceIte,
    pairT_subst, consT_subst, tsc_subst _ _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv2 y (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv2 y (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv2 y (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free ys hv2 y (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free j' hv2 y (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv2 y (termBelow_not_mem hr (by omega))]
  refine exI_below hv3 ys _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _))) hys ?_
  simp only [Form.subst, show hv4 ≠ hv3 by decide, show hv5 ≠ hv3 by decide, ↓reduceIte,
    pairT_subst, consT_subst, tsc_subst _ _ _ _ hv3 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv3 ys (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv3 ys (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv3 ys (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free ys hv3 ys (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free j' hv3 ys (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv3 ys (termBelow_not_mem hr (by omega))]
  refine exI_below hv4 j' _ (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)) hj' ?_
  simp only [Form.subst, show hv5 ≠ hv4 by decide, ↓reduceIte,
    pairT_subst, consT_subst, tsc_subst _ _ _ _ hv4 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv4 j' (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv4 j' (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv4 j' (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free ys hv4 j' (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free j' hv4 j' (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv4 j' (termBelow_not_mem hr (by omega))]
  refine exI_below hv5 rest _ (hB0 _ _ _ _ _ _) hr ?_
  simp only [Form.subst, ↓reduceIte, pairT_subst, consT_subst, tsc_subst _ _ _ _ hv5 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free B0 hv5 rest (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free x hv5 rest (termBelow_not_mem hx (by omega)),
    term_subst_of_not_free y hv5 rest (termBelow_not_mem hy (by omega)),
    term_subst_of_not_free ys hv5 rest (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free j' hv5 rest (termBelow_not_mem hj' (by omega)),
    term_subst_of_not_free rest hv5 rest (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) h

/-- Helper: `x < (succ x) + j'`, hence `¬ ((succ x) + j' ≤ x)`. -/
theorem lt_add_succ_left {Γ : List Form} (x j' : Term) :
    Prov Γ (.lt x (.add (.succ x) j')) :=
  ltLeTransCtx (ltSuccSelf x) (leftLeAdd (.succ x) j')

/-- Helper: `j' < (succ x) + j'`. -/
theorem lt_add_succ_right {Γ : List Form} (x j' : Term) :
    Prov Γ (.lt j' (.add (.succ x) j')) := by
  have h1 : Prov Γ (.lt j' (.succ (.add x j'))) :=
    leLtTransCtx (rightLeAdd x j') (ltSuccSelf (.add x j'))
  exact ltRwR j' (eqSymm (succAdd x j')) h1

/-- Elimination of `TruncStreamCycle` when `cur = 0`: impossible. -/
theorem tsc_elim_nil {Γ : List Form} {B0 j out : Term}
    (hB : TermBelow 800 B0) (hj : TermBelow 800 j) (ho : TermBelow 800 out)
    (h : Prov Γ (TruncStreamCycle B0 .zero j out)) : Prov Γ .bot := by
  have hClosed : Prov [] (.imp (TruncStreamCycle B0 .zero j out) .bot) := by
    refine impI ?_
    have he := horn_elim tscBody_valid (termBelow_tup4 hB tb0 hj ho)
      (assumeHead (Γ := []) (p := TruncStreamCycle B0 .zero j out))
    rw [tsc_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (TruncStreamCycle B0 .zero j out).freeVars := fun z hz =>
      tsc_not_free (termBelow_not_mem hB hz) (by simp [Term.vars]) (termBelow_not_mem hj hz) (termBelow_not_mem ho hz)
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)) (freshInCtx_nil _)))
        (by decide) (by decide) (by decide) (by decide) assumeHead ?_
      exact negE (cons_ne_zero (.var hv1) (.var hv2)) (eqSymm (andEL (andER (tup4_inj (andEL (assumeHead : Prov [_, _, _] _))))))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self hv0 _) (not_mem_freeVars_ex_self hv0 _)) (freshInCtx_cons (hNF hv0 (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))) (freshInCtx_cons (hNF hv1 (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))) (freshInCtx_cons (hNF hv2 (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))))))) (freshInCtx_cons (hNF hv3 (by omega)) (freshInCtx_nil _))))
        (by decide) (by decide) (by decide) (by decide) assumeHead ?_
      exact negE (cons_ne_zero (.var hv1) .zero) (eqSymm (andEL (andER (tup4_inj (andEL (assumeHead : Prov [_, _, _, _] _))))))
    · have hC1NF : ∀ z, hv4 ≤ z → z ≤ hv5 → z ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq (tup4 B0 .zero j out) (tup4 (.var hv0) (consT (.var hv1) .zero) (.add (.succ (.var hv1)) (.var hv2)) (consT (.var hv1) (.var hv3))))
                (TruncStreamCycle (.var hv0) (.var hv0) (.var hv2) (.var hv3))))))).freeVars := fun z hlo hhi =>
        not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup4_vars (termBelow_not_mem hB (by omega)) (by simp [Term.vars]) (termBelow_not_mem hj (by omega)) (termBelow_not_mem ho (by omega)))
            (not_mem_tup4_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
              (by intro hm; simp [Term.vars] at hm; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
      refine exE5 hv0 hv1 hv2 hv3 hv4
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self hv0 _) (not_mem_freeVars_ex_self hv0 _)) (freshInCtx_cons (hNF hv0 (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))) (freshInCtx_cons (hNF hv1 (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))) (freshInCtx_cons (hNF hv2 (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))))))) (freshInCtx_cons (hNF hv3 (by omega)) (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))) (freshInCtx_cons (not_mem_freeVars_or (hC1NF hv4 (by omega) (by omega)) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _)))))))))) (freshInCtx_cons (hNF hv4 (by omega)) (freshInCtx_nil _))))
        (by decide) (by decide) (by decide) (by decide) (by decide) assumeHead ?_
      refine exE hv5
        (freshInCtx_cons (not_mem_freeVars_ex_self hv5 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _)))))))))))
            (freshInCtx_cons (not_mem_freeVars_or (hC1NF hv5 (by omega) (by omega))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _))))))))))))
              (freshInCtx_cons (hNF hv5 (by omega)) (freshInCtx_nil _)))))
        (by decide) assumeHead ?_
      exact negE (cons_ne_zero (.var hv1) (consT (.var hv2) (.var hv3)))
        (eqSymm (andEL (andER (tup4_inj (andEL (assumeHead : Prov [_, _, _, _, _] _))))))
  exact impE (ofDerives hClosed) h

/-- Unified elimination of `TruncStreamCycle B0 cur j out` on `cur = consT x xs`:
    produces 3 clean disjuncts corresponding to the 3 clauses! -/
theorem tsc_elim_cons {Γ : List Form} (jV rV : Nat) {B0 x xs j out : Term}
    (hjV : jV < 800) (hrV : rV < 800) (hne : jV ≠ rV)
    (hB : TermBelow 800 B0) (hx : TermBelow 800 x) (hxs : TermBelow 800 xs)
    (hj : TermBelow 800 j) (ho : TermBelow 800 out)
    (hj_nf : jV ∉ B0.vars ∧ jV ∉ x.vars ∧ jV ∉ xs.vars ∧ jV ∉ j.vars ∧ jV ∉ out.vars)
    (hr_nf : rV ∉ B0.vars ∧ rV ∉ x.vars ∧ rV ∉ xs.vars ∧ rV ∉ j.vars ∧ rV ∉ out.vars)
    (h : Prov Γ (TruncStreamCycle B0 (consT x xs) j out)) :
    Prov Γ (.or
      (.and (.le j x) (.eq out (consT j .zero)))
      (.or
        (.and (.eq xs .zero) (.ex jV (.ex rV
          (.and (.and (.eq j (.add (.succ x) (.var jV))) (.eq out (consT x (.var rV))))
                (TruncStreamCycle B0 B0 (.var jV) (.var rV))))))
        (.and (.neg (.eq xs .zero)) (.ex jV (.ex rV
          (.and (.and (.eq j (.add (.succ x) (.var jV))) (.eq out (consT x (.var rV))))
                (TruncStreamCycle B0 xs (.var jV) (.var rV)))))))) := by
  let Q0 := Form.and (.le j x) (.eq out (consT j .zero))
  let Q1 := Form.and (.eq xs .zero) (.ex jV (.ex rV
    (.and (.and (.eq j (.add (.succ x) (.var jV))) (.eq out (consT x (.var rV))))
          (TruncStreamCycle B0 B0 (.var jV) (.var rV)))))
  let Q2 := Form.and (.neg (.eq xs .zero)) (.ex jV (.ex rV
    (.and (.and (.eq j (.add (.succ x) (.var jV))) (.eq out (consT x (.var rV))))
          (TruncStreamCycle B0 xs (.var jV) (.var rV)))))
  let Q := Form.or Q0 (.or Q1 Q2)
  have hClosed : Prov [] (.imp (TruncStreamCycle B0 (consT x xs) j out) Q) := by
    refine impI ?_
    have he := horn_elim tscBody_valid (termBelow_tup4 hB (termBelow_consT hx hxs) hj ho)
      (assumeHead (Γ := []) (p := TruncStreamCycle B0 (consT x xs) j out))
    rw [tsc_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (TruncStreamCycle B0 (consT x xs) j out).freeVars ∧ z ∉ Q.freeVars := fun z hz => by
      refine ⟨tsc_not_free (termBelow_not_mem hB hz) (not_mem_consT (termBelow_not_mem hx hz) (termBelow_not_mem hxs hz))
          (termBelow_not_mem hj hz) (termBelow_not_mem ho hz), ?_⟩
      refine not_mem_freeVars_or
        (not_mem_freeVars_and
          (by intro hm; rcases List.mem_append.mp hm with hm | hm; exact termBelow_not_mem hj hz hm; exact termBelow_not_mem hx hz (by simpa [Term.vars] using hm))
          (not_mem_freeVars_eq_pair (termBelow_not_mem ho hz) (not_mem_consT (termBelow_not_mem hj hz) (by simp [Term.vars]))))
        (not_mem_freeVars_or
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (termBelow_not_mem hxs hz) (by simp [Term.vars]))
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (not_mem_freeVars_and
                (not_mem_freeVars_eq_pair (termBelow_not_mem hj hz) (by intro hm; rcases List.mem_append.mp hm with hm | hm; exact termBelow_not_mem hx hz (by simpa [Term.vars] using hm); simp [Term.vars] at hm; omega))
                (not_mem_freeVars_eq_pair (termBelow_not_mem ho hz) (not_mem_consT (termBelow_not_mem hx hz) (by simp [Term.vars]; omega))))
              (tsc_not_free (termBelow_not_mem hB hz) (termBelow_not_mem hB hz) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))
          (not_mem_freeVars_and (by intro hm; simp only [Form.freeVars, List.mem_append] at hm; rcases hm with hm | hm; exact termBelow_not_mem hxs hz hm; simp [Term.vars] at hm)
            (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
              (not_mem_freeVars_and
                (not_mem_freeVars_eq_pair (termBelow_not_mem hj hz) (by intro hm; rcases List.mem_append.mp hm with hm | hm; exact termBelow_not_mem hx hz (by simpa [Term.vars] using hm); simp [Term.vars] at hm; omega))
                (not_mem_freeVars_eq_pair (termBelow_not_mem ho hz) (not_mem_consT (termBelow_not_mem hx hz) (by simp [Term.vars]; omega))))
              (tsc_not_free (termBelow_not_mem hB hz) (termBelow_not_mem hxs hz) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))))))
    have hC1NF : ∀ z, hv4 ≤ z → z ≤ hv5 → z ∉ (Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.eq (tup4 B0 (consT x xs) j out) (tup4 (.var hv0) (consT (.var hv1) .zero) (.add (.succ (.var hv1)) (.var hv2)) (consT (.var hv1) (.var hv3))))
              (TruncStreamCycle (.var hv0) (.var hv0) (.var hv2) (.var hv3))))))).freeVars := fun z hlo hhi =>
      not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
        (not_mem_freeVars_eq_pair (not_mem_tup4_vars (termBelow_not_mem hB (by omega)) (not_mem_consT (termBelow_not_mem hx (by omega)) (termBelow_not_mem hxs (by omega))) (termBelow_not_mem hj (by omega)) (termBelow_not_mem ho (by omega)))
          (not_mem_tup4_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
            (by intro hm; simp [Term.vars] at hm; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
        (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
    let ex1 := Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.eq (tup4 B0 (consT x xs) j out) (tup4 (.var hv0) (consT (.var hv1) .zero) (.add (.succ (.var hv1)) (.var hv2)) (consT (.var hv1) (.var hv3))))
            (TruncStreamCycle (.var hv0) (.var hv0) (.var hv2) (.var hv3))))))
    let ex2 := Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.eq (tup4 B0 (consT x xs) j out) (tup4 (.var hv0) (consT (.var hv1) (consT (.var hv2) (.var hv3))) (.add (.succ (.var hv1)) (.var hv4)) (consT (.var hv1) (.var hv5))))
            (TruncStreamCycle (.var hv0) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5))))))))
    refine orE he ?_ (orE assumeHead ?_ ?_)
    · -- Clause 0
      refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 assumeHead ?_
      let b0 := Form.and (.eq (tup4 B0 (consT x xs) j out) (tup4 (.var hv0) (consT (.var hv1) (.var hv2)) (.var hv3) (consT (.var hv3) .zero))) (.le (.var hv3) (.var hv1))
      let Δ0 := [b0, .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 b0))), TruncStreamCycle B0 (consT x xs) j out]
      have hB0 : Prov Δ0 b0 := assumeHead
      have hi : Prov Δ0 _ := tup4_inj (andEL hB0)
      have hxEq : Prov Δ0 (.eq x (.var hv1)) := andEL (cons_inj (andEL (andER hi)))
      have hjEq : Prov Δ0 (.eq j (.var hv3)) := andEL (andER (andER hi))
      have hoEq : Prov Δ0 (.eq out (consT (.var hv3) .zero)) := andER (andER (andER hi))
      have hle : Prov Δ0 (.le j x) := leRwR j (eqSymm hxEq) (leRwL (.var hv1) (eqSymm hjEq) (andER hB0))
      exact orIL (andI hle (eqTrans hoEq (cons_congr (eqSymm hjEq) (eqRefl .zero))))
    · -- Clause 1
      refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self hv0 _) (not_mem_freeVars_ex_self hv0 _)) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _))))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 assumeHead ?_
      let b1 := Form.and (.eq (tup4 B0 (consT x xs) j out) (tup4 (.var hv0) (consT (.var hv1) .zero) (.add (.succ (.var hv1)) (.var hv2)) (consT (.var hv1) (.var hv3))))
        (TruncStreamCycle (.var hv0) (.var hv0) (.var hv2) (.var hv3))
      let Δ1 := [b1, ex1, .or ex1 ex2, TruncStreamCycle B0 (consT x xs) j out]
      have hU : ∀ u, u < 800 → (u ∉ B0.vars ∧ u ∉ x.vars ∧ u ∉ xs.vars ∧ u ∉ j.vars ∧ u ∉ out.vars) → FreshInCtx u Δ1 := fun u hu hnf => by
        have hb1 : u ∉ b1.freeVars := not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup4_vars hnf.1 (not_mem_consT hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2)
            (not_mem_tup4_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
              (by intro hm; simp [Term.vars] at hm; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        have hex1 : u ∉ ex1.freeVars := not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb1)))))))
        have hex2 : u ∉ ex2.freeVars := not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup4_vars hnf.1 (not_mem_consT hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2)
            (not_mem_tup4_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (by intro hm; simp [Term.vars] at hm; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (tsc_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))))))
        exact freshInCtx_cons hb1 (freshInCtx_cons hex1 (freshInCtx_cons (not_mem_freeVars_or hex1 hex2)
          (freshInCtx_cons (tsc_not_free hnf.1 (not_mem_consT hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2) (freshInCtx_nil _))))
      have hQNF : ∀ u, u < 800 → (u ∉ B0.vars ∧ u ∉ x.vars ∧ u ∉ xs.vars ∧ u ∉ j.vars ∧ u ∉ out.vars) → (u = jV ∨ u = rV) → u ∉ Q.freeVars := fun u hu hnf hmem => by
        refine not_mem_freeVars_or
          (not_mem_freeVars_and (by intro hm; rcases List.mem_append.mp hm with hm | hm; exact hnf.2.2.2.1 hm; exact hnf.2.1 (by simpa [Term.vars] using hm))
            (not_mem_freeVars_eq_pair hnf.2.2.2.2 (not_mem_consT hnf.2.2.2.1 (by simp [Term.vars]))))
          (not_mem_freeVars_or
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair hnf.2.2.1 (by simp [Term.vars]))
              (by rcases hmem with rfl | rfl; exact not_mem_freeVars_ex_self u _; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self u _))))
            (not_mem_freeVars_and (by intro hm; simp only [Form.freeVars, List.mem_append] at hm; rcases hm with hm | hm; exact hnf.2.2.1 hm; simp [Term.vars] at hm)
              (by rcases hmem with rfl | rfl; exact not_mem_freeVars_ex_self u _; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self u _)))))
      refine exE jV (hU jV hjV hj_nf) (hQNF jV hjV hj_nf (Or.inl rfl)) (ex_eq_var jV (.var hv2) (by simp [Term.vars]; omega)) ?_
      refine exE rV (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hU rV hrV hr_nf))
        (hQNF rV hrV hr_nf (Or.inr rfl)) (ex_eq_var rV (.var hv3) (by simp [Term.vars]; omega)) ?_
      let Δc := Form.eq (.var rV) (.var hv3) :: Form.eq (.var jV) (.var hv2) :: Δ1
      have hrEq : Prov Δc (.eq (.var rV) (.var hv3)) := assumeHead
      have hjvEq : Prov Δc (.eq (.var jV) (.var hv2)) := weakHead assumeHead
      have hB1 : Prov Δc b1 := weakHead (weakHead assumeHead)
      have hi : Prov Δc _ := tup4_inj (andEL hB1)
      have hBEq : Prov Δc (.eq (.var hv0) B0) := eqSymm (andEL hi)
      have hci : Prov Δc _ := cons_inj (andEL (andER hi))
      have hxEq : Prov Δc (.eq (.var hv1) x) := eqSymm (andEL hci)
      have hxsEq : Prov Δc (.eq xs .zero) := andER hci
      have hjEq : Prov Δc (.eq j (.add (.succ x) (.var jV))) :=
        eqTrans (andEL (andER (andER hi))) (congrAdd (congrSucc hxEq) (eqSymm hjvEq))
      have hoEq : Prov Δc (.eq out (consT x (.var rV))) :=
        eqTrans (andER (andER (andER hi))) (cons_congr hxEq (eqSymm hrEq))
      have hT : Prov Δc (TruncStreamCycle B0 B0 (.var jV) (.var rV)) :=
        tsc_congr (to900v hv0) (to900v hv0) (to900v hv2) (to900v hv3)
          (to900 hB) (to900 hB) (to900v jV (by omega)) (to900v rV (by omega))
          hBEq hBEq (eqSymm hjvEq) (eqSymm hrEq) (andER hB1)
      exact orIR (orIL (andI hxsEq (exI_self jV _ (exI_self rV _ (andI (andI hjEq hoEq) hT)))))
    · -- Clause 2
      refine exE5 hv0 hv1 hv2 hv3 hv4
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex_self hv0 _) (not_mem_freeVars_ex_self hv0 _)) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _)))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (not_mem_freeVars_or (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _)))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _))))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))) (freshInCtx_cons (not_mem_freeVars_or (hC1NF hv4 (by omega) (by omega)) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _)))))))))) (freshInCtx_cons (hNF hv4 (by omega)).1 (freshInCtx_nil _))))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 (hNF hv4 (by omega)).2 assumeHead ?_
      refine exE hv5
        (freshInCtx_cons (not_mem_freeVars_ex_self hv5 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _)))))))))))
            (freshInCtx_cons (not_mem_freeVars_or (hC1NF hv5 (by omega) (by omega))
              (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _))))))))))))
              (freshInCtx_cons (hNF hv5 (by omega)).1 (freshInCtx_nil _)))))
        (hNF hv5 (by omega)).2 assumeHead ?_
      let b2 := Form.and (.eq (tup4 B0 (consT x xs) j out) (tup4 (.var hv0) (consT (.var hv1) (consT (.var hv2) (.var hv3))) (.add (.succ (.var hv1)) (.var hv4)) (consT (.var hv1) (.var hv5))))
        (TruncStreamCycle (.var hv0) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5))
      let Δ2 := [b2, .ex hv5 b2, ex2, .or ex1 ex2, TruncStreamCycle B0 (consT x xs) j out]
      have hU2 : ∀ u, u < 800 → (u ∉ B0.vars ∧ u ∉ x.vars ∧ u ∉ xs.vars ∧ u ∉ j.vars ∧ u ∉ out.vars) → FreshInCtx u Δ2 := fun u hu hnf => by
        have hb2 : u ∉ b2.freeVars := not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup4_vars hnf.1 (not_mem_consT hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2)
            (not_mem_tup4_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (by intro hm; simp [Term.vars] at hm; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (tsc_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        have hex1 : u ∉ ex1.freeVars := not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (not_mem_tup4_vars hnf.1 (not_mem_consT hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2)
            (not_mem_tup4_vars (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
              (by intro hm; simp [Term.vars] at hm; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
          (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))))))
        have hex2 : u ∉ ex2.freeVars := not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb2)))))))))))
        exact freshInCtx_cons hb2 (freshInCtx_cons (not_mem_freeVars_ex (Or.inr hb2)) (freshInCtx_cons hex2
          (freshInCtx_cons (not_mem_freeVars_or hex1 hex2)
            (freshInCtx_cons (tsc_not_free hnf.1 (not_mem_consT hnf.2.1 hnf.2.2.1) hnf.2.2.2.1 hnf.2.2.2.2) (freshInCtx_nil _)))))
      have hQNF2 : ∀ u, u < 800 → (u ∉ B0.vars ∧ u ∉ x.vars ∧ u ∉ xs.vars ∧ u ∉ j.vars ∧ u ∉ out.vars) → (u = jV ∨ u = rV) → u ∉ Q.freeVars := fun u hu hnf hmem => by
        refine not_mem_freeVars_or
          (not_mem_freeVars_and (by intro hm; rcases List.mem_append.mp hm with hm | hm; exact hnf.2.2.2.1 hm; exact hnf.2.1 (by simpa [Term.vars] using hm))
            (not_mem_freeVars_eq_pair hnf.2.2.2.2 (not_mem_consT hnf.2.2.2.1 (by simp [Term.vars]))))
          (not_mem_freeVars_or
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair hnf.2.2.1 (by simp [Term.vars]))
              (by rcases hmem with rfl | rfl; exact not_mem_freeVars_ex_self u _; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self u _))))
            (not_mem_freeVars_and (by intro hm; simp only [Form.freeVars, List.mem_append] at hm; rcases hm with hm | hm; exact hnf.2.2.1 hm; simp [Term.vars] at hm)
              (by rcases hmem with rfl | rfl; exact not_mem_freeVars_ex_self u _; exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self u _)))))
      refine exE jV (hU2 jV hjV hj_nf) (hQNF2 jV hjV hj_nf (Or.inl rfl)) (ex_eq_var jV (.var hv4) (by simp [Term.vars]; omega)) ?_
      refine exE rV (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hU2 rV hrV hr_nf))
        (hQNF2 rV hrV hr_nf (Or.inr rfl)) (ex_eq_var rV (.var hv5) (by simp [Term.vars]; omega)) ?_
      let Δc := Form.eq (.var rV) (.var hv5) :: Form.eq (.var jV) (.var hv4) :: Δ2
      have hrEq : Prov Δc (.eq (.var rV) (.var hv5)) := assumeHead
      have hjvEq : Prov Δc (.eq (.var jV) (.var hv4)) := weakHead assumeHead
      have hB2 : Prov Δc b2 := weakHead (weakHead assumeHead)
      have hi : Prov Δc _ := tup4_inj (andEL hB2)
      have hBEq : Prov Δc (.eq (.var hv0) B0) := eqSymm (andEL hi)
      have hci : Prov Δc _ := cons_inj (andEL (andER hi))
      have hxEq : Prov Δc (.eq (.var hv1) x) := eqSymm (andEL hci)
      have hxsEq : Prov Δc (.eq (consT (.var hv2) (.var hv3)) xs) := eqSymm (andER hci)
      have hxsNe : Prov Δc (.neg (.eq xs .zero)) :=
        negI (negE (cons_ne_zero (.var hv2) (.var hv3)) (eqTrans (weakHead hxsEq) assumeHead))
      have hjEq : Prov Δc (.eq j (.add (.succ x) (.var jV))) :=
        eqTrans (andEL (andER (andER hi))) (congrAdd (congrSucc hxEq) (eqSymm hjvEq))
      have hoEq : Prov Δc (.eq out (consT x (.var rV))) :=
        eqTrans (andER (andER (andER hi))) (cons_congr hxEq (eqSymm hrEq))
      have hT : Prov Δc (TruncStreamCycle B0 xs (.var jV) (.var rV)) :=
        tsc_congr (to900v hv0) (termOutside_consT (to900v hv2) (to900v hv3)) (to900v hv4) (to900v hv5)
          (to900 hB) (to900 hxs) (to900v jV (by omega)) (to900v rV (by omega))
          hBEq hxsEq (eqSymm hjvEq) (eqSymm hrEq) (andER hB2)
      exact orIR (orIR (andI hxsNe (exI_self jV _ (exI_self rV _ (andI (andI hjEq hoEq) hT)))))
  exact impE (ofDerives hClosed) h

theorem tsc_elim_le {Γ : List Form} {B0 x xs j out : Term}
    (hB : TermBelow 800 B0) (hx : TermBelow 800 x) (hxs : TermBelow 800 xs)
    (hj : TermBelow 800 j) (ho : TermBelow 800 out)
    (hle : Prov Γ (.le j x)) (h : Prov Γ (TruncStreamCycle B0 (consT x xs) j out)) :
    Prov Γ (.eq out (consT j .zero)) := by
  let F (b' x' xs' j' o' : Term) : Form :=
    .imp (.le j' x') (.imp (TruncStreamCycle b' (consT x' xs') j' o') (.eq o' (consT j' .zero)))
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713
      (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (impI (impI ?_))))))
    let Δ0 := [TruncStreamCycle (.var 700) (consT (.var 710) (.var 711)) (.var 712) (.var 713), .le (.var 712) (.var 710)]
    have hE : Prov Δ0 _ := tsc_elim_cons 720 721 (by decide) (by decide) (by decide)
      (tbv 700) (tbv 710) (tbv 711) (tbv 712) (tbv 713)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead
    have hFr0 : ∀ u, 720 ≤ u → u ≤ 721 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (tsc_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.le, Form.freeVars, Term.vars] at hm; omega) (freshInCtx_nil _))
    have hGNF : ∀ u, 720 ≤ u → u ≤ 721 → u ∉ (Form.eq (.var 713) (consT (.var 712) .zero)).freeVars := fun u hlo hhi =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]))
    refine orE hE (andER assumeHead) (orE assumeHead ?_ ?_)
    · refine exE 720 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 720 _))
          (freshInCtx_cons (not_mem_freeVars_or
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 720 _))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex_self 720 _)))
            (hFr0 720 (by omega) (by omega))))
        (hGNF 720 (by omega) (by omega)) (andER assumeHead) ?_
      refine exE 721 (freshInCtx_cons (not_mem_freeVars_ex_self 721 _)
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 721 _))))
            (freshInCtx_cons (not_mem_freeVars_or
              (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 721 _))))
              (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 721 _)))))
              (hFr0 721 (by omega) (by omega)))))
        (hGNF 721 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (ltIrrefl (.var 710))
        (ltLeTransCtx (ltRwR (.var 710) (eqSymm (andEL (andEL assumeHead))) (lt_add_succ_left (.var 710) (.var 720)))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
    · refine exE 720 (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex_self 720 _))
          (freshInCtx_cons (not_mem_freeVars_or
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 720 _))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex_self 720 _)))
            (hFr0 720 (by omega) (by omega))))
        (hGNF 720 (by omega) (by omega)) (andER assumeHead) ?_
      refine exE 721 (freshInCtx_cons (not_mem_freeVars_ex_self 721 _)
          (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 721 _))))
            (freshInCtx_cons (not_mem_freeVars_or
              (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 721 _))))
              (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 721 _)))))
              (hFr0 721 (by omega) (by omega)))))
        (hGNF 721 (by omega) (by omega)) assumeHead ?_
      exact botE (negE (ltIrrefl (.var 710))
        (ltLeTransCtx (ltRwR (.var 710) (eqSymm (andEL (andEL assumeHead))) (lt_add_succ_left (.var 710) (.var 720)))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
  have hInst := inst_closed_fn5 (Γ := Γ) F
    (fun _ _ _ _ _ => allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (tsc_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _)))
    (fun _ _ _ _ _ v hv _ => by
      simp only [F, Form.le, Form.subst, consT_subst, Term.subst, tsc_subst _ _ _ _ v (hv.imp (by omega) id)])
    hB hx hxs hj ho hClosed
  exact impE (impE hInst hle) h

theorem tsc_elim_gt_single {Γ : List Form} (jV rV : Nat) {B0 x j out : Term}
    (hjV : jV < 800) (hrV : rV < 800) (hne : jV ≠ rV)
    (hB : TermBelow 800 B0) (hx : TermBelow 800 x) (hj : TermBelow 800 j) (ho : TermBelow 800 out)
    (hj_nf : jV ∉ B0.vars ∧ jV ∉ x.vars ∧ jV ∉ j.vars ∧ jV ∉ out.vars)
    (hr_nf : rV ∉ B0.vars ∧ rV ∉ x.vars ∧ rV ∉ j.vars ∧ rV ∉ out.vars)
    (hlt : Prov Γ (.lt x j)) (h : Prov Γ (TruncStreamCycle B0 (consT x .zero) j out)) :
    Prov Γ (.ex jV (.ex rV
      (.and (.and (.eq j (.add (.succ x) (.var jV))) (.eq out (consT x (.var rV))))
            (TruncStreamCycle B0 B0 (.var jV) (.var rV))))) :=
  orE (tsc_elim_cons jV rV hjV hrV hne hB hx tb0 hj ho
        ⟨hj_nf.1, hj_nf.2.1, by simp [Term.vars], hj_nf.2.2.1, hj_nf.2.2.2⟩
        ⟨hr_nf.1, hr_nf.2.1, by simp [Term.vars], hr_nf.2.2.1, hr_nf.2.2.2⟩ h)
    (botE (negE (ltIrrefl x) (ltLeTransCtx (weakHead hlt) (andEL assumeHead))))
    (orE assumeHead (andER assumeHead) (botE (negE (andEL assumeHead) (eqRefl .zero))))

theorem tsc_elim_gt_cons {Γ : List Form} (jV rV : Nat) {B0 x y ys j out : Term}
    (hjV : jV < 800) (hrV : rV < 800) (hne : jV ≠ rV)
    (hB : TermBelow 800 B0) (hx : TermBelow 800 x) (hy : TermBelow 800 y) (hys : TermBelow 800 ys)
    (hj : TermBelow 800 j) (ho : TermBelow 800 out)
    (hj_nf : jV ∉ B0.vars ∧ jV ∉ x.vars ∧ jV ∉ y.vars ∧ jV ∉ ys.vars ∧ jV ∉ j.vars ∧ jV ∉ out.vars)
    (hr_nf : rV ∉ B0.vars ∧ rV ∉ x.vars ∧ rV ∉ y.vars ∧ rV ∉ ys.vars ∧ rV ∉ j.vars ∧ rV ∉ out.vars)
    (hlt : Prov Γ (.lt x j)) (h : Prov Γ (TruncStreamCycle B0 (consT x (consT y ys)) j out)) :
    Prov Γ (.ex jV (.ex rV
      (.and (.and (.eq j (.add (.succ x) (.var jV))) (.eq out (consT x (.var rV))))
            (TruncStreamCycle B0 (consT y ys) (.var jV) (.var rV))))) :=
  orE (tsc_elim_cons jV rV hjV hrV hne hB hx (termBelow_consT hy hys) hj ho
        ⟨hj_nf.1, hj_nf.2.1, not_mem_consT hj_nf.2.2.1 hj_nf.2.2.2.1, hj_nf.2.2.2.2.1, hj_nf.2.2.2.2.2⟩
        ⟨hr_nf.1, hr_nf.2.1, not_mem_consT hr_nf.2.2.1 hr_nf.2.2.2.1, hr_nf.2.2.2.2.1, hr_nf.2.2.2.2.2⟩ h)
    (botE (negE (ltIrrefl x) (ltLeTransCtx (weakHead hlt) (andEL assumeHead))))
    (orE assumeHead (botE (negE (cons_ne_zero y ys) (andEL assumeHead))) (andER assumeHead))

theorem tsc_total {Γ : List Form} (outVar : Nat) {B0 cur j : Term}
    (ho : outVar < 800) (hB : TermBelow 800 B0) (hcur : TermBelow 800 cur) (hj : TermBelow 800 j)
    (ho_nf : outVar ∉ B0.vars ∧ outVar ∉ cur.vars ∧ outVar ∉ j.vars)
    (hWB : Prov Γ (IsWord B0)) (hBne : Prov Γ (.neg (.eq B0 .zero)))
    (hWc : Prov Γ (IsWord cur)) (hcne : Prov Γ (.neg (.eq cur .zero))) :
    Prov Γ (.ex outVar (TruncStreamCycle B0 cur j (.var outVar))) := by
  let core (j' b' c' : Term) : Form :=
    .imp (IsWord b') (.imp (.neg (.eq b' .zero)) (.imp (IsWord c') (.imp (.neg (.eq c' .zero))
      (.ex 712 (TruncStreamCycle b' c' j' (.var 712))))))
  let P : Form := .all 710 (.all 711 (core (.var 700) (.var 710) (.var 711)))
  have hCoreB : ∀ j' b' c', AllBoundIn 712 906 (core j' b' c') := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (tsc_boundIn _ _ _ _))))))
  have hCoreSub : ∀ j' b' c' v, v < 712 ∨ 906 ≤ v → ∀ s,
      (core j' b' c').subst v s = core (j'.subst v s) (b'.subst v s) (c'.subst v s) := fun _ _ _ v hv _ => by
    have h12 : (712 : Nat) ≠ v := by omega
    simp only [core, Form.ex, Form.subst, h12, ↓reduceIte,
      isWord_subst _ v (hv.imp (by omega) id), tsc_subst _ _ _ _ v (hv.imp (by omega) id), Term.subst]
  have hCoreFV : ∀ j' b' c' z, z ∈ (core j' b' c').freeVars → z ∈ j'.vars ∨ z ∈ b'.vars ∨ z ∈ c'.vars :=
    fun _ _ _ z hz => by
      simp only [core, Form.ex, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
      rcases hz with h1 | h2 | h3 | h4 | ⟨h5, h12⟩
      · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
      · rcases h2 with h | h; exact Or.inr (Or.inl h); simp [Term.vars] at h
      · exact Or.inr (Or.inr (isWord_freeVars _ z h3))
      · rcases h4 with h | h; exact Or.inr (Or.inr h); simp [Term.vars] at h
      · rcases tsc_freeVars _ _ _ _ z h5 with h | h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · simp [Term.vars] at h; exact absurd h h12
  have hClosed : Prov [] (.all 700 P) := by
    refine strongIndOn 700 709 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 710) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _))))
        (termBelow_var (by decide))) ?_
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      hCoreSub _ _ _ 700 (Or.inl (by decide)), Term.subst]
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (core (.var 709) (.var 710) (.var 711))))
    have hFrIH : ∀ u, 710 ≤ u → FreshInCtx u [IH] := fun u hu =>
      freshInCtx_cons (by
        intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt | hf
        · simp [Term.vars] at hlt; rcases hlt with rfl | rfl <;> omega
        · rcases hCoreFV _ _ _ u hf.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
    refine allI 710 (hFrIH 710 (by omega)) (allI 711 (hFrIH 711 (by omega)) (impI (impI (impI (impI ?_)))))
    let Δ0 := [Form.neg (.eq (.var 711) .zero), IsWord (.var 711), Form.neg (.eq (.var 710) .zero), IsWord (.var 710), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 625 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
              (freshInCtx_cons (by
                intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
                rcases hm.1 with hlt | hf
                · simp [Term.vars] at hlt; rcases hlt with rfl | rfl <;> omega
                · rcases hCoreFV _ _ _ u hf.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 625 → u ∉ (Form.ex 712 (TruncStreamCycle (.var 710) (.var 711) (.var 700) (.var 712))).freeVars :=
      fun u hlo hhi => not_mem_freeVars_ex (Or.inr (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
    -- Split `cur = 711` via `isWord_cases 620 621`
    refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 711)
      (by simp [Term.vars]) (by simp [Term.vars])
      (hFr0 620 (by omega) (by omega)) (hFr0 621 (by omega) (by omega))
      (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
      (weakHead assumeHead)
      (botE (negE (weakHead assumeHead) assumeHead)) ?_
    let bC := Form.and (.eq (.var 711) (consT (.var 620) (.var 621))) (IsWord (.var 621))
    let Δ1 := bC :: Δ0
    refine leOrGt (.var 700) (.var 620) ?_ ?_
    · -- Case `700 ≤ 620`: witness `consT 700 0`
      refine exI_below 712 (consT (.var 700) .zero) _ (tsc_boundIn _ _ _ _) (termBelow_consT (tbv 700) tb0) ?_
      simp only [tsc_subst _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
        show (710 : Nat) ≠ 712 by decide, show (711 : Nat) ≠ 712 by decide, show (700 : Nat) ≠ 712 by decide, ↓reduceIte]
      exact tsc_congr (to900v 710) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 700) (to900 (termBelow_consT (tbv 700) tb0))
        (to900v 710) (to900v 711) (to900v 700) (to900 (termBelow_consT (tbv 700) tb0))
        (eqRefl _) (eqSymm (andEL (weakHead assumeHead))) (eqRefl _) (eqRefl _)
        (tsc_le (tbv 710) (tbv 620) (tbv 621) (tbv 700) assumeHead)
    · -- Case `620 < 700`: `succ 620 ≤ 700`, get `622` with `(succ 620) + 622 = 700` and `622 < 700`
      let Δgt := Form.lt (.var 620) (.var 700) :: Δ1
      have hFr1 : ∀ u, 622 ≤ u → u ≤ 625 → FreshInCtx u Δgt := fun u hlo hhi =>
        freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
              (isWord_not_free (by simp [Term.vars]; omega))) (hFr0 u (by omega) (by omega)))
      have hSubEx : Prov Δgt (.ex 622 (.eq (.add (.succ (.var 620)) (.var 622)) (.var 700))) :=
        subExists 622 (by simp [Term.vars]) (by simp [Term.vars]) (succLeOfLt assumeHead)
      refine exE 622 (hFr1 622 (by omega) (by omega)) (hGNF 622 (by omega) (by omega)) hSubEx ?_
      let Δ2 := Form.eq (.add (.succ (.var 620)) (.var 622)) (.var 700) :: Δgt
      have hLt622 : Prov Δ2 (.lt (.var 622) (.var 700)) :=
        ltRwR (.var 622) assumeHead (lt_add_succ_right (.var 620) (.var 622))
      have instIH : ∀ {Δ : List Form} {nxt : Term} (hnxt : TermBelow 712 nxt),
          Prov Δ IH → Prov Δ (.lt (.var 622) (.var 700)) → Prov Δ (core (.var 622) (.var 710) nxt) := by
        intro Δ nxt hnxt hIH hlt
        have hE1 := bAllE 709 (.var 700) (.var 622) (.all 710 (.all 711 (core (.var 709) (.var 710) (.var 711))))
          (by simp [Term.vars])
          (safe_of_boundIn_below (lo := 710) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _))))
            (termBelow_var (by decide))) hIH hlt
        simp only [Form.subst, show (710 : Nat) ≠ 709 by decide, show (711 : Nat) ≠ 709 by decide, ↓reduceIte,
          hCoreSub _ _ _ 709 (Or.inl (by decide)), Term.subst] at hE1
        have hE2 := allE_self 710 _ hE1
        have hE3 := allE 711 nxt (core (.var 622) (.var 710) (.var 711))
          (safe_of_boundIn_below (lo := 712) (hi := 906) (hCoreB _ _ _) hnxt) hE2
        simpa only [hCoreSub _ _ _ 711 (Or.inl (by decide)), Term.subst,
          show (622 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide, ↓reduceIte] using hE3
      have hFr2 : ∀ u, 623 ≤ u → u ≤ 624 → FreshInCtx u Δ2 := fun u hlo hhi =>
        freshInCtx_cons (not_mem_freeVars_eq_pair (by intro hm; simp [Term.vars] at hm; omega) (by simp [Term.vars]; omega))
          (hFr1 u (by omega) (by omega))
      -- Split `xs = 621` via `isWord_cases 623 624`!
      refine isWord_cases 623 624 (by decide) (by decide) (by decide) (tbv 621)
        (by simp [Term.vars]) (by simp [Term.vars])
        (hFr2 623 (by omega) (by omega)) (hFr2 624 (by omega) (by omega))
        (hGNF 623 (by omega) (by omega)) (hGNF 624 (by omega) (by omega))
        (andER (weakHead (weakHead assumeHead))) ?_ ?_
      · -- Subcase `xs = 621 = 0`: apply IH to `(622, B0=710, B0=710)`
        let Δs := Form.eq (.var 621) .zero :: Δ2
        have hC : Prov Δs (core (.var 622) (.var 710) (.var 710)) :=
          instIH (termBelow_var (by decide))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
            (weakHead hLt622)
        have hWB0 : Prov Δs (IsWord (.var 710)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have hB0ne : Prov Δs (.neg (.eq (.var 710) .zero)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have hEx712 : Prov Δs (.ex 712 (TruncStreamCycle (.var 710) (.var 710) (.var 622) (.var 712))) :=
          impE (impE (impE (impE hC hWB0) hB0ne) hWB0) hB0ne
        have hFr712 : FreshInCtx 712 Δs :=
          freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by intro hm; simp [Term.vars] at hm) (by simp [Term.vars]))
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
                  (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
                      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                        (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (hFrIH 712 (by omega)))))))))
        refine exE 712 hFr712 (not_mem_freeVars_ex_self 712 _) hEx712 ?_
        let Δs1 := TruncStreamCycle (.var 710) (.var 710) (.var 622) (.var 712) :: Δs
        refine exI_below 712 (consT (.var 620) (.var 712)) _ (tsc_boundIn _ _ _ _) (termBelow_consT (tbv 620) (tbv 712)) ?_
        simp only [tsc_subst _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
          show (710 : Nat) ≠ 712 by decide, show (711 : Nat) ≠ 712 by decide, show (700 : Nat) ≠ 712 by decide, ↓reduceIte]
        have hCurEq : Prov Δs1 (.eq (consT (.var 620) .zero) (.var 711)) :=
          eqTrans (cons_congr (eqRefl _) (eqSymm (weakHead assumeHead))) (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        exact tsc_congr (to900v 710) (to900 (termBelow_consT (tbv 620) tb0)) (to900 (termBelow_add (termBelow_succ (tbv 620)) (tbv 622)))
          (to900 (termBelow_consT (tbv 620) (tbv 712)))
          (to900v 710) (to900v 711) (to900v 700) (to900 (termBelow_consT (tbv 620) (tbv 712)))
          (eqRefl _) hCurEq (weakHead (weakHead assumeHead)) (eqRefl _)
          (tsc_gt_single (tbv 710) (tbv 620) (tbv 622) (tbv 712) assumeHead)
      · -- Subcase `xs = 621 = consT 623 624`: apply IH to `(622, B0=710, consT 623 624)`
        let Δc := Form.and (.eq (.var 621) (consT (.var 623) (.var 624))) (IsWord (.var 624)) :: Δ2
        have hC : Prov Δc (core (.var 622) (.var 710) (consT (.var 623) (.var 624))) :=
          instIH (termBelow_consT (termBelow_var (by decide)) (termBelow_var (by decide)))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
            (weakHead hLt622)
        have hWB0 : Prov Δc (IsWord (.var 710)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        have hB0ne : Prov Δc (.neg (.eq (.var 710) .zero)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have hEx712 : Prov Δc (.ex 712 (TruncStreamCycle (.var 710) (consT (.var 623) (.var 624)) (.var 622) (.var 712))) :=
          impE (impE (impE (impE hC hWB0) hB0ne) (isWord_cons (tbv 623) (tbv 624) (andER assumeHead)))
            (cons_ne_zero (.var 623) (.var 624))
        have hFr712 : FreshInCtx 712 Δc :=
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (freshInCtx_cons (not_mem_freeVars_eq_pair (by intro hm; simp [Term.vars] at hm) (by simp [Term.vars]))
              (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
                  (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                    (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
                      (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
                        (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (hFrIH 712 (by omega)))))))))
        refine exE 712 hFr712 (not_mem_freeVars_ex_self 712 _) hEx712 ?_
        let Δc1 := TruncStreamCycle (.var 710) (consT (.var 623) (.var 624)) (.var 622) (.var 712) :: Δc
        refine exI_below 712 (consT (.var 620) (.var 712)) _ (tsc_boundIn _ _ _ _) (termBelow_consT (tbv 620) (tbv 712)) ?_
        simp only [tsc_subst _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
          show (710 : Nat) ≠ 712 by decide, show (711 : Nat) ≠ 712 by decide, show (700 : Nat) ≠ 712 by decide, ↓reduceIte]
        have hCurEq : Prov Δc1 (.eq (consT (.var 620) (consT (.var 623) (.var 624))) (.var 711)) :=
          eqTrans (cons_congr (eqRefl _) (eqSymm (andEL (weakHead assumeHead))))
            (eqSymm (andEL (weakHead (weakHead (weakHead (weakHead assumeHead))))))
        exact tsc_congr (to900v 710) (to900 (termBelow_consT (tbv 620) (termBelow_consT (tbv 623) (tbv 624))))
          (to900 (termBelow_add (termBelow_succ (tbv 620)) (tbv 622))) (to900 (termBelow_consT (tbv 620) (tbv 712)))
          (to900v 710) (to900v 711) (to900v 700) (to900 (termBelow_consT (tbv 620) (tbv 712)))
          (eqRefl _) hCurEq (weakHead (weakHead assumeHead)) (eqRefl _)
          (tsc_gt_cons (tbv 710) (tbv 620) (tbv 623) (tbv 624) (tbv 622) (tbv 712) assumeHead)
  -- Bounce 700 → 910, 710 → 911, 711 → 912, 712 → 913, instantiate at (j, B0, cur), rename 913 → outVar!
  have e1 := allE_ge906 (lo := 0) 700 910 P
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _))))
    (by omega) hClosed
  simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
    hCoreSub _ _ _ 700 (Or.inl (by decide)), Term.subst] at e1
  have e2 := allE_ge906 (lo := 0) 710 911 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _))) (by omega) e1
  simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide, ↓reduceIte,
    hCoreSub _ _ _ 710 (Or.inl (by decide)), Term.subst] at e2
  have e3 := allE_ge906 (lo := 712) 711 912 _ (hCoreB _ _ _) (by omega) e2
  simp only [hCoreSub _ _ _ 711 (Or.inl (by decide)), Term.subst,
    show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide, ↓reduceIte] at e3
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912
      (.imp (IsWord (.var 911)) (.imp (.neg (.eq (.var 911) .zero))
        (.imp (IsWord (.var 912)) (.imp (.neg (.eq (.var 912) .zero))
          (.ex 913 (TruncStreamCycle (.var 911) (.var 912) (.var 910) (.var 913)))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (impI (impI (impI (impI ?_))))))
    have h712 : Prov [.neg (.eq (.var 912) .zero), IsWord (.var 912), .neg (.eq (.var 911) .zero), IsWord (.var 911)]
        (.ex 712 (TruncStreamCycle (.var 911) (.var 912) (.var 910) (.var 712))) :=
      impE (impE (impE (impE (ofDerives e3) (weakHead (weakHead (weakHead assumeHead))))
        (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead
    have hRen := ex_rename_to (lo := 800) (hi := 906) 712 913 (tsc_boundIn _ _ _ _)
      (Or.inl (by decide)) (by decide) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (Or.inr (by decide)) h712
    simpa only [tsc_subst _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
      show (910 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide, ↓reduceIte] using hRen
  have hB913 : ∀ a b c, AllBoundIn 800 920 (.imp (IsWord b) (.imp (.neg (.eq b .zero))
      (.imp (IsWord c) (.imp (.neg (.eq c .zero)) (.ex 913 (TruncStreamCycle b c a (.var 913))))))) := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (tsc_boundIn _ _ _ _))))))
  have i1 := allE_below (lo := 800) (hi := 920) 910 j _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB913 _ _ _))) hj (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, ↓reduceIte, isWord_subst _ 910 (Or.inr (by decide)),
    tsc_subst _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 B0 _
    (allBoundIn_all (by omega) (by omega) (hB913 _ _ _)) hB i1
  simp only [Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, ↓reduceIte,
    isWord_subst _ 911 (Or.inr (by decide)), tsc_subst _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free j 911 B0 (termBelow_not_mem hj (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 cur _ (hB913 _ _ _) hcur i2
  simp only [Form.ex, Form.subst, show (913 : Nat) ≠ 912 by decide, ↓reduceIte,
    isWord_subst _ 912 (Or.inr (by decide)), tsc_subst _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free j 912 cur (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free B0 912 cur (termBelow_not_mem hB (by omega))] at i3
  have hEx913 := impE (impE (impE (impE i3 hWB) hBne) hWc) hcne
  have hFin := ex_rename_to (lo := 800) (hi := 906) 913 outVar (tsc_boundIn _ _ _ _)
    (Or.inr (by decide)) (by omega)
    (tsc_not_free ho_nf.1 ho_nf.2.1 ho_nf.2.2 (by simp [Term.vars]; omega)) (Or.inl ho) hEx913
  simpa only [tsc_subst _ _ _ _ 913 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free B0 913 (.var outVar) (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free cur 913 (.var outVar) (termBelow_not_mem hcur (by omega)),
    term_subst_of_not_free j 913 (.var outVar) (termBelow_not_mem hj (by omega))] using hFin

theorem tsc_unique {Γ : List Form} {B0 cur j o1 o2 : Term}
    (hB : TermBelow 800 B0) (hcur : TermBelow 800 cur) (hj : TermBelow 800 j)
    (ho1 : TermBelow 800 o1) (ho2 : TermBelow 800 o2)
    (hWB : Prov Γ (IsWord B0)) (hWc : Prov Γ (IsWord cur))
    (h1 : Prov Γ (TruncStreamCycle B0 cur j o1)) (h2 : Prov Γ (TruncStreamCycle B0 cur j o2)) :
    Prov Γ (.eq o1 o2) := by
  let F (j' c' a b : Term) : Form :=
    .imp (IsWord (.var 600)) (.imp (IsWord c') (.imp (TruncStreamCycle (.var 600) c' j' a)
      (.imp (TruncStreamCycle (.var 600) c' j' b) (.eq a b))))
  have hFB : ∀ j' c' a b, AllBoundIn 800 906 (F j' c' a b) := fun _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (isWord_boundIn _)
      (allBoundIn_imp (tsc_boundIn _ _ _ _) (allBoundIn_imp (tsc_boundIn _ _ _ _) (allBoundIn_eq _ _ _ _))))
  have hFFV : ∀ j' c' a b z, z ∈ (F j' c' a b).freeVars →
      z ∈ j'.vars ∨ z ∈ c'.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z = 600 := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4 | h5
    · have := isWord_freeVars _ z h1; simp [Term.vars] at this; exact Or.inr (Or.inr (Or.inr (Or.inr this)))
    · exact Or.inr (Or.inl (isWord_freeVars _ z h2))
    · rcases tsc_freeVars _ _ _ _ z h3 with h | h | h | h
      · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases tsc_freeVars _ _ _ _ z h4 with h | h | h | h
      · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases h5 with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  have hFSub : ∀ j' c' a b v, ((700 ≤ v ∧ v < 800) ∨ 906 ≤ v) → ∀ s,
      (F j' c' a b).subst v s = F (j'.subst v s) (c'.subst v s) (a.subst v s) (b.subst v s) := fun _ _ _ _ v hv _ => by
    have h600 : (600 : Nat) ≠ v := by omega
    simp only [F, Form.subst, h600, ↓reduceIte, isWord_subst _ v (hv.imp (fun h => by omega) id),
      tsc_subst _ _ _ _ v (hv.imp (fun h => by omega) id), Term.subst]
  let P : Form := .all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))
  have hInd : Prov [] (.all 700 P) := by
    refine strongIndOn 700 709 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 710) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _)))))
        (termBelow_var (by decide))) ?_
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, ↓reduceIte, hFSub _ _ _ _ 700 (Or.inl ⟨by decide, by decide⟩), Term.subst]
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))
    have hFrIH : ∀ u, (620 ≤ u ∧ u ≤ 627) ∨ 710 ≤ u → FreshInCtx u [IH] := fun u hu =>
      freshInCtx_cons (by
        intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt | hf
        · simp [Term.vars] at hlt; rcases hlt with rfl | rfl <;> omega
        · rcases hFFV _ _ _ _ u hf.1.1.1 with h | h | h | h | rfl <;> (try simp [Term.vars] at h) <;> omega) (freshInCtx_nil _)
    refine allI 710 (hFrIH 710 (Or.inr (by omega))) (allI 711 (hFrIH 711 (Or.inr (by omega)))
      (allI 712 (hFrIH 712 (Or.inr (by omega))) (impI (impI (impI (impI ?_))))))
    let Δ0 := [TruncStreamCycle (.var 600) (.var 710) (.var 700) (.var 712),
               TruncStreamCycle (.var 600) (.var 710) (.var 700) (.var 711),
               IsWord (.var 710), IsWord (.var 600), IH]
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 627 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (hFrIH u (Or.inl ⟨hlo, hhi⟩)))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 627 → u ∉ (Form.eq (.var 711) (.var 712)).freeVars := fun u hlo hhi =>
      not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 710)
      (by simp [Term.vars]) (by simp [Term.vars])
      (hFr0 620 (by omega) (by omega)) (hFr0 621 (by omega) (by omega))
      (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
      (weakHead (weakHead assumeHead))
      (botE (tsc_elim_nil (tbv 600) (tbv 700) (tbv 711)
        (tsc_congr (to900v 600) (to900v 710) (to900v 700) (to900v 711) (to900v 600) (to900 tb0) (to900v 700) (to900v 711)
          (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))))) ?_
    let bC := Form.and (.eq (.var 710) (consT (.var 620) (.var 621))) (IsWord (.var 621))
    let Δ1 := bC :: Δ0
    have hT1 : Prov Δ1 (TruncStreamCycle (.var 600) (consT (.var 620) (.var 621)) (.var 700) (.var 711)) :=
      tsc_congr (to900v 600) (to900v 710) (to900v 700) (to900v 711)
        (to900v 600) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 700) (to900v 711)
        (eqRefl _) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead))
    have hT2 : Prov Δ1 (TruncStreamCycle (.var 600) (consT (.var 620) (.var 621)) (.var 700) (.var 712)) :=
      tsc_congr (to900v 600) (to900v 710) (to900v 700) (to900v 712)
        (to900v 600) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 700) (to900v 712)
        (eqRefl _) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead)
    refine leOrGt (.var 700) (.var 620) ?_ ?_
    · exact eqTrans (tsc_elim_le (tbv 600) (tbv 620) (tbv 621) (tbv 700) (tbv 711) assumeHead (weakHead hT1))
        (eqSymm (tsc_elim_le (tbv 600) (tbv 620) (tbv 621) (tbv 700) (tbv 712) assumeHead (weakHead hT2)))
    · let Δgt := Form.lt (.var 620) (.var 700) :: Δ1
      have hFr1 : ∀ u, 622 ≤ u → u ≤ 627 → FreshInCtx u Δgt := fun u hlo hhi =>
        freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (isWord_not_free (by simp [Term.vars]; omega)))
            (hFr0 u (by omega) (by omega)))
      -- Helper to instantiate IH at `(j', c', a, b)` for `TermBelow 710`!
      have instIH : ∀ {Δ : List Form} {j' c' a b : Term},
          TermBelow 710 j' → TermBelow 710 c' → TermBelow 710 a → TermBelow 710 b →
          Prov Δ IH → Prov Δ (.lt j' (.var 700)) → Prov Δ (F j' c' a b) := by
        intro Δ j' c' a b hj' hc' ha hb hIH hlt
        have e1 := bAllE 709 (.var 700) j' (.all 710 (.all 711 (.all 712 (F (.var 709) (.var 710) (.var 711) (.var 712)))))
          (by simp [Term.vars]) (safe_of_boundIn_below (lo := 710) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _))))) hj') hIH hlt
        simp only [Form.subst, show (710 : Nat) ≠ 709 by decide, show (711 : Nat) ≠ 709 by decide, show (712 : Nat) ≠ 709 by decide, ↓reduceIte,
          hFSub _ _ _ _ 709 (Or.inl ⟨by decide, by decide⟩), Term.subst] at e1
        have e2 := allE 710 c' _ (safe_of_boundIn_below (lo := 711) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _))))
          (termBelow_mono (by omega) hc')) e1
        simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, ↓reduceIte,
          hFSub _ _ _ _ 710 (Or.inl ⟨by decide, by decide⟩), Term.subst,
          term_subst_of_not_free j' 710 c' (termBelow_not_mem hj' (by omega))] at e2
        have e3 := allE 711 a _ (safe_of_boundIn_below (lo := 712) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _ _ _)))
          (termBelow_mono (by omega) ha)) e2
        simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, ↓reduceIte,
          hFSub _ _ _ _ 711 (Or.inl ⟨by decide, by decide⟩), Term.subst,
          term_subst_of_not_free j' 711 a (termBelow_not_mem hj' (by omega)),
          term_subst_of_not_free c' 711 a (termBelow_not_mem hc' (by omega))] at e3
        have e4 := allE_below (lo := 800) (hi := 906) 712 b _ (hFB _ _ _ _) (termBelow_mono (by omega) hb) e3
        simpa only [hFSub _ _ _ _ 712 (Or.inl ⟨by decide, by decide⟩), Term.subst, ↓reduceIte,
          term_subst_of_not_free j' 712 b (termBelow_not_mem hj' (by omega)),
          term_subst_of_not_free c' 712 b (termBelow_not_mem hc' (by omega)),
          term_subst_of_not_free a 712 b (termBelow_not_mem ha (by omega))] using e4
      -- Split `xs = 621` via `isWord_cases 622 623`
      refine isWord_cases 622 623 (by decide) (by decide) (by decide) (tbv 621)
        (by simp [Term.vars]) (by simp [Term.vars])
        (hFr1 622 (by omega) (by omega)) (hFr1 623 (by omega) (by omega))
        (hGNF 622 (by omega) (by omega)) (hGNF 623 (by omega) (by omega))
        (andER (weakHead assumeHead)) ?_ ?_
      · -- `621 = 0`: apply `tsc_elim_gt_single` to BOTH `hT1` and `hT2`!
        let Δs := Form.eq (.var 621) .zero :: Δgt
        have hS1 : Prov Δs (TruncStreamCycle (.var 600) (consT (.var 620) .zero) (.var 700) (.var 711)) :=
          tsc_congr (to900v 600) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 700) (to900v 711)
            (to900v 600) (to900 (termBelow_consT (tbv 620) tb0)) (to900v 700) (to900v 711)
            (eqRefl _) (cons_congr (eqRefl _) assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead hT1))
        have hS2 : Prov Δs (TruncStreamCycle (.var 600) (consT (.var 620) .zero) (.var 700) (.var 712)) :=
          tsc_congr (to900v 600) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 700) (to900v 712)
            (to900v 600) (to900 (termBelow_consT (tbv 620) tb0)) (to900v 700) (to900v 712)
            (eqRefl _) (cons_congr (eqRefl _) assumeHead) (eqRefl _) (eqRefl _) (weakHead (weakHead hT2))
        have hFrS : ∀ u, 624 ≤ u → u ≤ 627 → FreshInCtx u Δs := fun u hlo hhi =>
          freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars])) (hFr1 u (by omega) (by omega))
        have hEx1 : Prov Δs _ := tsc_elim_gt_single 624 625 (by decide) (by decide) (by decide)
          (tbv 600) (tbv 620) (tbv 700) (tbv 711)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (weakHead assumeHead) hS1
        refine exE 624 (hFrS 624 (by omega) (by omega)) (hGNF 624 (by omega) (by omega)) hEx1 ?_
        refine exE 625 (freshInCtx_cons (not_mem_freeVars_ex_self 625 _) (hFrS 625 (by omega) (by omega)))
          (hGNF 625 (by omega) (by omega)) assumeHead ?_
        let b1 := Form.and (.and (.eq (.var 700) (.add (.succ (.var 620)) (.var 624))) (.eq (.var 711) (consT (.var 620) (.var 625))))
          (TruncStreamCycle (.var 600) (.var 600) (.var 624) (.var 625))
        let Δs1 := b1 :: .ex 625 b1 :: Δs
        have hB1NF : ∀ u, 626 ≤ u → u ≤ 627 → u ∉ b1.freeVars := fun u hlo hhi =>
          not_mem_freeVars_and (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega))
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
            (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        have hEx2 : Prov Δs1 _ := tsc_elim_gt_single 626 627 (by decide) (by decide) (by decide)
          (tbv 600) (tbv 620) (tbv 700) (tbv 712)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead hS2))
        refine exE 626 (freshInCtx_cons (hB1NF 626 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB1NF 626 (by omega) (by omega)))) (hFrS 626 (by omega) (by omega))))
          (hGNF 626 (by omega) (by omega)) hEx2 ?_
        refine exE 627 (freshInCtx_cons (not_mem_freeVars_ex_self 627 _)
            (freshInCtx_cons (hB1NF 627 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB1NF 627 (by omega) (by omega)))) (hFrS 627 (by omega) (by omega)))))
          (hGNF 627 (by omega) (by omega)) assumeHead ?_
        let b2 := Form.and (.and (.eq (.var 700) (.add (.succ (.var 620)) (.var 626))) (.eq (.var 712) (consT (.var 620) (.var 627))))
          (TruncStreamCycle (.var 600) (.var 600) (.var 626) (.var 627))
        let Δs2 := b2 :: .ex 627 b2 :: Δs1
        have hEqJ : Prov Δs2 (.eq (.var 626) (.var 624)) :=
          addCancelL (eqTrans (eqSymm (andEL (andEL assumeHead))) (andEL (andEL (weakHead (weakHead assumeHead)))))
        have hLt624 : Prov Δs2 (.lt (.var 624) (.var 700)) :=
          ltRwR (.var 624) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) (lt_add_succ_right (.var 620) (.var 624))
        have hF624 : Prov Δs2 (F (.var 624) (.var 600) (.var 625) (.var 627)) :=
          instIH (termBelow_var (by decide)) (termBelow_var (by decide)) (termBelow_var (by decide)) (termBelow_var (by decide))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
            hLt624
        have hW600 : Prov Δs2 (IsWord (.var 600)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        have hT2' : Prov Δs2 (TruncStreamCycle (.var 600) (.var 600) (.var 624) (.var 627)) :=
          tsc_congr (to900v 600) (to900v 600) (to900v 626) (to900v 627) (to900v 600) (to900v 600) (to900v 624) (to900v 627)
            (eqRefl _) (eqRefl _) hEqJ (eqRefl _) (andER assumeHead)
        have hEqR : Prov Δs2 (.eq (.var 625) (.var 627)) :=
          impE (impE (impE (impE hF624 hW600) hW600) (andER (weakHead (weakHead assumeHead)))) hT2'
        exact eqTrans (andER (andEL (weakHead (weakHead assumeHead))))
          (eqTrans (cons_congr (eqRefl _) hEqR) (eqSymm (andER (andEL assumeHead))))
      · -- `621 = consT 622 623`: apply `tsc_elim_gt_cons` to BOTH `hT1` and `hT2`!
        let bX := Form.and (.eq (.var 621) (consT (.var 622) (.var 623))) (IsWord (.var 623))
        let Δc := bX :: Δgt
        have hC1 : Prov Δc (TruncStreamCycle (.var 600) (consT (.var 620) (consT (.var 622) (.var 623))) (.var 700) (.var 711)) :=
          tsc_congr (to900v 600) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 700) (to900v 711)
            (to900v 600) (to900 (termBelow_consT (tbv 620) (termBelow_consT (tbv 622) (tbv 623)))) (to900v 700) (to900v 711)
            (eqRefl _) (cons_congr (eqRefl _) (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead hT1))
        have hC2 : Prov Δc (TruncStreamCycle (.var 600) (consT (.var 620) (consT (.var 622) (.var 623))) (.var 700) (.var 712)) :=
          tsc_congr (to900v 600) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 700) (to900v 712)
            (to900v 600) (to900 (termBelow_consT (tbv 620) (termBelow_consT (tbv 622) (tbv 623)))) (to900v 700) (to900v 712)
            (eqRefl _) (cons_congr (eqRefl _) (andEL assumeHead)) (eqRefl _) (eqRefl _) (weakHead (weakHead hT2))
        have hFrC : ∀ u, 624 ≤ u → u ≤ 627 → FreshInCtx u Δc := fun u hlo hhi =>
          freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (isWord_not_free (by simp [Term.vars]; omega)))
            (hFr1 u (by omega) (by omega))
        have hEx1 : Prov Δc _ := tsc_elim_gt_cons 624 625 (by decide) (by decide) (by decide)
          (tbv 600) (tbv 620) (tbv 622) (tbv 623) (tbv 700) (tbv 711)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (weakHead assumeHead) hC1
        refine exE 624 (hFrC 624 (by omega) (by omega)) (hGNF 624 (by omega) (by omega)) hEx1 ?_
        refine exE 625 (freshInCtx_cons (not_mem_freeVars_ex_self 625 _) (hFrC 625 (by omega) (by omega)))
          (hGNF 625 (by omega) (by omega)) assumeHead ?_
        let b1 := Form.and (.and (.eq (.var 700) (.add (.succ (.var 620)) (.var 624))) (.eq (.var 711) (consT (.var 620) (.var 625))))
          (TruncStreamCycle (.var 600) (consT (.var 622) (.var 623)) (.var 624) (.var 625))
        let Δc1 := b1 :: .ex 625 b1 :: Δc
        have hB1NF : ∀ u, 626 ≤ u → u ≤ 627 → u ∉ b1.freeVars := fun u hlo hhi =>
          not_mem_freeVars_and (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega))
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
            (tsc_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        have hEx2 : Prov Δc1 _ := tsc_elim_gt_cons 626 627 (by decide) (by decide) (by decide)
          (tbv 600) (tbv 620) (tbv 622) (tbv 623) (tbv 700) (tbv 712)
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
          (weakHead (weakHead (weakHead assumeHead))) (weakHead (weakHead hC2))
        refine exE 626 (freshInCtx_cons (hB1NF 626 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB1NF 626 (by omega) (by omega)))) (hFrC 626 (by omega) (by omega))))
          (hGNF 626 (by omega) (by omega)) hEx2 ?_
        refine exE 627 (freshInCtx_cons (not_mem_freeVars_ex_self 627 _)
            (freshInCtx_cons (hB1NF 627 (by omega) (by omega)) (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB1NF 627 (by omega) (by omega)))) (hFrC 627 (by omega) (by omega)))))
          (hGNF 627 (by omega) (by omega)) assumeHead ?_
        let b2 := Form.and (.and (.eq (.var 700) (.add (.succ (.var 620)) (.var 626))) (.eq (.var 712) (consT (.var 620) (.var 627))))
          (TruncStreamCycle (.var 600) (consT (.var 622) (.var 623)) (.var 626) (.var 627))
        let Δc2 := b2 :: .ex 627 b2 :: Δc1
        have hEqJ : Prov Δc2 (.eq (.var 626) (.var 624)) :=
          addCancelL (eqTrans (eqSymm (andEL (andEL assumeHead))) (andEL (andEL (weakHead (weakHead assumeHead)))))
        have hLt624 : Prov Δc2 (.lt (.var 624) (.var 700)) :=
          ltRwR (.var 624) (eqSymm (andEL (andEL (weakHead (weakHead assumeHead))))) (lt_add_succ_right (.var 620) (.var 624))
        have hF624 : Prov Δc2 (F (.var 624) (consT (.var 622) (.var 623)) (.var 625) (.var 627)) :=
          instIH (termBelow_var (by decide)) (termBelow_consT (termBelow_var (by decide)) (termBelow_var (by decide)))
            (termBelow_var (by decide)) (termBelow_var (by decide))
            (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))))
            hLt624
        have hW600 : Prov Δc2 (IsWord (.var 600)) :=
          weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))
        have hWcons : Prov Δc2 (IsWord (consT (.var 622) (.var 623))) :=
          isWord_cons (tbv 622) (tbv 623) (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        have hT2' : Prov Δc2 (TruncStreamCycle (.var 600) (consT (.var 622) (.var 623)) (.var 624) (.var 627)) :=
          tsc_congr (to900v 600) (to900 (termBelow_consT (tbv 622) (tbv 623))) (to900v 626) (to900v 627)
            (to900v 600) (to900 (termBelow_consT (tbv 622) (tbv 623))) (to900v 624) (to900v 627)
            (eqRefl _) (eqRefl _) hEqJ (eqRefl _) (andER assumeHead)
        have hEqR : Prov Δc2 (.eq (.var 625) (.var 627)) :=
          impE (impE (impE (impE hF624 hW600) hWcons) (andER (weakHead (weakHead assumeHead)))) hT2'
        exact eqTrans (andER (andEL (weakHead (weakHead assumeHead))))
          (eqTrans (cons_congr (eqRefl _) hEqR) (eqSymm (andER (andEL assumeHead))))
  -- Instantiate closed 5-quantifier sentence (700, 600, 710, 711, 712) via `inst_closed5`!
  have hClosed : Prov [] (.all 700 (.all 600 (.all 710 (.all 711 (.all 712 (F (.var 700) (.var 710) (.var 711) (.var 712))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 600 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _)
      (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) ?_))))
    exact allE_self 712 _ (allE_self 711 _ (allE_self 710 _ (allE_self 700 _ hInd)))
  have hInst := inst_closed5 (Γ := Γ) 700 600 710 711 712 (F (.var 700) (.var 710) (.var 711) (.var 712))
    j B0 cur o1 o2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (hFB _ _ _ _) hj hB hcur ho1 ho2 hClosed
  have hS : ∀ b' j' c' a b x, (x < 900 ∨ 906 ≤ x) → ∀ s,
      (Form.imp (IsWord b') (.imp (IsWord c') (.imp (TruncStreamCycle b' c' j' a) (.imp (TruncStreamCycle b' c' j' b) (.eq a b))))).subst x s =
      .imp (IsWord (b'.subst x s)) (.imp (IsWord (c'.subst x s))
        (.imp (TruncStreamCycle (b'.subst x s) (c'.subst x s) (j'.subst x s) (a.subst x s))
          (.imp (TruncStreamCycle (b'.subst x s) (c'.subst x s) (j'.subst x s) (b.subst x s)) (.eq (a.subst x s) (b.subst x s))))) :=
    fun _ _ _ _ _ x hx _ => by simp only [Form.subst, isWord_subst _ x hx, tsc_subst _ _ _ _ x hx]
  dsimp only [F] at hInst
  rw [hS _ _ _ _ _ 700 (Or.inl (by decide)), hS _ _ _ _ _ 600 (Or.inl (by decide)),
      hS _ _ _ _ _ 710 (Or.inl (by decide)), hS _ _ _ _ _ 711 (Or.inl (by decide)),
      hS _ _ _ _ _ 712 (Or.inl (by decide)),
      hS _ _ _ _ _ 910 (Or.inr (by decide)), hS _ _ _ _ _ 911 (Or.inr (by decide)),
      hS _ _ _ _ _ 912 (Or.inr (by decide)), hS _ _ _ _ _ 913 (Or.inr (by decide)),
      hS _ _ _ _ _ 914 (Or.inr (by decide))] at hInst
  simp only [Term.subst, ↓reduceIte,
    show (600 : Nat) ≠ 700 by decide, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide,
    show (710 : Nat) ≠ 600 by decide, show (711 : Nat) ≠ 600 by decide, show (712 : Nat) ≠ 600 by decide,
    show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 711 by decide,
    show (910 : Nat) ≠ 600 by decide, show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 710 by decide, show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 712 by decide,
    show (912 : Nat) ≠ 711 by decide, show (912 : Nat) ≠ 712 by decide, show (913 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 913 by decide,
    term_subst_of_not_free j 911 B0 (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free j 912 cur (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free j 913 o1 (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free j 914 o2 (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free B0 912 cur (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free B0 913 o1 (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free B0 914 o2 (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free cur 913 o1 (termBelow_not_mem hcur (by omega)),
    term_subst_of_not_free cur 914 o2 (termBelow_not_mem hcur (by omega)),
    term_subst_of_not_free o1 914 o2 (termBelow_not_mem ho1 (by omega))] at hInst
  exact impE (impE (impE (impE hInst hWB) hWc) h1) h2

/-- Simultaneous `IsWord` AND `wormSize = j + 1` for `TruncStreamCycle`:
    from `IsWord B0`, `IsWord cur`, `TruncStreamCycle B0 cur j out`, derive `IsWord out ∧ ∃ s, SumSize out s (succ j)`. -/
theorem tsc_isWord_and_wormSize {Γ : List Form} (sV : Nat) {B0 cur j out : Term}
    (hsV : sV < 800) (hB : TermBelow 800 B0) (hcur : TermBelow 800 cur) (hj : TermBelow 800 j) (ho : TermBelow 800 out)
    (hs_nf : sV ∉ B0.vars ∧ sV ∉ cur.vars ∧ sV ∉ j.vars ∧ sV ∉ out.vars)
    (hWB : Prov Γ (IsWord B0)) (hWc : Prov Γ (IsWord cur))
    (hT : Prov Γ (TruncStreamCycle B0 cur j out)) :
    Prov Γ (.and (IsWord out) (.ex sV (SumSize out (.var sV) (.succ j)))) := by
  let core (j' b' c' o' : Term) : Form :=
    .imp (IsWord b') (.imp (IsWord c') (.imp (TruncStreamCycle b' c' j' o')
      (.and (IsWord o') (.ex 713 (SumSize o' (.var 713) (.succ j'))))))
  let P : Form := .all 710 (.all 711 (.all 712 (core (.var 700) (.var 710) (.var 711) (.var 712))))
  have hCoreB : ∀ j' b' c' o', AllBoundIn 713 906 (core j' b' c' o') := fun _ _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (tsc_boundIn _ _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _))))))
  have hCoreSub : ∀ j' b' c' o' v, v < 713 ∨ 906 ≤ v → ∀ s,
      (core j' b' c' o').subst v s = core (j'.subst v s) (b'.subst v s) (c'.subst v s) (o'.subst v s) := fun _ _ _ _ v hv _ => by
    have h13 : (713 : Nat) ≠ v := by omega
    simp only [core, Form.and, Form.ex, Form.subst, h13, ↓reduceIte,
      isWord_subst _ v (hv.imp (by omega) id), tsc_subst _ _ _ _ v (hv.imp (by omega) id),
      sumSize_subst _ _ _ v (hv.imp (by omega) id), Term.subst]
  have hCoreFV : ∀ j' b' c' o' z, z ∈ (core j' b' c' o').freeVars →
      z ∈ j'.vars ∨ z ∈ b'.vars ∨ z ∈ c'.vars ∨ z ∈ o'.vars := fun _ _ _ _ z hz => by
    simp only [core, Form.and, Form.ex, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with h1 | h2 | h3 | h4 | ⟨h5, h13⟩
    · exact Or.inr (Or.inl (isWord_freeVars _ z h1))
    · exact Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h2)))
    · rcases tsc_freeVars _ _ _ _ z h3 with h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr (isWord_freeVars _ z h4)))
    · rcases sumSize_freeVars _ _ _ z h5 with h | h | h
      · exact Or.inr (Or.inr (Or.inr h))
      · simp [Term.vars] at h; exact absurd h h13
      · exact Or.inl (by simpa [Term.vars] using h)
  have hClosed : Prov [] (.all 700 P) := by
    refine strongIndOn 700 709 P (by decide) (freshInCtx_nil _) (freshInCtx_nil _)
      (safe_of_boundIn_below (lo := 710) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _ _)))))
        (termBelow_var (by decide))) ?_
    simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, ↓reduceIte, hCoreSub _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
    let IH := Form.bAll 709 (.var 700) (.all 710 (.all 711 (.all 712 (core (.var 709) (.var 710) (.var 711) (.var 712)))))
    have hFrIH : ∀ u, (620 ≤ u ∧ u ≤ 625) ∨ 710 ≤ u → FreshInCtx u [IH] := fun u hu =>
      freshInCtx_cons (by
        intro hm; simp only [IH, Form.bAll, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm.1 with hlt | hf
        · simp [Term.vars] at hlt; rcases hlt with rfl | rfl <;> omega
        · rcases hCoreFV _ _ _ _ u hf.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega) (freshInCtx_nil _)
    refine allI 710 (hFrIH 710 (Or.inr (by omega))) (allI 711 (hFrIH 711 (Or.inr (by omega)))
      (allI 712 (hFrIH 712 (Or.inr (by omega))) (impI (impI (impI ?_)))))
    let Δ0 := [TruncStreamCycle (.var 710) (.var 711) (.var 700) (.var 712), IsWord (.var 711), IsWord (.var 710), IH]
    let Goal := Form.and (IsWord (.var 712)) (.ex 713 (SumSize (.var 712) (.var 713) (.succ (.var 700))))
    have hFr0 : ∀ u, 620 ≤ u → u ≤ 625 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (tsc_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (hFrIH u (Or.inl ⟨hlo, hhi⟩))))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 625 → u ∉ Goal.freeVars := fun u hlo hhi =>
      not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_ex (Or.inr (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))
    refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 711)
      (by simp [Term.vars]) (by simp [Term.vars])
      (hFr0 620 (by omega) (by omega)) (hFr0 621 (by omega) (by omega))
      (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
      (weakHead assumeHead)
      (botE (tsc_elim_nil (tbv 710) (tbv 700) (tbv 712)
        (tsc_congr (to900v 710) (to900v 711) (to900v 700) (to900v 712) (to900v 710) (to900 tb0) (to900v 700) (to900v 712)
          (eqRefl _) assumeHead (eqRefl _) (eqRefl _) (weakHead assumeHead)))) ?_
    let bC := Form.and (.eq (.var 711) (consT (.var 620) (.var 621))) (IsWord (.var 621))
    let Δ1 := bC :: Δ0
    have hTc : Prov Δ1 (TruncStreamCycle (.var 710) (consT (.var 620) (.var 621)) (.var 700) (.var 712)) :=
      tsc_congr (to900v 710) (to900v 711) (to900v 700) (to900v 712)
        (to900v 710) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 700) (to900v 712)
        (eqRefl _) (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead)
    have hFr1 : ∀ u, 622 ≤ u → u ≤ 625 → FreshInCtx u Δ1 := fun u hlo hhi =>
      freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))) (isWord_not_free (by simp [Term.vars]; omega)))
        (hFr0 u (by omega) (by omega))
    -- Unified step helper for Clauses 1 & 2!
    have stepCase : ∀ {Δ : List Form} {nxt : Term}, TermBelow 711 nxt →
        FreshInCtx 713 Δ →
        Prov Δ IH → Prov Δ (IsWord (.var 710)) → Prov Δ (IsWord nxt) →
        Prov Δ (.eq (.var 700) (.add (.succ (.var 620)) (.var 622))) →
        Prov Δ (.eq (.var 712) (consT (.var 620) (.var 623))) →
        Prov Δ (TruncStreamCycle (.var 710) nxt (.var 622) (.var 623)) →
        Prov Δ Goal := by
      intro Δ nxt hnxt hFr713 hIH hWb hWn hEqJ hEqO hTn
      have hLt : Prov Δ (.lt (.var 622) (.var 700)) :=
        ltRwR (.var 622) (eqSymm hEqJ) (lt_add_succ_right (.var 620) (.var 622))
      have e1 := bAllE 709 (.var 700) (.var 622) (.all 710 (.all 711 (.all 712 (core (.var 709) (.var 710) (.var 711) (.var 712)))))
        (by simp [Term.vars]) (safe_of_boundIn_below (lo := 710) (hi := 906)
          (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _ _)))))
          (termBelow_var (by decide))) hIH hLt
      simp only [Form.subst, show (710 : Nat) ≠ 709 by decide, show (711 : Nat) ≠ 709 by decide,
        show (712 : Nat) ≠ 709 by decide, ↓reduceIte, hCoreSub _ _ _ _ 709 (Or.inl (by decide)), Term.subst] at e1
      have e2 := allE_self 710 _ e1
      have e3 := allE 711 nxt _ (safe_of_boundIn_below (lo := 712) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _ _)))
        (termBelow_mono (by omega) hnxt)) e2
      simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (622 : Nat) ≠ 711 by decide,
        show (710 : Nat) ≠ 711 by decide, ↓reduceIte, hCoreSub _ _ _ _ 711 (Or.inl (by decide)), Term.subst] at e3
      have e4 := allE 712 (.var 623) _ (safe_of_boundIn_below (lo := 713) (hi := 906) (hCoreB _ _ _ _) (termBelow_var (by decide))) e3
      simp only [hCoreSub _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
        show (622 : Nat) ≠ 712 by decide, show (710 : Nat) ≠ 712 by decide, ↓reduceIte,
        term_subst_of_not_free nxt 712 (.var 623) (termBelow_not_mem hnxt (by omega))] at e4
      have hRes := impE (impE (impE e4 hWb) hWn) hTn
      have hWo : Prov Δ (IsWord (.var 712)) :=
        isWord_congr (to900 (termBelow_consT (tbv 620) (tbv 623))) (to900v 712) (eqSymm hEqO)
          (isWord_cons (tbv 620) (tbv 623) (andEL hRes))
      refine andI hWo ?_
      refine exE 713 hFr713 (not_mem_freeVars_ex_self 713 _) (andER hRes) ?_
      refine exI_below 713 (.add (.var 620) (.var 713)) _ (sumSize_boundIn _ _ _) (termBelow_add (tbv 620) (tbv 713)) ?_
      simp only [sumSize_subst _ _ _ 713 (Or.inl (by decide)), Term.subst,
        show (712 : Nat) ≠ 713 by decide, show (700 : Nat) ≠ 713 by decide, ↓reduceIte]
      exact sumSize_congr (to900 (termBelow_consT (tbv 620) (tbv 623))) (to900 (termBelow_add (tbv 620) (tbv 713)))
        (to900 (termBelow_add (termBelow_succ (tbv 620)) (termBelow_succ (tbv 622))))
        (to900v 712) (to900 (termBelow_add (tbv 620) (tbv 713))) (to900 (termBelow_succ (tbv 700)))
        (eqSymm (weakHead hEqO)) (eqRefl _)
        (eqTrans (addSucc (.succ (.var 620)) (.var 622)) (congrSucc (eqSymm (weakHead hEqJ))))
        (sumSize_cons (tbv 620) (tbv 623) (tbv 713) (termBelow_succ (tbv 622)) assumeHead)
    have hE : Prov Δ1 _ := tsc_elim_cons 622 623 (by decide) (by decide) (by decide)
      (tbv 710) (tbv 620) (tbv 621) (tbv 700) (tbv 712)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      hTc
    refine orE hE ?_ (orE assumeHead ?_ ?_)
    · -- Clause 0: `out = consT j 0`
      refine andI
        (isWord_congr (to900 (termBelow_consT (tbv 700) tb0)) (to900v 712) (eqSymm (andER assumeHead))
          (isWord_cons (tbv 700) tb0 isWord_nil)) ?_
      refine exI_below 713 (.var 700) _ (sumSize_boundIn _ _ _) (tbv 700) ?_
      simp only [sumSize_subst _ _ _ 713 (Or.inl (by decide)), Term.subst,
        show (712 : Nat) ≠ 713 by decide, show (700 : Nat) ≠ 713 by decide, ↓reduceIte]
      exact sumSize_congr (to900 (termBelow_consT (tbv 700) tb0)) (to900v 700) (to900 (termBelow_succ (tbv 700)))
        (to900v 712) (to900v 700) (to900 (termBelow_succ (tbv 700)))
        (eqSymm (andER assumeHead)) (eqRefl _) (eqRefl _) (sumSize_singleton (tbv 700))
    · -- Clause 1: `nxt = B0 = 710`
      have hOrNF : ∀ u, 622 ≤ u → u ≤ 623 → FreshInCtx u (Δ1) := fun u hlo hhi => hFr1 u (by omega) (by omega)
      refine exE 622 (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 622 _))
          (freshInCtx_cons (not_mem_freeVars_or
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 622 _))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex_self 622 _)))
            (hOrNF 622 (by omega) (by omega))))
        (hGNF 622 (by omega) (by omega)) (andER assumeHead) ?_
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_ex_self 623 _)
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))
            (freshInCtx_cons (not_mem_freeVars_or
              (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))
              (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _)))))
              (hOrNF 623 (by omega) (by omega)))))
        (hGNF 623 (by omega) (by omega)) assumeHead ?_
      exact stepCase (termBelow_var (by decide)) (by
        refine freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
        refine freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))) ?_
        refine freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))))) ?_
        refine freshInCtx_cons (not_mem_freeVars_or
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))) ?_
        exact freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
          (freshInCtx_cons (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (hFrIH 713 (Or.inr (by omega)))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (andEL (andEL assumeHead)) (andER (andEL assumeHead)) (andER assumeHead)
    · -- Clause 2: `nxt = xs = 621`
      have hOrNF : ∀ u, 622 ≤ u → u ≤ 623 → FreshInCtx u (Δ1) := fun u hlo hhi => hFr1 u (by omega) (by omega)
      refine exE 622 (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex_self 622 _))
          (freshInCtx_cons (not_mem_freeVars_or
            (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex_self 622 _))
            (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex_self 622 _)))
            (hOrNF 622 (by omega) (by omega))))
        (hGNF 622 (by omega) (by omega)) (andER assumeHead) ?_
      refine exE 623 (freshInCtx_cons (not_mem_freeVars_ex_self 623 _)
          (freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))
            (freshInCtx_cons (not_mem_freeVars_or
              (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))
              (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _)))))
              (hOrNF 623 (by omega) (by omega)))))
        (hGNF 623 (by omega) (by omega)) assumeHead ?_
      exact stepCase (termBelow_var (by decide)) (by
        refine freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))) ?_
        refine freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))) ?_
        refine freshInCtx_cons (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))))) ?_
        refine freshInCtx_cons (not_mem_freeVars_or
          (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars])) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))
          (not_mem_freeVars_and (by intro hm; simp [Form.freeVars, Term.vars] at hm) (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by intro hm; simp [Term.vars] at hm)) (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))) (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))))))))) ?_
        exact freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
          (freshInCtx_cons (tsc_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]))
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (hFrIH 713 (Or.inr (by omega)))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))
        (andER (weakHead (weakHead (weakHead (weakHead assumeHead)))))
        (andEL (andEL assumeHead)) (andER (andEL assumeHead)) (andER assumeHead)
  -- Bounce 700 → 910, 710 → 911, 711 → 912, 712 → 913, 713 → 914!
  have e1 := allE_ge906 (lo := 0) 700 910 P
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _ _))))) (by omega) hClosed
  simp only [P, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
    show (712 : Nat) ≠ 700 by decide, ↓reduceIte, hCoreSub _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at e1
  have e2 := allE_ge906 (lo := 0) 710 911 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _ _))))
    (by omega) e1
  simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
    show (910 : Nat) ≠ 710 by decide, ↓reduceIte, hCoreSub _ _ _ _ 710 (Or.inl (by decide)), Term.subst] at e2
  have e3 := allE_ge906 (lo := 0) 711 912 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hCoreB _ _ _ _))) (by omega) e2
  simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 711 by decide,
    show (911 : Nat) ≠ 711 by decide, ↓reduceIte, hCoreSub _ _ _ _ 711 (Or.inl (by decide)), Term.subst] at e3
  have e4 := allE_ge906 (lo := 713) 712 913 _ (hCoreB _ _ _ _) (by omega) e3
  simp only [hCoreSub _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
    show (910 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 712 by decide, ↓reduceIte] at e4
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913
      (.imp (IsWord (.var 911)) (.imp (IsWord (.var 912)) (.imp (TruncStreamCycle (.var 911) (.var 912) (.var 910) (.var 913))
        (.and (IsWord (.var 913)) (.ex 914 (SumSize (.var 913) (.var 914) (.succ (.var 910)))))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (allI 913 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    have h713 : Prov [TruncStreamCycle (.var 911) (.var 912) (.var 910) (.var 913), IsWord (.var 912), IsWord (.var 911)]
        (.and (IsWord (.var 913)) (.ex 713 (SumSize (.var 913) (.var 713) (.succ (.var 910))))) :=
      impE (impE (impE (ofDerives e4) (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead
    have hRen := ex_rename_to (lo := 800) (hi := 906) 713 914 (sumSize_boundIn _ _ _)
      (Or.inl (by decide)) (by decide) (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
      (Or.inr (by decide)) (andER h713)
    simp only [sumSize_subst _ _ _ 713 (Or.inl (by decide)), Term.subst,
      show (913 : Nat) ≠ 713 by decide, show (910 : Nat) ≠ 713 by decide, ↓reduceIte] at hRen
    exact andI (andEL h713) hRen
  have hB914 : ∀ a b c d, AllBoundIn 800 920 (.imp (IsWord b) (.imp (IsWord c) (.imp (TruncStreamCycle b c a d)
      (.and (IsWord d) (.ex 914 (SumSize d (.var 914) (.succ a))))))) := fun _ _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (tsc_boundIn _ _ _ _))
          (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _))))))
  have i1 := allE_below (lo := 800) (hi := 920) 910 j _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB914 _ _ _ _)))) hj (ofDerives (Γ := Γ) hHigh)
  simp only [Form.and, Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst _ 910 (Or.inr (by decide)), tsc_subst _ _ _ _ 910 (Or.inr (by decide)),
    sumSize_subst _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 B0 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB914 _ _ _ _))) hB i1
  simp only [Form.and, Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, ↓reduceIte,
    isWord_subst _ 911 (Or.inr (by decide)), tsc_subst _ _ _ _ 911 (Or.inr (by decide)),
    sumSize_subst _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free j 911 B0 (termBelow_not_mem hj (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 cur _
    (allBoundIn_all (by omega) (by omega) (hB914 _ _ _ _)) hcur i2
  simp only [Form.and, Form.ex, Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, ↓reduceIte,
    isWord_subst _ 912 (Or.inr (by decide)), tsc_subst _ _ _ _ 912 (Or.inr (by decide)),
    sumSize_subst _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free j 912 cur (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free B0 912 cur (termBelow_not_mem hB (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 913 out _ (hB914 _ _ _ _) ho i3
  simp only [Form.and, Form.ex, Form.subst, show (914 : Nat) ≠ 913 by decide, ↓reduceIte,
    isWord_subst _ 913 (Or.inr (by decide)), tsc_subst _ _ _ _ 913 (Or.inr (by decide)),
    sumSize_subst _ _ _ 913 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free j 913 out (termBelow_not_mem hj (by omega)),
    term_subst_of_not_free B0 913 out (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free cur 913 out (termBelow_not_mem hcur (by omega))] at i4
  have hRes := impE (impE (impE i4 hWB) hWc) hT
  have hRen := ex_rename_to (lo := 800) (hi := 906) 914 sV (sumSize_boundIn _ _ _)
    (Or.inr (by decide)) (by omega)
    (sumSize_not_free hs_nf.2.2.2 (by simp [Term.vars]; omega) (by simpa [Term.vars] using hs_nf.2.2.1))
    (Or.inl hsV) (andER hRes)
  simp only [sumSize_subst _ _ _ 914 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    term_subst_of_not_free out 914 (.var sV) (termBelow_not_mem ho (by omega)),
    term_subst_of_not_free j 914 (.var sV) (termBelow_not_mem hj (by omega))] at hRen
  exact andI (andEL hRes) hRen

/-! ## 2. `splitTrailingZeros` & `CandStepWorm` -/

/-- Split trailing zeros from any worm `W`:
    either `AllZero W`, or `∃ z c rds rz, IsWord rds ∧ RepZero z rz ∧ App rds (consT (succ c) rz) W`. -/
theorem splitTrailingZeros {Γ : List Form} (zV cV rdsV rzV : Nat) {W : Term}
    (hz : zV < 800) (hc : cV < 800) (hrds : rdsV < 800) (hrz : rzV < 800)
    (h12 : zV ≠ cV) (h13 : zV ≠ rdsV) (h14 : zV ≠ rzV) (h23 : cV ≠ rdsV) (h24 : cV ≠ rzV) (h34 : rdsV ≠ rzV)
    (hW : TermBelow 800 W)
    (hz_W : zV ∉ W.vars) (hc_W : cV ∉ W.vars) (hrds_W : rdsV ∉ W.vars) (hrz_W : rzV ∉ W.vars)
    (hIsW : Prov Γ (IsWord W)) :
    Prov Γ (.or (AllZero W)
      (.ex zV (.ex cV (.ex rdsV (.ex rzV
        (.and (IsWord (.var rdsV))
          (.and (RepZero (.var zV) (.var rzV))
                (App (.var rdsV) (consT (.succ (.var cV)) (.var rzV)) W)))))))) := by
  let body (z c rds rz w' : Term) : Form :=
    .and (IsWord rds) (.and (RepZero z rz) (App rds (consT (.succ c) rz) w'))
  let exT (v1 v2 v3 v4 : Nat) (w' : Term) : Form :=
    .ex v1 (.ex v2 (.ex v3 (.ex v4 (body (.var v1) (.var v2) (.var v3) (.var v4) w'))))
  have hBodyB : ∀ z c rds rz w', AllBoundIn 800 906 (body z c rds rz w') := fun _ _ _ _ _ =>
    allBoundIn_and (isWord_boundIn _) (allBoundIn_and (repZero_boundIn _ _) (app_boundIn _ _ _))
  have hBodySub : ∀ z c rds rz w' x, (x < 900 ∨ 906 ≤ x) → ∀ s,
      (body z c rds rz w').subst x s = body (z.subst x s) (c.subst x s) (rds.subst x s) (rz.subst x s) (w'.subst x s) :=
    fun _ _ _ _ _ x hx _ => by
      simp only [body, Form.and, Form.subst, consT_subst, Term.subst,
        isWord_subst _ x hx, repZero_subst _ _ x hx, app_subst _ _ _ x hx]
  have hClosed : Prov [] (.all 700 (.imp (IsWord (.var 700)) (.or (AllZero (.var 700)) (exT 710 711 712 713 (.var 700))))) := by
    refine allI 700 (freshInCtx_nil _) (impI ?_)
    let Goal := Form.or (AllZero (.var 700)) (exT 710 711 712 713 (.var 700))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 627 → u ∉ Goal.freeVars := fun u hlo hhi =>
      not_mem_freeVars_or (allZero_not_free (by simp [Term.vars]; omega))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
          (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))))))))))))
    have hExR : Prov [IsWord (.var 700)] _ := rev_total 620 (by decide) (tbv 700) (by simp [Term.vars]) assumeHead
    refine exE 620 (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)) (hGNF 620 (by omega) (by omega)) hExR ?_
    let Δ1 := [Rev (.var 700) (.var 620), IsWord (.var 700)]
    have hWw : Prov Δ1 (IsWord (.var 620)) := rev_isWord (tbv 700) (tbv 620) (weakHead assumeHead) assumeHead
    have hSplit : Prov Δ1 _ := splitLeadingZeros 621 622 623 624
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (tbv 620) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) hWw
    refine orE hSplit ?_ ?_
    · exact orIL (allZero_rev (tbv 620) (tbv 700) (weakHead hWw) assumeHead
        (rev_rev (tbv 700) (tbv 620) (weakHead (weakHead assumeHead)) (weakHead assumeHead)))
    · have hFr1 : ∀ u, 621 ≤ u → u ≤ 624 → FreshInCtx u Δ1 := fun u hlo hhi =>
        freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine exE4 621 622 623 624
        (freshInCtx_cons (not_mem_freeVars_ex_self 621 _) (hFr1 621 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 622 _))) (hFr1 622 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 623 _))))) (hFr1 623 (by omega) (by omega)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 624 _))))))) (hFr1 624 (by omega) (by omega)))
        (hGNF 621 (by omega) (by omega)) (hGNF 622 (by omega) (by omega))
        (hGNF 623 (by omega) (by omega)) (hGNF 624 (by omega) (by omega)) assumeHead ?_
      let bS := Form.and (IsWord (.var 623)) (.and (RepZero (.var 621) (.var 624)) (App (.var 624) (consT (.succ (.var 622)) (.var 623)) (.var 620)))
      let Δ2 := bS :: .ex 621 (.ex 622 (.ex 623 (.ex 624 bS))) :: Δ1
      have hFr2 : ∀ u, 625 ≤ u → u ≤ 627 → FreshInCtx u Δ2 := fun u hlo hhi => by
        have hb : u ∉ bS.freeVars := not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
          (not_mem_freeVars_and (repZero_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega)))
        exact freshInCtx_cons hb (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr hb))))))))
          (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hExRds : Prov Δ2 _ := rev_total 625 (by decide) (tbv 623) (by simp [Term.vars]) (andEL assumeHead)
      refine exE 625 (hFr2 625 (by omega) (by omega)) (hGNF 625 (by omega) (by omega)) hExRds ?_
      let Δ3 := Rev (.var 623) (.var 625) :: Δ2
      have hWrds : Prov Δ3 (IsWord (.var 625)) := rev_isWord (tbv 623) (tbv 625) (andEL (weakHead assumeHead)) assumeHead
      have hExY : Prov Δ3 _ := app_total 626 (by decide) (tbv 625) (termBelow_consT (termBelow_succ (tbv 622)) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWrds
      refine exE 626 (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr2 626 (by omega) (by omega)))
        (hGNF 626 (by omega) (by omega)) hExY ?_
      let Δ4 := App (.var 625) (consT (.succ (.var 622)) .zero) (.var 626) :: Δ3
      have hWy : Prov Δ4 (IsWord (.var 626)) :=
        app_isWord (tbv 625) (termBelow_consT (termBelow_succ (tbv 622)) tb0) (tbv 626)
          (weakHead hWrds) (isWord_cons (termBelow_succ (tbv 622)) tb0 isWord_nil) assumeHead
      have hExW' : Prov Δ4 _ := app_total 627 (by decide) (tbv 626) (tbv 624) (by simp [Term.vars]) (by simp [Term.vars]) hWy
      refine exE 627 (freshInCtx_cons (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))
          (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr2 627 (by omega) (by omega))))
        (hGNF 627 (by omega) (by omega)) hExW' ?_
      let Δ5 := App (.var 626) (.var 624) (.var 627) :: Δ4
      have hRevCs : Prov Δ5 (Rev (consT (.succ (.var 622)) (.var 623)) (.var 626)) :=
        rev_cons (termBelow_succ (tbv 622)) (tbv 623) (tbv 625) (tbv 626)
          (andEL (weakHead (weakHead (weakHead assumeHead)))) (weakHead (weakHead assumeHead)) (weakHead assumeHead)
      have hRevRz : Prov Δ5 (Rev (.var 624) (.var 624)) :=
        repZero_rev (tbv 621) (tbv 624) (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))
      have hWrz : Prov Δ5 (IsWord (.var 624)) :=
        repZero_isWord (tbv 621) (tbv 624) (andEL (andER (weakHead (weakHead (weakHead assumeHead)))))
      have hRevW' : Prov Δ5 (Rev (.var 620) (.var 627)) :=
        rev_app (tbv 624) (termBelow_consT (termBelow_succ (tbv 622)) (tbv 623)) (tbv 620) (tbv 624) (tbv 626) (tbv 627)
          hWrz (isWord_cons (termBelow_succ (tbv 622)) (tbv 623) (andEL (weakHead (weakHead (weakHead assumeHead)))))
          (andER (andER (weakHead (weakHead (weakHead assumeHead))))) hRevRz hRevCs assumeHead
      have hRevW0 : Prov Δ5 (Rev (.var 620) (.var 700)) :=
        rev_rev (tbv 700) (tbv 620)
          (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))
      have hEqW : Prov Δ5 (.eq (.var 627) (.var 700)) :=
        rev_unique (tbv 620) (tbv 627) (tbv 700)
          (weakHead (weakHead (weakHead (weakHead (weakHead hWw))))) hRevW' hRevW0
      have hApFin : Prov Δ5 (App (.var 625) (consT (.succ (.var 622)) (.var 624)) (.var 700)) :=
        app_congr (to900v 625) (to900 (termBelow_consT (termBelow_succ (tbv 622)) (tbv 624))) (to900v 627)
          (to900v 625) (to900 (termBelow_consT (termBelow_succ (tbv 622)) (tbv 624))) (to900v 700)
          (eqRefl _) (eqRefl _) hEqW
          (app_assoc_800 (tbv 625) (termBelow_consT (termBelow_succ (tbv 622)) tb0) (tbv 624) (tbv 626)
            (termBelow_consT (termBelow_succ (tbv 622)) (tbv 624)) (tbv 627)
            (weakHead assumeHead) assumeHead
            (app_cons (termBelow_succ (tbv 622)) tb0 (tbv 624) (tbv 624) (app_nil (tbv 624))))
      refine orIR ?_
      refine exI 710 (.var 621) _
        (safe_of_boundIn_below (lo := 711) (hi := 906)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))
          (termBelow_var (by omega))) ?_
      simp only [Form.ex, Form.subst, show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide,
        show (713 : Nat) ≠ 710 by decide, ↓reduceIte, hBodySub _ _ _ _ _ 710 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 710 by decide]
      refine exI 711 (.var 622) _
        (safe_of_boundIn_below (lo := 712) (hi := 906)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _))))
          (termBelow_var (by omega))) ?_
      simp only [Form.subst, show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, ↓reduceIte,
        hBodySub _ _ _ _ _ 711 (Or.inl (by decide)), Term.subst,
        show (621 : Nat) ≠ 711 by decide, show (700 : Nat) ≠ 711 by decide]
      refine exI 712 (.var 625) _
        (safe_of_boundIn_below (lo := 713) (hi := 906)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))
          (termBelow_var (by omega))) ?_
      simp only [Form.subst, show (713 : Nat) ≠ 712 by decide, ↓reduceIte,
        hBodySub _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
        show (621 : Nat) ≠ 712 by decide, show (622 : Nat) ≠ 712 by decide, show (700 : Nat) ≠ 712 by decide]
      refine exI 713 (.var 624) _
        (safe_of_boundIn_below (lo := 800) (hi := 906) (hBodyB _ _ _ _ _) (termBelow_var (by omega))) ?_
      simp only [hBodySub _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (621 : Nat) ≠ 713 by decide, show (622 : Nat) ≠ 713 by decide,
        show (625 : Nat) ≠ 713 by decide, show (700 : Nat) ≠ 713 by decide]
      exact andI (weakHead (weakHead hWrds)) (andI (andEL (andER (weakHead (weakHead (weakHead assumeHead))))) hApFin)
  have hB710 : ∀ w', AllBoundIn 710 906 (.imp (IsWord w') (.or (AllZero w') (exT 710 711 712 713 w'))) := fun _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_or (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))))
  have hAt910 := allE_ge906 (lo := 710) 700 910 _ (hB710 (.var 700)) (by omega) hClosed
  simp only [exT, Form.or, Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
    show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, ↓reduceIte,
    isWord_subst _ 700 (Or.inl (by decide)), allZero_subst _ 700 (Or.inl (by decide)),
    hBodySub _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at hAt910
  have hHigh : Prov [] (.all 910 (.imp (IsWord (.var 910)) (.or (AllZero (.var 910)) (exT 911 912 913 914 (.var 910))))) := by
    refine allI 910 (freshInCtx_nil _) (impI ?_)
    have hOr : Prov [IsWord (.var 910)] (.or (AllZero (.var 910)) (exT 710 711 712 713 (.var 910))) :=
      impE (ofDerives hAt910) assumeHead
    refine orE hOr (orIL assumeHead) (orIR ?_)
    have hFr : ∀ u, 710 ≤ u → u ≤ 713 → FreshInCtx u [exT 710 711 712 713 (.var 910), IsWord (.var 910)] := fun u hlo hhi =>
      freshInCtx_cons (by
        intro hm; simp only [exT, body, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨⟨⟨h1 | h2 | h3, h713⟩, h712⟩, h711⟩, h710⟩
        · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
        · rcases repZero_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h3 with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
          · simp [Term.vars] at h; omega)
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
    have hNF : ∀ u, 710 ≤ u → u ≤ 713 → u ∉ (exT 911 912 913 914 (.var 910)).freeVars := fun u hlo hhi hm => by
      simp only [exT, body, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨⟨h1 | h2 | h3, _⟩, _⟩, _⟩, _⟩
      · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
      · rcases repZero_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h <;> omega
      · rcases app_freeVars _ _ _ u h3 with h | h | h
        · simp [Term.vars] at h; omega
        · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
        · simp [Term.vars] at h; omega
    refine exE4 710 711 712 713 (hFr 710 (by omega) (by omega)) (hFr 711 (by omega) (by omega))
      (hFr 712 (by omega) (by omega)) (hFr 713 (by omega) (by omega))
      (hNF 710 (by omega) (by omega)) (hNF 711 (by omega) (by omega))
      (hNF 712 (by omega) (by omega)) (hNF 713 (by omega) (by omega)) assumeHead ?_
    refine exI 911 (.var 710) _
      (safe_of_boundIn_below (lo := 800) (hi := 915)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))
        (termBelow_var (by omega))) ?_
    simp only [exT, Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
      show (914 : Nat) ≠ 911 by decide, ↓reduceIte, hBodySub _ _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
      show (910 : Nat) ≠ 911 by decide]
    refine exI 912 (.var 711) _
      (safe_of_boundIn_below (lo := 800) (hi := 915)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _))))
        (termBelow_var (by omega))) ?_
    simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, ↓reduceIte,
      hBodySub _ _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
      show (710 : Nat) ≠ 912 by decide, show (910 : Nat) ≠ 912 by decide]
    refine exI 913 (.var 712) _
      (safe_of_boundIn_below (lo := 800) (hi := 915)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))
        (termBelow_var (by omega))) ?_
    simp only [Form.subst, show (914 : Nat) ≠ 913 by decide, ↓reduceIte,
      hBodySub _ _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
      show (710 : Nat) ≠ 913 by decide, show (711 : Nat) ≠ 913 by decide, show (910 : Nat) ≠ 913 by decide]
    refine exI 914 (.var 713) _
      (safe_of_boundIn_below (lo := 800) (hi := 906) (hBodyB _ _ _ _ _) (termBelow_var (by omega))) ?_
    simp only [hBodySub _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst, ↓reduceIte,
      show (710 : Nat) ≠ 914 by decide, show (711 : Nat) ≠ 914 by decide,
      show (712 : Nat) ≠ 914 by decide, show (910 : Nat) ≠ 914 by decide]
    exact assumeHead
  have hB914 : AllBoundIn 800 915 (.imp (IsWord (.var 910)) (.or (AllZero (.var 910)) (exT 911 912 913 914 (.var 910)))) :=
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_or (allBoundIn_mono (by omega) (by omega) (allZero_boundIn _))
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
            (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))))
  have hI1 := allE_below (lo := 800) (hi := 915) 910 W _ hB914 hW (ofDerives (Γ := Γ) hHigh)
  simp only [exT, Form.or, Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst _ 910 (Or.inr (by decide)), allZero_subst _ 910 (Or.inr (by decide)),
    hBodySub _ _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at hI1
  have hRenClosed : Prov [] (.imp (exT 911 912 913 914 W) (exT zV cV rdsV rzV W)) := by
    refine impI ?_
    have hFr : ∀ u, 911 ≤ u → u ≤ 914 → FreshInCtx u [exT 911 912 913 914 W] := fun u hlo hhi =>
      freshInCtx_cons (by
        intro hm; simp only [exT, body, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨⟨⟨h1 | h2 | h3, h14⟩, h13⟩, h12⟩, h11⟩
        · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
        · rcases repZero_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h3 with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
          · exact termBelow_not_mem hW (by omega) h) (freshInCtx_nil _)
    have hNF : ∀ u, 911 ≤ u → u ≤ 914 → u ∉ (exT zV cV rdsV rzV W).freeVars := fun u hlo hhi hm => by
      simp only [exT, body, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨⟨⟨h1 | h2 | h3, _⟩, _⟩, _⟩, _⟩
      · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
      · rcases repZero_freeVars _ _ u h2 with h | h <;> simp [Term.vars] at h <;> omega
      · rcases app_freeVars _ _ _ u h3 with h | h | h
        · simp [Term.vars] at h; omega
        · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
        · exact termBelow_not_mem hW (by omega) h
    refine exE4 911 912 913 914
      (hFr 911 (by omega) (by omega)) (hFr 912 (by omega) (by omega))
      (hFr 913 (by omega) (by omega)) (hFr 914 (by omega) (by omega))
      (hNF 911 (by omega) (by omega)) (hNF 912 (by omega) (by omega))
      (hNF 913 (by omega) (by omega)) (hNF 914 (by omega) (by omega)) assumeHead ?_
    refine exI zV (.var 911) _
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))))
        (termOutside_var_ge (by omega))) ?_
    simp only [exT, Form.ex, Form.subst, Ne.symm h12, Ne.symm h13, Ne.symm h14, ↓reduceIte,
      hBodySub _ _ _ _ _ zV (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free W zV (.var 911) hz_W]
    refine exI cV (.var 912) _
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _))))
        (termOutside_var_ge (by omega))) ?_
    simp only [Form.subst, Ne.symm h23, Ne.symm h24, show (911 : Nat) ≠ cV by omega, ↓reduceIte,
      hBodySub _ _ _ _ _ cV (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free W cV (.var 912) hc_W]
    refine exI rdsV (.var 913) _
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _)))
        (termOutside_var_ge (by omega))) ?_
    simp only [Form.subst, Ne.symm h34, show (911 : Nat) ≠ rdsV by omega, show (912 : Nat) ≠ rdsV by omega, ↓reduceIte,
      hBodySub _ _ _ _ _ rdsV (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free W rdsV (.var 913) hrds_W]
    refine exI rzV (.var 914) _
      (safe_of_boundIn_outside (lo := 800) (hi := 906) (hBodyB _ _ _ _ _) (termOutside_var_ge (by omega))) ?_
    simp only [hBodySub _ _ _ _ _ rzV (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (911 : Nat) ≠ rzV by omega, show (912 : Nat) ≠ rzV by omega, show (913 : Nat) ≠ rzV by omega,
      term_subst_of_not_free W rzV (.var 914) hrz_W]
    exact assumeHead
  exact orE (impE hI1 hIsW) (orIL assumeHead) (orIR (impE (ofDerives hRenClosed) assumeHead))

private theorem not_mem_freeVars_lt {u : Nat} {a b : Term} (ha : u ∉ a.vars) (hb : u ∉ b.vars) :
    u ∉ (Form.lt a b).freeVars := by
  intro hm; simp only [Form.freeVars, List.mem_append] at hm
  exact hm.elim ha hb

private theorem not_mem_freeVars_le {u : Nat} {a b : Term} (ha : u ∉ a.vars) (hb : u ∉ b.vars) :
    u ∉ (Form.le a b).freeVars :=
  not_mem_freeVars_lt ha (by simpa [Term.vars] using hb)

private theorem allE_outside {Γ : List Form} {lo hi : Nat} (x : Nat) (t : Term) (φ : Form)
    (hB : AllBoundIn lo hi φ) (ht : TermOutside lo hi t) (h : Prov Γ (.all x φ)) :
    Prov Γ (φ.subst x t) :=
  allE x t φ (safe_of_boundIn_outside hB ht) h

private def exMany : List Nat → Form → Form
  | [], φ => φ
  | v :: vs, φ => .ex v (exMany vs φ)

private theorem not_mem_freeVars_exMany : ∀ (vs : List Nat) (φ : Form) {u : Nat}, u ∈ vs → u ∉ (exMany vs φ).freeVars
  | [], _, _, h => nomatch h
  | v :: vs, φ, u, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact not_mem_freeVars_ex_self u _
    · exact not_mem_freeVars_ex (Or.inr (not_mem_freeVars_exMany vs φ h))

private theorem exE_many {Γ : List Form} {G : Form} : ∀ (vs : List Nat) (φ : Form),
    (∀ v ∈ vs, FreshInCtx v Γ) → (∀ v ∈ vs, v ∉ G.freeVars) →
    Prov Γ (exMany vs φ) → Prov (φ :: Γ) G → Prov Γ G
  | [], _, _, _, h, hk => cut h hk
  | v :: vs, φ, hFr, hNF, h, hk =>
    exE v (hFr v (List.mem_cons_self ..)) (hNF v (List.mem_cons_self ..)) h <|
      exE_many vs φ
        (fun u hu => freshInCtx_cons (not_mem_freeVars_exMany vs φ hu) (hFr u (List.mem_cons_of_mem _ hu)))
        (fun u hu => hNF u (List.mem_cons_of_mem _ hu))
        assumeHead
        (weakSub (fun f hf => by
          simp only [List.mem_cons] at hf ⊢
          rcases hf with rfl | hf
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hf)) hk)

/-- Reverse of `HeadLe`: if `Rev older rold` and `HeadLe c older` (with `IsWord older`),
    then either `rold = 0`, or `∃ rold0 b, IsWord rold0 ∧ b ≤ c ∧ App rold0 (consT b 0) rold`. -/
theorem rev_headLe_cases {Γ : List Form} (r0V bV : Nat) {c older rold : Term}
    (hr0 : r0V < 800) (hb : bV < 800) (hne : r0V ≠ bV)
    (hc : TermBelow 800 c) (ho : TermBelow 800 older) (hr : TermBelow 800 rold)
    (hr0_nf : r0V ∉ c.vars ∧ r0V ∉ older.vars ∧ r0V ∉ rold.vars)
    (hb_nf : bV ∉ c.vars ∧ bV ∉ older.vars ∧ bV ∉ rold.vars)
    (hWo : Prov Γ (IsWord older)) (hRev : Prov Γ (Rev older rold)) (hHL : Prov Γ (HeadLe c older)) :
    Prov Γ (.or (.eq rold .zero)
      (.ex r0V (.ex bV (.and (IsWord (.var r0V))
        (.and (.le (.var bV) c) (App (.var r0V) (consT (.var bV) .zero) rold)))))) := by
  let body (c' rold' r0' b' : Term) : Form :=
    .and (IsWord r0') (.and (.le b' c') (App r0' (consT b' .zero) rold'))
  let ex2 (v1 v2 : Nat) (c' rold' : Term) : Form :=
    .ex v1 (.ex v2 (body c' rold' (.var v1) (.var v2)))
  have hBodyB : ∀ c' rold' r0' b', AllBoundIn 800 906 (body c' rold' r0' b') := fun _ _ _ _ =>
    allBoundIn_and (isWord_boundIn _) (allBoundIn_and (allBoundIn_le _ _ _ _) (app_boundIn _ _ _))
  have hBodySub : ∀ c' rold' r0' b' x, (x < 900 ∨ 906 ≤ x) → ∀ s,
      (body c' rold' r0' b').subst x s = body (c'.subst x s) (rold'.subst x s) (r0'.subst x s) (b'.subst x s) :=
    fun _ _ _ _ x hx _ => by
      simp only [body, Form.and, Form.le, Form.subst, consT_subst, Term.subst,
        isWord_subst _ x hx, app_subst _ _ _ x hx]
  have hClosed : Prov [] (.all 700 (.all 701 (.all 702
      (.imp (IsWord (.var 701)) (.imp (Rev (.var 701) (.var 702)) (.imp (HeadLe (.var 700) (.var 701))
        (.or (.eq (.var 702) .zero) (ex2 710 711 (.var 700) (.var 702))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
      (impI (impI (impI ?_)))))
    let Δ0 := [HeadLe (.var 700) (.var 701), Rev (.var 701) (.var 702), IsWord (.var 701)]
    let G0 := Form.or (.eq (.var 702) .zero) (ex2 710 711 (.var 700) (.var 702))
    have hFr : ∀ u, 620 ≤ u → u ≤ 622 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (headLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hGNF : ∀ u, 620 ≤ u → u ≤ 622 → u ∉ G0.freeVars := fun u hlo hhi =>
      not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
          (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega))
            (not_mem_freeVars_and (not_mem_freeVars_le (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))))))))
    refine isWord_cases 620 621 (by decide) (by decide) (by decide) (tbv 701)
      (by simp [Term.vars]) (by simp [Term.vars])
      (hFr 620 (by omega) (by omega)) (hFr 621 (by omega) (by omega))
      (hGNF 620 (by omega) (by omega)) (hGNF 621 (by omega) (by omega))
      (weakHead (weakHead assumeHead)) ?_ ?_
    · have hRev0 : Prov (.eq (.var 701) .zero :: Δ0) (Rev .zero (.var 702)) :=
        rev_congr (to900v 701) (to900v 702) (to900 tb0) (to900v 702) assumeHead (eqRefl _) (weakHead (weakHead assumeHead))
      exact orIL (rev_unique tb0 (tbv 702) tb0 isWord_nil hRev0 rev_nil)
    · let bC := Form.and (.eq (.var 701) (consT (.var 620) (.var 621))) (IsWord (.var 621))
      let Δ1 := bC :: Δ0
      have hHLc : Prov Δ1 (HeadLe (.var 700) (consT (.var 620) (.var 621))) :=
        headLe_congr (to900v 700) (to900v 701) (to900v 700) (to900 (termBelow_consT (tbv 620) (tbv 621)))
          (eqRefl _) (andEL assumeHead) (weakHead assumeHead)
      have hLe : Prov Δ1 (.le (.var 620) (.var 700)) :=
        headLe_elim_cons (tbv 700) (tbv 620) (tbv 621) hHLc
      have hExR : Prov Δ1 _ := rev_total 622 (by decide) (tbv 621) (by simp [Term.vars]) (andER assumeHead)
      refine exE 622
        (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
          (hFr 622 (by omega) (by omega)))
        (hGNF 622 (by omega) (by omega)) hExR ?_
      let Δ2 := Rev (.var 621) (.var 622) :: Δ1
      have hWr0 : Prov Δ2 (IsWord (.var 622)) :=
        rev_isWord (tbv 621) (tbv 622) (andER (weakHead assumeHead)) assumeHead
      have hExAp : Prov Δ2 _ := app_total 623 (by decide) (tbv 622) (termBelow_consT (tbv 620) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWr0
      have hFr623 : FreshInCtx 623 Δ2 :=
        freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))) (isWord_not_free (by simp [Term.vars])))
            (freshInCtx_cons (headLe_not_free (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars]))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
      have hGNF623 : 623 ∉ G0.freeVars :=
        not_mem_freeVars_or (not_mem_freeVars_eq_pair (by simp [Term.vars]) (by simp [Term.vars]))
          (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr
            (not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]))
              (not_mem_freeVars_and (not_mem_freeVars_le (by simp [Term.vars]) (by simp [Term.vars]))
                (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]))))))))
      refine exE 623 hFr623 hGNF623 hExAp ?_
      let Δ3 := App (.var 622) (consT (.var 620) .zero) (.var 623) :: Δ2
      have hRev1 : Prov Δ3 (Rev (consT (.var 620) (.var 621)) (.var 623)) :=
        rev_cons (tbv 620) (tbv 621) (tbv 622) (tbv 623) (andER (weakHead (weakHead assumeHead))) (weakHead assumeHead) assumeHead
      have hRev2 : Prov Δ3 (Rev (consT (.var 620) (.var 621)) (.var 702)) :=
        rev_congr (to900v 701) (to900v 702) (to900 (termBelow_consT (tbv 620) (tbv 621))) (to900v 702)
          (andEL (weakHead (weakHead assumeHead))) (eqRefl _) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hEq : Prov Δ3 (.eq (.var 623) (.var 702)) :=
        rev_unique (termBelow_consT (tbv 620) (tbv 621)) (tbv 623) (tbv 702)
          (isWord_cons (tbv 620) (tbv 621) (andER (weakHead (weakHead assumeHead)))) hRev1 hRev2
      have hAp702 : Prov Δ3 (App (.var 622) (consT (.var 620) .zero) (.var 702)) :=
        app_congr (to900v 622) (to900 (termBelow_consT (tbv 620) tb0)) (to900v 623)
          (to900v 622) (to900 (termBelow_consT (tbv 620) tb0)) (to900v 702) (eqRefl _) (eqRefl _) hEq assumeHead
      refine orIR ?_
      refine exI 710 (.var 622) _
        (safe_of_boundIn_below (lo := 711) (hi := 906)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _)))
          (termBelow_var (by omega))) ?_
      simp only [Form.ex, Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte,
        hBodySub _ _ _ _ 710 (Or.inl (by decide)), Term.subst,
        show (700 : Nat) ≠ 710 by decide, show (702 : Nat) ≠ 710 by decide]
      refine exI 711 (.var 620) _
        (safe_of_boundIn_below (lo := 800) (hi := 906) (hBodyB _ _ _ _) (termBelow_var (by omega))) ?_
      simp only [hBodySub _ _ _ _ 711 (Or.inl (by decide)), Term.subst, ↓reduceIte,
        show (622 : Nat) ≠ 711 by decide, show (700 : Nat) ≠ 711 by decide, show (702 : Nat) ≠ 711 by decide]
      exact andI (weakHead hWr0) (andI (weakHead (weakHead hLe)) hAp702)
  have hB710 : ∀ a b d, AllBoundIn 710 906
      (.imp (IsWord b) (.imp (Rev b d) (.imp (HeadLe a b) (.or (.eq d .zero) (ex2 710 711 a d))))) := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rev_boundIn _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (headLe_boundIn _ _))
          (allBoundIn_or (allBoundIn_eq _ _ _ _)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _)))))))
  have e1 := allE_ge906 (lo := 701) 700 910 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB710 _ _ _)))) (by omega) hClosed
  simp only [ex2, Form.or, Form.ex, Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide,
    show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
    isWord_subst _ 700 (Or.inl (by decide)), rev_subst _ _ 700 (Or.inl (by decide)),
    headLe_subst _ _ 700 (Or.inl (by decide)), hBodySub _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at e1
  have e2 := allE_ge906 (lo := 702) 701 911 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB710 _ _ _))) (by omega) e1
  simp only [ex2, Form.or, Form.ex, Form.subst, show (702 : Nat) ≠ 701 by decide, show (710 : Nat) ≠ 701 by decide,
    show (711 : Nat) ≠ 701 by decide, show (910 : Nat) ≠ 701 by decide, ↓reduceIte,
    isWord_subst _ 701 (Or.inl (by decide)), rev_subst _ _ 701 (Or.inl (by decide)),
    headLe_subst _ _ 701 (Or.inl (by decide)), hBodySub _ _ _ _ 701 (Or.inl (by decide)), Term.subst] at e2
  have e3 := allE_ge906 (lo := 710) 702 912 _ (hB710 _ _ _) (by omega) e2
  simp only [ex2, Form.or, Form.ex, Form.subst, show (710 : Nat) ≠ 702 by decide, show (711 : Nat) ≠ 702 by decide,
    show (910 : Nat) ≠ 702 by decide, show (911 : Nat) ≠ 702 by decide, ↓reduceIte,
    isWord_subst _ 702 (Or.inl (by decide)), rev_subst _ _ 702 (Or.inl (by decide)),
    headLe_subst _ _ 702 (Or.inl (by decide)), hBodySub _ _ _ _ 702 (Or.inl (by decide)), Term.subst] at e3
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912
      (.imp (IsWord (.var 911)) (.imp (Rev (.var 911) (.var 912)) (.imp (HeadLe (.var 910) (.var 911))
        (.or (.eq (.var 912) .zero) (ex2 913 914 (.var 910) (.var 912))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _)
      (impI (impI (impI ?_)))))
    have hOr : Prov [HeadLe (.var 910) (.var 911), Rev (.var 911) (.var 912), IsWord (.var 911)]
        (.or (.eq (.var 912) .zero) (ex2 710 711 (.var 910) (.var 912))) :=
      impE (impE (impE (ofDerives e3) (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead
    refine orE hOr (orIL assumeHead) (orIR ?_)
    have hFr : ∀ u, 710 ≤ u → u ≤ 711 → FreshInCtx u [ex2 710 711 (.var 910) (.var 912), HeadLe (.var 910) (.var 911), Rev (.var 911) (.var 912), IsWord (.var 911)] := fun u hlo hhi =>
      freshInCtx_cons (by
        intro hm; simp only [ex2, body, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨h1 | h2 | h3, h711⟩, h710⟩
        · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
        · simp [Term.vars] at h2; omega
        · rcases app_freeVars _ _ _ u h3 with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]) h
          · simp [Term.vars] at h; omega)
        (freshInCtx_cons (headLe_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hNF : ∀ u, 710 ≤ u → u ≤ 711 → u ∉ (ex2 913 914 (.var 910) (.var 912)).freeVars := fun u hlo hhi hm => by
      simp only [ex2, body, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨h1 | h2 | h3, _⟩, _⟩
      · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
      · simp [Term.vars] at h2; omega
      · rcases app_freeVars _ _ _ u h3 with h | h | h
        · simp [Term.vars] at h; omega
        · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]) h
        · simp [Term.vars] at h; omega
    refine exE2 710 711 (hFr 710 (by omega) (by omega)) (hFr 711 (by omega) (by omega))
      (hNF 710 (by omega) (by omega)) (hNF 711 (by omega) (by omega)) assumeHead ?_
    refine exI 913 (.var 710) _
      (safe_of_boundIn_below (lo := 800) (hi := 915)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _)))
        (termBelow_var (by omega))) ?_
    simp only [ex2, Form.ex, Form.subst, show (914 : Nat) ≠ 913 by decide, ↓reduceIte,
      hBodySub _ _ _ _ 913 (Or.inr (by decide)), Term.subst,
      show (910 : Nat) ≠ 913 by decide, show (912 : Nat) ≠ 913 by decide]
    refine exI 914 (.var 711) _
      (safe_of_boundIn_below (lo := 800) (hi := 906) (hBodyB _ _ _ _) (termBelow_var (by omega))) ?_
    simp only [hBodySub _ _ _ _ 914 (Or.inr (by decide)), Term.subst, ↓reduceIte,
      show (710 : Nat) ≠ 914 by decide, show (910 : Nat) ≠ 914 by decide, show (912 : Nat) ≠ 914 by decide]
    exact assumeHead
  have hB914 : ∀ a b d, AllBoundIn 800 915
      (.imp (IsWord b) (.imp (Rev b d) (.imp (HeadLe a b) (.or (.eq d .zero) (ex2 913 914 a d))))) := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (rev_boundIn _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (headLe_boundIn _ _))
          (allBoundIn_or (allBoundIn_eq _ _ _ _)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _)))))))
  have i1 := allE_below (lo := 800) (hi := 915) 910 c _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB914 _ _ _))) hc (ofDerives (Γ := Γ) hHigh)
  simp only [ex2, Form.or, Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst _ 910 (Or.inr (by decide)), rev_subst _ _ 910 (Or.inr (by decide)),
    headLe_subst _ _ 910 (Or.inr (by decide)), hBodySub _ _ _ _ 910 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 915) 911 older _
    (allBoundIn_all (by omega) (by omega) (hB914 _ _ _)) ho i1
  simp only [ex2, Form.or, Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide,
    show (914 : Nat) ≠ 911 by decide, ↓reduceIte,
    isWord_subst _ 911 (Or.inr (by decide)), rev_subst _ _ 911 (Or.inr (by decide)),
    headLe_subst _ _ 911 (Or.inr (by decide)), hBodySub _ _ _ _ 911 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free c 911 older (termBelow_not_mem hc (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 915) 912 rold _ (hB914 _ _ _) hr i2
  simp only [ex2, Form.or, Form.ex, Form.subst, show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, ↓reduceIte,
    isWord_subst _ 912 (Or.inr (by decide)), rev_subst _ _ 912 (Or.inr (by decide)),
    headLe_subst _ _ 912 (Or.inr (by decide)), hBodySub _ _ _ _ 912 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free c 912 rold (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free older 912 rold (termBelow_not_mem ho (by omega))] at i3
  have hRenClosed : Prov [] (.imp (ex2 913 914 c rold) (ex2 r0V bV c rold)) := by
    refine impI ?_
    have hFr : ∀ u, 913 ≤ u → u ≤ 914 → FreshInCtx u [ex2 913 914 c rold] := fun u hlo hhi =>
      freshInCtx_cons (by
        intro hm; simp only [ex2, body, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨h1 | h2 | h3, h14⟩, h13⟩
        · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
        · rcases h2 with h | h
          · simp [Term.vars] at h; omega
          · exact termBelow_not_mem hc (by omega) h
        · rcases app_freeVars _ _ _ u h3 with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]) h
          · exact termBelow_not_mem hr (by omega) h) (freshInCtx_nil _)
    have hNF : ∀ u, 913 ≤ u → u ≤ 914 → u ∉ (ex2 r0V bV c rold).freeVars := fun u hlo hhi hm => by
      simp only [ex2, body, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
      rcases hm with ⟨⟨h1 | h2 | h3, _⟩, _⟩
      · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
      · rcases h2 with h | h
        · simp [Term.vars] at h; omega
        · exact termBelow_not_mem hc (by omega) h
      · rcases app_freeVars _ _ _ u h3 with h | h | h
        · simp [Term.vars] at h; omega
        · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]) h
        · exact termBelow_not_mem hr (by omega) h
    refine exE2 913 914 (hFr 913 (by omega) (by omega)) (hFr 914 (by omega) (by omega))
      (hNF 913 (by omega) (by omega)) (hNF 914 (by omega) (by omega)) assumeHead ?_
    refine exI r0V (.var 913) _
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _)))
        (termOutside_var_ge (by omega))) ?_
    simp only [ex2, Form.ex, Form.subst, Ne.symm hne, ↓reduceIte,
      hBodySub _ _ _ _ r0V (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free c r0V (.var 913) hr0_nf.1,
      term_subst_of_not_free rold r0V (.var 913) hr0_nf.2.2]
    refine exI bV (.var 914) _
      (safe_of_boundIn_outside (lo := 800) (hi := 906) (hBodyB _ _ _ _) (termOutside_var_ge (by omega))) ?_
    simp only [hBodySub _ _ _ _ bV (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (913 : Nat) ≠ bV by omega,
      term_subst_of_not_free c bV (.var 914) hb_nf.1,
      term_subst_of_not_free rold bV (.var 914) hb_nf.2.2]
    exact assumeHead
  exact orE (impE (impE (impE i3 hWo) hRev) hHL) (orIL assumeHead) (orIR (impE (ofDerives hRenClosed) assumeHead))

/-! ## 3. `CandStepWorm`: Canonical One-Step Worm Transition Relation -/

/-- Unquantified body of one canonical Stair28 worm step `W ↦ WNext`. -/
def candStepBody (W WNext z c rds rold highsRev B rz pred tsc cand bsum bsz rpad older : Term) : Form :=
  .and (IsWord older)
  (.and (IsWord highsRev)
  (.and (Rev older rold)
  (.and (HeadLe c older)
  (.and (AllGt c highsRev)
  (.and (RepZero z rz)
  (.and (App rold highsRev rds)
  (.and (App rds (consT (.succ c) rz) W)
  (.and (App highsRev (consT c .zero) B)
  (.and (App rold B pred)
  (.and (TruncStreamCycle B B (.succ z) tsc)
  (.and (App pred tsc cand)
  (.and (SumSize B bsum bsz)
  (.and (RepZero bsum rpad)
        (App cand rpad WNext))))))))))))))

/-- Canonical one-step worm transition `CandStepWorm W WNext` with binders `920..933`:
    `W = rds ++ [c+1] ++ 0^z`, `rds = rold ++ highsRev`, `Rev older rold ∧ HeadLe c older`,
    `AllGt c highsRev`, `B = highsRev ++ [c]`, `pred = rold ++ B`,
    `tsc = TruncStreamCycle B B (z+1)`, `cand = pred ++ tsc`, `WNext = cand ++ 0^{B.sum}`. -/
def CandStepWorm (W WNext : Term) : Form :=
  .ex 920 (.ex 921 (.ex 922 (.ex 923 (.ex 924 (.ex 925 (.ex 926
    (.ex 927 (.ex 928 (.ex 929 (.ex 930 (.ex 931 (.ex 932 (.ex 933
      (candStepBody W WNext (.var 920) (.var 921) (.var 922) (.var 923) (.var 924) (.var 925)
        (.var 926) (.var 927) (.var 928) (.var 929) (.var 930) (.var 931) (.var 932) (.var 933)))))))))))))))

theorem candStepBody_boundIn (W WNext z c rds rold highsRev B rz pred tsc cand bsum bsz rpad older : Term) :
    AllBoundIn 800 906 (candStepBody W WNext z c rds rold highsRev B rz pred tsc cand bsum bsz rpad older) :=
  allBoundIn_and (isWord_boundIn _)
  (allBoundIn_and (isWord_boundIn _)
  (allBoundIn_and (rev_boundIn _ _)
  (allBoundIn_and (headLe_boundIn _ _)
  (allBoundIn_and (allGt_boundIn _ _)
  (allBoundIn_and (repZero_boundIn _ _)
  (allBoundIn_and (app_boundIn _ _ _)
  (allBoundIn_and (app_boundIn _ _ _)
  (allBoundIn_and (app_boundIn _ _ _)
  (allBoundIn_and (app_boundIn _ _ _)
  (allBoundIn_and (tsc_boundIn _ _ _ _)
  (allBoundIn_and (app_boundIn _ _ _)
  (allBoundIn_and (sumSize_boundIn _ _ _)
  (allBoundIn_and (repZero_boundIn _ _)
                  (app_boundIn _ _ _))))))))))))))

theorem candStepBody_subst (W WNext z c rds rold highsRev B rz pred tsc cand bsum bsz rpad older : Term)
    (v : Nat) (hv : v < 900 ∨ 906 ≤ v) (s : Term) :
    (candStepBody W WNext z c rds rold highsRev B rz pred tsc cand bsum bsz rpad older).subst v s =
      candStepBody (W.subst v s) (WNext.subst v s) (z.subst v s) (c.subst v s)
        (rds.subst v s) (rold.subst v s) (highsRev.subst v s) (B.subst v s)
        (rz.subst v s) (pred.subst v s) (tsc.subst v s) (cand.subst v s)
        (bsum.subst v s) (bsz.subst v s) (rpad.subst v s) (older.subst v s) := by
  simp only [candStepBody, Form.and, Form.subst, consT_subst, Term.subst,
    isWord_subst _ v hv, rev_subst _ _ v hv, headLe_subst _ _ v hv, allGt_subst _ _ v hv,
    repZero_subst _ _ v hv, app_subst _ _ _ v hv, tsc_subst _ _ _ _ v hv, sumSize_subst _ _ _ v hv]

theorem candStepWorm_boundIn (W WNext : Term) : AllBoundIn 800 934 (CandStepWorm W WNext) := by
  unfold CandStepWorm
  repeat' apply allBoundIn_ex (by omega) (by omega)
  exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)

theorem candStepWorm_freeVars (W WNext : Term) (u : Nat)
    (h : u ∈ (CandStepWorm W WNext).freeVars) : u ∈ W.vars ∨ u ∈ WNext.vars := by
  unfold CandStepWorm candStepBody at h
  simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, h33⟩, h32⟩, h31⟩, h30⟩, h29⟩, h28⟩, h27⟩, h26⟩, h25⟩, h24⟩, h23⟩, h22⟩, h21⟩, h20⟩
  rcases hB with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
  · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
  · rcases rev_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
  · rcases headLe_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
  · rcases allGt_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
  · rcases repZero_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
  · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
  · rcases app_freeVars _ _ _ u h with h | h | h
    · simp [Term.vars] at h; omega
    · exfalso; exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
    · exact Or.inl h
  · rcases app_freeVars _ _ _ u h with h | h | h
    · simp [Term.vars] at h; omega
    · exfalso; exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]) h
    · simp [Term.vars] at h; omega
  · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
  · rcases tsc_freeVars _ _ _ _ u h with h | h | h | h <;> simp [Term.vars] at h <;> omega
  · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
  · rcases sumSize_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
  · rcases repZero_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
  · rcases app_freeVars _ _ _ u h with h | h | h
    · simp [Term.vars] at h; omega
    · simp [Term.vars] at h; omega
    · exact Or.inr h

theorem candStepWorm_not_free {W WNext : Term} {u : Nat} (h1 : u ∉ W.vars) (h2 : u ∉ WNext.vars) :
    u ∉ (CandStepWorm W WNext).freeVars := fun hm =>
  (candStepWorm_freeVars W WNext u hm).elim h1 h2

theorem candStepWorm_subst (W WNext : Term) (v : Nat)
    (hv : v < 900 ∨ (906 ≤ v ∧ v < 920) ∨ 934 ≤ v) (s : Term) :
    (CandStepWorm W WNext).subst v s = CandStepWorm (W.subst v s) (WNext.subst v s) := by
  have hv' : v < 900 ∨ 906 ≤ v := by omega
  have hne : ∀ k, 920 ≤ k → k ≤ 933 → k ≠ v := fun k h1 h2 => by omega
  unfold CandStepWorm
  simp only [Form.ex, Form.subst,
    hne 920 (by omega) (by omega), hne 921 (by omega) (by omega), hne 922 (by omega) (by omega),
    hne 923 (by omega) (by omega), hne 924 (by omega) (by omega), hne 925 (by omega) (by omega),
    hne 926 (by omega) (by omega), hne 927 (by omega) (by omega), hne 928 (by omega) (by omega),
    hne 929 (by omega) (by omega), hne 930 (by omega) (by omega), hne 931 (by omega) (by omega),
    hne 932 (by omega) (by omega), hne 933 (by omega) (by omega), ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v hv', Term.subst]

theorem candStepWorm_intro {Γ : List Form}
    {W WNext z c rds rold highsRev B rz pred tsc cand bsum bsz rpad older : Term}
    (hW : TermBelow 800 W) (hWN : TermBelow 800 WNext)
    (hz : TermBelow 800 z) (hc : TermBelow 800 c) (hrds : TermBelow 800 rds)
    (hrold : TermBelow 800 rold) (hhr : TermBelow 800 highsRev) (hB : TermBelow 800 B)
    (hrz : TermBelow 800 rz) (hpred : TermBelow 800 pred) (htsc : TermBelow 800 tsc)
    (hcand : TermBelow 800 cand) (hbsum : TermBelow 800 bsum) (hbsz : TermBelow 800 bsz)
    (hrpad : TermBelow 800 rpad) (holder : TermBelow 800 older)
    (hBody : Prov Γ (candStepBody W WNext z c rds rold highsRev B rz pred tsc cand bsum bsz rpad older)) :
    Prov Γ (CandStepWorm W WNext) := by
  have hNF : ∀ {t : Term} (k : Nat) (s : Term) (ht : TermBelow 800 t) (hk : 800 ≤ k), t.subst k s = t :=
    fun k s ht hk => term_subst_of_not_free _ k s (termBelow_not_mem ht hk)
  unfold CandStepWorm
  refine exI 920 z _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hz) ?_
  simp only [Form.ex, Form.subst, show (921 : Nat) ≠ 920 by decide, show (922 : Nat) ≠ 920 by decide,
    show (923 : Nat) ≠ 920 by decide, show (924 : Nat) ≠ 920 by decide, show (925 : Nat) ≠ 920 by decide,
    show (926 : Nat) ≠ 920 by decide, show (927 : Nat) ≠ 920 by decide, show (928 : Nat) ≠ 920 by decide,
    show (929 : Nat) ≠ 920 by decide, show (930 : Nat) ≠ 920 by decide, show (931 : Nat) ≠ 920 by decide,
    show (932 : Nat) ≠ 920 by decide, show (933 : Nat) ≠ 920 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 920 (Or.inr (by decide)), Term.subst,
    hNF 920 z hW (by omega), hNF 920 z hWN (by omega)]
  refine exI 921 c _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hc) ?_
  simp only [Form.subst, show (922 : Nat) ≠ 921 by decide, show (923 : Nat) ≠ 921 by decide,
    show (924 : Nat) ≠ 921 by decide, show (925 : Nat) ≠ 921 by decide, show (926 : Nat) ≠ 921 by decide,
    show (927 : Nat) ≠ 921 by decide, show (928 : Nat) ≠ 921 by decide, show (929 : Nat) ≠ 921 by decide,
    show (930 : Nat) ≠ 921 by decide, show (931 : Nat) ≠ 921 by decide, show (932 : Nat) ≠ 921 by decide,
    show (933 : Nat) ≠ 921 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 921 (Or.inr (by decide)), Term.subst,
    hNF 921 c hW (by omega), hNF 921 c hWN (by omega), hNF 921 c hz (by omega)]
  refine exI 922 rds _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hrds) ?_
  simp only [Form.subst, show (923 : Nat) ≠ 922 by decide, show (924 : Nat) ≠ 922 by decide,
    show (925 : Nat) ≠ 922 by decide, show (926 : Nat) ≠ 922 by decide, show (927 : Nat) ≠ 922 by decide,
    show (928 : Nat) ≠ 922 by decide, show (929 : Nat) ≠ 922 by decide, show (930 : Nat) ≠ 922 by decide,
    show (931 : Nat) ≠ 922 by decide, show (932 : Nat) ≠ 922 by decide, show (933 : Nat) ≠ 922 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 922 (Or.inr (by decide)), Term.subst,
    hNF 922 rds hW (by omega), hNF 922 rds hWN (by omega), hNF 922 rds hz (by omega), hNF 922 rds hc (by omega)]
  refine exI 923 rold _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hrold) ?_
  simp only [Form.subst, show (924 : Nat) ≠ 923 by decide, show (925 : Nat) ≠ 923 by decide,
    show (926 : Nat) ≠ 923 by decide, show (927 : Nat) ≠ 923 by decide, show (928 : Nat) ≠ 923 by decide,
    show (929 : Nat) ≠ 923 by decide, show (930 : Nat) ≠ 923 by decide, show (931 : Nat) ≠ 923 by decide,
    show (932 : Nat) ≠ 923 by decide, show (933 : Nat) ≠ 923 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 923 (Or.inr (by decide)), Term.subst,
    hNF 923 rold hW (by omega), hNF 923 rold hWN (by omega), hNF 923 rold hz (by omega), hNF 923 rold hc (by omega), hNF 923 rold hrds (by omega)]
  refine exI 924 highsRev _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hhr) ?_
  simp only [Form.subst, show (925 : Nat) ≠ 924 by decide, show (926 : Nat) ≠ 924 by decide,
    show (927 : Nat) ≠ 924 by decide, show (928 : Nat) ≠ 924 by decide, show (929 : Nat) ≠ 924 by decide,
    show (930 : Nat) ≠ 924 by decide, show (931 : Nat) ≠ 924 by decide, show (932 : Nat) ≠ 924 by decide,
    show (933 : Nat) ≠ 924 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 924 (Or.inr (by decide)), Term.subst,
    hNF 924 highsRev hW (by omega), hNF 924 highsRev hWN (by omega), hNF 924 highsRev hz (by omega), hNF 924 highsRev hc (by omega), hNF 924 highsRev hrds (by omega), hNF 924 highsRev hrold (by omega)]
  refine exI 925 B _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hB) ?_
  simp only [Form.subst, show (926 : Nat) ≠ 925 by decide, show (927 : Nat) ≠ 925 by decide,
    show (928 : Nat) ≠ 925 by decide, show (929 : Nat) ≠ 925 by decide, show (930 : Nat) ≠ 925 by decide,
    show (931 : Nat) ≠ 925 by decide, show (932 : Nat) ≠ 925 by decide, show (933 : Nat) ≠ 925 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 925 (Or.inr (by decide)), Term.subst,
    hNF 925 B hW (by omega), hNF 925 B hWN (by omega), hNF 925 B hz (by omega), hNF 925 B hc (by omega), hNF 925 B hrds (by omega),
    hNF 925 B hrold (by omega), hNF 925 B hhr (by omega)]
  refine exI 926 rz _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hrz) ?_
  simp only [Form.subst, show (927 : Nat) ≠ 926 by decide, show (928 : Nat) ≠ 926 by decide,
    show (929 : Nat) ≠ 926 by decide, show (930 : Nat) ≠ 926 by decide, show (931 : Nat) ≠ 926 by decide,
    show (932 : Nat) ≠ 926 by decide, show (933 : Nat) ≠ 926 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 926 (Or.inr (by decide)), Term.subst,
    hNF 926 rz hW (by omega), hNF 926 rz hWN (by omega), hNF 926 rz hz (by omega), hNF 926 rz hc (by omega), hNF 926 rz hrds (by omega),
    hNF 926 rz hrold (by omega), hNF 926 rz hhr (by omega), hNF 926 rz hB (by omega)]
  refine exI 927 pred _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hpred) ?_
  simp only [Form.subst, show (928 : Nat) ≠ 927 by decide, show (929 : Nat) ≠ 927 by decide,
    show (930 : Nat) ≠ 927 by decide, show (931 : Nat) ≠ 927 by decide, show (932 : Nat) ≠ 927 by decide,
    show (933 : Nat) ≠ 927 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 927 (Or.inr (by decide)), Term.subst,
    hNF 927 pred hW (by omega), hNF 927 pred hWN (by omega), hNF 927 pred hz (by omega), hNF 927 pred hc (by omega), hNF 927 pred hrds (by omega),
    hNF 927 pred hrold (by omega), hNF 927 pred hhr (by omega), hNF 927 pred hB (by omega), hNF 927 pred hrz (by omega)]
  refine exI 928 tsc _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) htsc) ?_
  simp only [Form.subst, show (929 : Nat) ≠ 928 by decide, show (930 : Nat) ≠ 928 by decide,
    show (931 : Nat) ≠ 928 by decide, show (932 : Nat) ≠ 928 by decide, show (933 : Nat) ≠ 928 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 928 (Or.inr (by decide)), Term.subst,
    hNF 928 tsc hW (by omega), hNF 928 tsc hWN (by omega), hNF 928 tsc hz (by omega), hNF 928 tsc hc (by omega), hNF 928 tsc hrds (by omega),
    hNF 928 tsc hrold (by omega), hNF 928 tsc hhr (by omega), hNF 928 tsc hB (by omega), hNF 928 tsc hrz (by omega), hNF 928 tsc hpred (by omega)]
  refine exI 929 cand _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hcand) ?_
  simp only [Form.subst, show (930 : Nat) ≠ 929 by decide, show (931 : Nat) ≠ 929 by decide,
    show (932 : Nat) ≠ 929 by decide, show (933 : Nat) ≠ 929 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 929 (Or.inr (by decide)), Term.subst,
    hNF 929 cand hW (by omega), hNF 929 cand hWN (by omega), hNF 929 cand hz (by omega), hNF 929 cand hc (by omega), hNF 929 cand hrds (by omega),
    hNF 929 cand hrold (by omega), hNF 929 cand hhr (by omega), hNF 929 cand hB (by omega), hNF 929 cand hrz (by omega), hNF 929 cand hpred (by omega), hNF 929 cand htsc (by omega)]
  refine exI 930 bsum _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hbsum) ?_
  simp only [Form.subst, show (931 : Nat) ≠ 930 by decide, show (932 : Nat) ≠ 930 by decide,
    show (933 : Nat) ≠ 930 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 930 (Or.inr (by decide)), Term.subst,
    hNF 930 bsum hW (by omega), hNF 930 bsum hWN (by omega), hNF 930 bsum hz (by omega), hNF 930 bsum hc (by omega), hNF 930 bsum hrds (by omega),
    hNF 930 bsum hrold (by omega), hNF 930 bsum hhr (by omega), hNF 930 bsum hB (by omega), hNF 930 bsum hrz (by omega), hNF 930 bsum hpred (by omega),
    hNF 930 bsum htsc (by omega), hNF 930 bsum hcand (by omega)]
  refine exI 931 bsz _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by repeat' apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hbsz) ?_
  simp only [Form.subst, show (932 : Nat) ≠ 931 by decide, show (933 : Nat) ≠ 931 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 931 (Or.inr (by decide)), Term.subst,
    hNF 931 bsz hW (by omega), hNF 931 bsz hWN (by omega), hNF 931 bsz hz (by omega), hNF 931 bsz hc (by omega), hNF 931 bsz hrds (by omega),
    hNF 931 bsz hrold (by omega), hNF 931 bsz hhr (by omega), hNF 931 bsz hB (by omega), hNF 931 bsz hrz (by omega), hNF 931 bsz hpred (by omega),
    hNF 931 bsz htsc (by omega), hNF 931 bsz hcand (by omega), hNF 931 bsz hbsum (by omega)]
  refine exI 932 rpad _ (safe_of_boundIn_below (lo := 800) (hi := 934)
    (by apply allBoundIn_ex (by omega) (by omega)
        exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)) hrpad) ?_
  simp only [Form.subst, show (933 : Nat) ≠ 932 by decide, ↓reduceIte,
    candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 932 (Or.inr (by decide)), Term.subst,
    hNF 932 rpad hW (by omega), hNF 932 rpad hWN (by omega), hNF 932 rpad hz (by omega), hNF 932 rpad hc (by omega), hNF 932 rpad hrds (by omega),
    hNF 932 rpad hrold (by omega), hNF 932 rpad hhr (by omega), hNF 932 rpad hB (by omega), hNF 932 rpad hrz (by omega), hNF 932 rpad hpred (by omega),
    hNF 932 rpad htsc (by omega), hNF 932 rpad hcand (by omega), hNF 932 rpad hbsum (by omega), hNF 932 rpad hbsz (by omega)]
  refine exI 933 older _ (safe_of_boundIn_below (lo := 800) (hi := 906) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) holder) ?_
  simp only [candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 933 (Or.inr (by decide)), Term.subst, ↓reduceIte,
    hNF 933 older hW (by omega), hNF 933 older hWN (by omega), hNF 933 older hz (by omega), hNF 933 older hc (by omega), hNF 933 older hrds (by omega),
    hNF 933 older hrold (by omega), hNF 933 older hhr (by omega), hNF 933 older hB (by omega), hNF 933 older hrz (by omega), hNF 933 older hpred (by omega),
    hNF 933 older htsc (by omega), hNF 933 older hcand (by omega), hNF 933 older hbsum (by omega), hNF 933 older hbsz (by omega), hNF 933 older hrpad (by omega)]
  exact hBody

/-- Eliminator for `CandStepWorm W WNext`: unpacks the 14 existential witnesses directly into
    contiguous fresh variables `base, base+1, ..., base+13` (all `< 800`)! -/
theorem candStepWorm_elim {Γ : List Form} (base : Nat) {W WNext : Term} {G : Form}
    (hbase : base + 13 < 800)
    (hW : TermBelow 800 W) (hWN : TermBelow 800 WNext)
    (hFr : ∀ k, k < 14 → FreshInCtx (base + k) Γ)
    (hNF : ∀ k, k < 14 → (base + k) ∉ G.freeVars)
    (hNFW : ∀ k, k < 14 → (base + k) ∉ W.vars)
    (hNFWN : ∀ k, k < 14 → (base + k) ∉ WNext.vars)
    (hStep : Prov Γ (CandStepWorm W WNext))
    (hCont : Prov (candStepBody W WNext (.var base) (.var (base + 1)) (.var (base + 2)) (.var (base + 3))
        (.var (base + 4)) (.var (base + 5)) (.var (base + 6)) (.var (base + 7)) (.var (base + 8))
        (.var (base + 9)) (.var (base + 10)) (.var (base + 11)) (.var (base + 12)) (.var (base + 13)) :: Γ) G) :
    Prov Γ G := by
  let exUser : Form :=
    .ex base (.ex (base + 1) (.ex (base + 2) (.ex (base + 3) (.ex (base + 4) (.ex (base + 5)
      (.ex (base + 6) (.ex (base + 7) (.ex (base + 8) (.ex (base + 9) (.ex (base + 10)
        (.ex (base + 11) (.ex (base + 12) (.ex (base + 13)
          (candStepBody W WNext (.var base) (.var (base + 1)) (.var (base + 2)) (.var (base + 3))
            (.var (base + 4)) (.var (base + 5)) (.var (base + 6)) (.var (base + 7)) (.var (base + 8))
            (.var (base + 9)) (.var (base + 10)) (.var (base + 11)) (.var (base + 12)) (.var (base + 13))))))))))))))))
  have hExU : Prov Γ exUser := by
    have hClosed : Prov [] (.imp (CandStepWorm W WNext) exUser) := by
      refine impI ?_
      have hFr920 : ∀ u, 920 ≤ u → u ≤ 933 → FreshInCtx u [CandStepWorm W WNext] := fun u hlo hhi =>
        freshInCtx_cons (candStepWorm_not_free (termBelow_not_mem hW (by omega)) (termBelow_not_mem hWN (by omega))) (freshInCtx_nil _)
      have hNF920 : ∀ u, 920 ≤ u → u ≤ 933 → u ∉ exUser.freeVars := fun u hlo hhi hm => by
        unfold exUser candStepBody at hm
        simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        rcases hB with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
        · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
        · rcases rev_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases headLe_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases allGt_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases repZero_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
          · exact termBelow_not_mem hW (by omega) h
        · rcases app_freeVars _ _ _ u h with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]) h
          · simp [Term.vars] at h; omega
        · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases tsc_freeVars _ _ _ _ u h with h | h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases sumSize_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases repZero_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h with h | h | h
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
          · exact termBelow_not_mem hWN (by omega) h
      refine exE_many [920, 921, 922, 923, 924, 925, 926, 927, 928, 929, 930, 931, 932, 933]
        (candStepBody W WNext (.var 920) (.var 921) (.var 922) (.var 923) (.var 924) (.var 925)
          (.var 926) (.var 927) (.var 928) (.var 929) (.var 930) (.var 931) (.var 932) (.var 933))
        (fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hFr920 _ (by omega) (by omega))
        (fun v hv => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
          rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact hNF920 _ (by omega) (by omega))
        assumeHead ?_
      have hSubW0 : ∀ s, W.subst base s = W := fun _ => term_subst_of_not_free _ _ _ (by simpa using hNFW 0 (by omega))
      have hSubWN0 : ∀ s, WNext.subst base s = WNext := fun _ => term_subst_of_not_free _ _ _ (by simpa using hNFWN 0 (by omega))
      have hSubW : ∀ k, k < 14 → ∀ s, W.subst (base + k) s = W := fun k hk _ => term_subst_of_not_free _ _ _ (hNFW k hk)
      have hSubWN : ∀ k, k < 14 → ∀ s, WNext.subst (base + k) s = WNext := fun k hk _ => term_subst_of_not_free _ _ _ (hNFWN k hk)
      unfold exUser
      refine exI base (.var 920) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.ex, Form.subst, show base + 1 ≠ base by omega, show base + 2 ≠ base by omega,
        show base + 3 ≠ base by omega, show base + 4 ≠ base by omega, show base + 5 ≠ base by omega,
        show base + 6 ≠ base by omega, show base + 7 ≠ base by omega, show base + 8 ≠ base by omega,
        show base + 9 ≠ base by omega, show base + 10 ≠ base by omega, show base + 11 ≠ base by omega,
        show base + 12 ≠ base by omega, show base + 13 ≠ base by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base (Or.inl (by omega)), Term.subst,
        hSubW0, hSubWN0]
      refine exI (base + 1) (.var 921) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 2 ≠ base + 1 by omega, show base + 3 ≠ base + 1 by omega,
        show base + 4 ≠ base + 1 by omega, show base + 5 ≠ base + 1 by omega, show base + 6 ≠ base + 1 by omega,
        show base + 7 ≠ base + 1 by omega, show base + 8 ≠ base + 1 by omega, show base + 9 ≠ base + 1 by omega,
        show base + 10 ≠ base + 1 by omega, show base + 11 ≠ base + 1 by omega, show base + 12 ≠ base + 1 by omega,
        show base + 13 ≠ base + 1 by omega, show (920 : Nat) ≠ base + 1 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 1) (Or.inl (by omega)), Term.subst,
        hSubW 1 (by omega), hSubWN 1 (by omega)]
      refine exI (base + 2) (.var 922) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 3 ≠ base + 2 by omega, show base + 4 ≠ base + 2 by omega,
        show base + 5 ≠ base + 2 by omega, show base + 6 ≠ base + 2 by omega, show base + 7 ≠ base + 2 by omega,
        show base + 8 ≠ base + 2 by omega, show base + 9 ≠ base + 2 by omega, show base + 10 ≠ base + 2 by omega,
        show base + 11 ≠ base + 2 by omega, show base + 12 ≠ base + 2 by omega, show base + 13 ≠ base + 2 by omega,
        show (920 : Nat) ≠ base + 2 by omega, show (921 : Nat) ≠ base + 2 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 2) (Or.inl (by omega)), Term.subst,
        hSubW 2 (by omega), hSubWN 2 (by omega)]
      refine exI (base + 3) (.var 923) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 4 ≠ base + 3 by omega, show base + 5 ≠ base + 3 by omega,
        show base + 6 ≠ base + 3 by omega, show base + 7 ≠ base + 3 by omega, show base + 8 ≠ base + 3 by omega,
        show base + 9 ≠ base + 3 by omega, show base + 10 ≠ base + 3 by omega, show base + 11 ≠ base + 3 by omega,
        show base + 12 ≠ base + 3 by omega, show base + 13 ≠ base + 3 by omega,
        show (920 : Nat) ≠ base + 3 by omega, show (921 : Nat) ≠ base + 3 by omega, show (922 : Nat) ≠ base + 3 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 3) (Or.inl (by omega)), Term.subst,
        hSubW 3 (by omega), hSubWN 3 (by omega)]
      refine exI (base + 4) (.var 924) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 5 ≠ base + 4 by omega, show base + 6 ≠ base + 4 by omega,
        show base + 7 ≠ base + 4 by omega, show base + 8 ≠ base + 4 by omega, show base + 9 ≠ base + 4 by omega,
        show base + 10 ≠ base + 4 by omega, show base + 11 ≠ base + 4 by omega, show base + 12 ≠ base + 4 by omega,
        show base + 13 ≠ base + 4 by omega,
        show (920 : Nat) ≠ base + 4 by omega, show (921 : Nat) ≠ base + 4 by omega, show (922 : Nat) ≠ base + 4 by omega,
        show (923 : Nat) ≠ base + 4 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 4) (Or.inl (by omega)), Term.subst,
        hSubW 4 (by omega), hSubWN 4 (by omega)]
      refine exI (base + 5) (.var 925) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 6 ≠ base + 5 by omega, show base + 7 ≠ base + 5 by omega,
        show base + 8 ≠ base + 5 by omega, show base + 9 ≠ base + 5 by omega, show base + 10 ≠ base + 5 by omega,
        show base + 11 ≠ base + 5 by omega, show base + 12 ≠ base + 5 by omega, show base + 13 ≠ base + 5 by omega,
        show (920 : Nat) ≠ base + 5 by omega, show (921 : Nat) ≠ base + 5 by omega, show (922 : Nat) ≠ base + 5 by omega,
        show (923 : Nat) ≠ base + 5 by omega, show (924 : Nat) ≠ base + 5 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 5) (Or.inl (by omega)), Term.subst,
        hSubW 5 (by omega), hSubWN 5 (by omega)]
      refine exI (base + 6) (.var 926) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 7 ≠ base + 6 by omega, show base + 8 ≠ base + 6 by omega,
        show base + 9 ≠ base + 6 by omega, show base + 10 ≠ base + 6 by omega, show base + 11 ≠ base + 6 by omega,
        show base + 12 ≠ base + 6 by omega, show base + 13 ≠ base + 6 by omega,
        show (920 : Nat) ≠ base + 6 by omega, show (921 : Nat) ≠ base + 6 by omega, show (922 : Nat) ≠ base + 6 by omega,
        show (923 : Nat) ≠ base + 6 by omega, show (924 : Nat) ≠ base + 6 by omega, show (925 : Nat) ≠ base + 6 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 6) (Or.inl (by omega)), Term.subst,
        hSubW 6 (by omega), hSubWN 6 (by omega)]
      refine exI (base + 7) (.var 927) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 8 ≠ base + 7 by omega, show base + 9 ≠ base + 7 by omega,
        show base + 10 ≠ base + 7 by omega, show base + 11 ≠ base + 7 by omega, show base + 12 ≠ base + 7 by omega,
        show base + 13 ≠ base + 7 by omega,
        show (920 : Nat) ≠ base + 7 by omega, show (921 : Nat) ≠ base + 7 by omega, show (922 : Nat) ≠ base + 7 by omega,
        show (923 : Nat) ≠ base + 7 by omega, show (924 : Nat) ≠ base + 7 by omega, show (925 : Nat) ≠ base + 7 by omega,
        show (926 : Nat) ≠ base + 7 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 7) (Or.inl (by omega)), Term.subst,
        hSubW 7 (by omega), hSubWN 7 (by omega)]
      refine exI (base + 8) (.var 928) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 9 ≠ base + 8 by omega, show base + 10 ≠ base + 8 by omega,
        show base + 11 ≠ base + 8 by omega, show base + 12 ≠ base + 8 by omega, show base + 13 ≠ base + 8 by omega,
        show (920 : Nat) ≠ base + 8 by omega, show (921 : Nat) ≠ base + 8 by omega, show (922 : Nat) ≠ base + 8 by omega,
        show (923 : Nat) ≠ base + 8 by omega, show (924 : Nat) ≠ base + 8 by omega, show (925 : Nat) ≠ base + 8 by omega,
        show (926 : Nat) ≠ base + 8 by omega, show (927 : Nat) ≠ base + 8 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 8) (Or.inl (by omega)), Term.subst,
        hSubW 8 (by omega), hSubWN 8 (by omega)]
      refine exI (base + 9) (.var 929) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 10 ≠ base + 9 by omega, show base + 11 ≠ base + 9 by omega,
        show base + 12 ≠ base + 9 by omega, show base + 13 ≠ base + 9 by omega,
        show (920 : Nat) ≠ base + 9 by omega, show (921 : Nat) ≠ base + 9 by omega, show (922 : Nat) ≠ base + 9 by omega,
        show (923 : Nat) ≠ base + 9 by omega, show (924 : Nat) ≠ base + 9 by omega, show (925 : Nat) ≠ base + 9 by omega,
        show (926 : Nat) ≠ base + 9 by omega, show (927 : Nat) ≠ base + 9 by omega, show (928 : Nat) ≠ base + 9 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 9) (Or.inl (by omega)), Term.subst,
        hSubW 9 (by omega), hSubWN 9 (by omega)]
      refine exI (base + 10) (.var 930) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 11 ≠ base + 10 by omega, show base + 12 ≠ base + 10 by omega,
        show base + 13 ≠ base + 10 by omega,
        show (920 : Nat) ≠ base + 10 by omega, show (921 : Nat) ≠ base + 10 by omega, show (922 : Nat) ≠ base + 10 by omega,
        show (923 : Nat) ≠ base + 10 by omega, show (924 : Nat) ≠ base + 10 by omega, show (925 : Nat) ≠ base + 10 by omega,
        show (926 : Nat) ≠ base + 10 by omega, show (927 : Nat) ≠ base + 10 by omega, show (928 : Nat) ≠ base + 10 by omega,
        show (929 : Nat) ≠ base + 10 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 10) (Or.inl (by omega)), Term.subst,
        hSubW 10 (by omega), hSubWN 10 (by omega)]
      refine exI (base + 11) (.var 931) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by repeat' apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 12 ≠ base + 11 by omega, show base + 13 ≠ base + 11 by omega,
        show (920 : Nat) ≠ base + 11 by omega, show (921 : Nat) ≠ base + 11 by omega, show (922 : Nat) ≠ base + 11 by omega,
        show (923 : Nat) ≠ base + 11 by omega, show (924 : Nat) ≠ base + 11 by omega, show (925 : Nat) ≠ base + 11 by omega,
        show (926 : Nat) ≠ base + 11 by omega, show (927 : Nat) ≠ base + 11 by omega, show (928 : Nat) ≠ base + 11 by omega,
        show (929 : Nat) ≠ base + 11 by omega, show (930 : Nat) ≠ base + 11 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 11) (Or.inl (by omega)), Term.subst,
        hSubW 11 (by omega), hSubWN 11 (by omega)]
      refine exI (base + 12) (.var 932) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (by apply allBoundIn_ex (by omega) (by omega)
            exact allBoundIn_mono (by omega) (by omega) (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))
        (termOutside_var_ge (by omega))) ?_
      simp only [Form.subst, show base + 13 ≠ base + 12 by omega,
        show (920 : Nat) ≠ base + 12 by omega, show (921 : Nat) ≠ base + 12 by omega, show (922 : Nat) ≠ base + 12 by omega,
        show (923 : Nat) ≠ base + 12 by omega, show (924 : Nat) ≠ base + 12 by omega, show (925 : Nat) ≠ base + 12 by omega,
        show (926 : Nat) ≠ base + 12 by omega, show (927 : Nat) ≠ base + 12 by omega, show (928 : Nat) ≠ base + 12 by omega,
        show (929 : Nat) ≠ base + 12 by omega, show (930 : Nat) ≠ base + 12 by omega, show (931 : Nat) ≠ base + 12 by omega, ↓reduceIte,
        candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 12) (Or.inl (by omega)), Term.subst,
        hSubW 12 (by omega), hSubWN 12 (by omega)]
      refine exI (base + 13) (.var 933) _ (safe_of_boundIn_outside (lo := 800) (hi := 906)
        (candStepBody_boundIn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) (termOutside_var_ge (by omega))) ?_
      simp only [candStepBody_subst _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (base + 13) (Or.inl (by omega)), Term.subst, ↓reduceIte,
        show (920 : Nat) ≠ base + 13 by omega, show (921 : Nat) ≠ base + 13 by omega, show (922 : Nat) ≠ base + 13 by omega,
        show (923 : Nat) ≠ base + 13 by omega, show (924 : Nat) ≠ base + 13 by omega, show (925 : Nat) ≠ base + 13 by omega,
        show (926 : Nat) ≠ base + 13 by omega, show (927 : Nat) ≠ base + 13 by omega, show (928 : Nat) ≠ base + 13 by omega,
        show (929 : Nat) ≠ base + 13 by omega, show (930 : Nat) ≠ base + 13 by omega, show (931 : Nat) ≠ base + 13 by omega,
        show (932 : Nat) ≠ base + 13 by omega, hSubW 13 (by omega), hSubWN 13 (by omega)]
      exact assumeHead
    exact impE (ofDerives hClosed) hStep
  exact exE_many [base, base + 1, base + 2, base + 3, base + 4, base + 5, base + 6,
      base + 7, base + 8, base + 9, base + 10, base + 11, base + 12, base + 13]
    (candStepBody W WNext (.var base) (.var (base + 1)) (.var (base + 2)) (.var (base + 3))
      (.var (base + 4)) (.var (base + 5)) (.var (base + 6)) (.var (base + 7)) (.var (base + 8))
      (.var (base + 9)) (.var (base + 10)) (.var (base + 11)) (.var (base + 12)) (.var (base + 13)))
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hFr 0 (by omega)
      · exact hFr 1 (by omega)
      · exact hFr 2 (by omega)
      · exact hFr 3 (by omega)
      · exact hFr 4 (by omega)
      · exact hFr 5 (by omega)
      · exact hFr 6 (by omega)
      · exact hFr 7 (by omega)
      · exact hFr 8 (by omega)
      · exact hFr 9 (by omega)
      · exact hFr 10 (by omega)
      · exact hFr 11 (by omega)
      · exact hFr 12 (by omega)
      · exact hFr 13 (by omega))
    (fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa using hNF 0 (by omega)
      · exact hNF 1 (by omega)
      · exact hNF 2 (by omega)
      · exact hNF 3 (by omega)
      · exact hNF 4 (by omega)
      · exact hNF 5 (by omega)
      · exact hNF 6 (by omega)
      · exact hNF 7 (by omega)
      · exact hNF 8 (by omega)
      · exact hNF 9 (by omega)
      · exact hNF 10 (by omega)
      · exact hNF 11 (by omega)
      · exact hNF 12 (by omega)
      · exact hNF 13 (by omega))
    hExU hCont

theorem candStepWorm_congr {Γ : List Form} {W1 WN1 W2 WN2 : Term}
    (hW1 : TermBelow 800 W1) (hWN1 : TermBelow 800 WN1)
    (hW2 : TermBelow 800 W2) (hWN2 : TermBelow 800 WN2)
    (heW : Prov Γ (.eq W1 W2)) (heWN : Prov Γ (.eq WN1 WN2))
    (hS : Prov Γ (CandStepWorm W1 WN1)) : Prov Γ (CandStepWorm W2 WN2) := by
  have hClosed : Prov [] (.all 700 (.all 701 (.all 702 (.all 703
      (.imp (.eq (.var 700) (.var 702)) (.imp (.eq (.var 701) (.var 703))
        (.imp (CandStepWorm (.var 700) (.var 701)) (CandStepWorm (.var 702) (.var 703))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _) (allI 703 (freshInCtx_nil _)
      (impI (impI (impI ?_))))))
    refine candStepWorm_elim 620 (by omega) (tbv 700) (tbv 701)
      (fun k hk => freshInCtx_cons (candStepWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      (fun k hk => candStepWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (fun k hk => by simp [Term.vars]; omega) (fun k hk => by simp [Term.vars]; omega) assumeHead ?_
    let Δc := candStepBody (.var 700) (.var 701) (.var 620) (.var 621) (.var 622) (.var 623) (.var 624) (.var 625)
      (.var 626) (.var 627) (.var 628) (.var 629) (.var 630) (.var 631) (.var 632) (.var 633) ::
      [CandStepWorm (.var 700) (.var 701), .eq (.var 701) (.var 703), .eq (.var 700) (.var 702)]
    have hB0 : Prov Δc (candStepBody (.var 700) (.var 701) (.var 620) (.var 621) (.var 622) (.var 623) (.var 624) (.var 625)
      (.var 626) (.var 627) (.var 628) (.var 629) (.var 630) (.var 631) (.var 632) (.var 633)) := assumeHead
    have h1 := andEL hB0; have r1 := andER hB0
    have h2 := andEL r1; have r2 := andER r1
    have h3 := andEL r2; have r3 := andER r2
    have h4 := andEL r3; have r4 := andER r3
    have h5 := andEL r4; have r5 := andER r4
    have h6 := andEL r5; have r6 := andER r5
    have h7 := andEL r6; have r7 := andER r6
    have h8 := andEL r7; have r8 := andER r7
    have h9 := andEL r8; have r9 := andER r8
    have h10 := andEL r9; have r10 := andER r9
    have h11 := andEL r10; have r11 := andER r10
    have h12 := andEL r11; have r12 := andER r11
    have h13 := andEL r12; have r13 := andER r12
    have h14 := andEL r13; have h15 := andER r13
    have h8' := app_congr (to900v 622) (to900 (termBelow_consT (termBelow_succ (tbv 621)) (tbv 626))) (to900v 700)
      (to900v 622) (to900 (termBelow_consT (termBelow_succ (tbv 621)) (tbv 626))) (to900v 702)
      (eqRefl _) (eqRefl _) (weakHead (weakHead (weakHead assumeHead))) h8
    have h15' := app_congr (to900v 629) (to900v 632) (to900v 701) (to900v 629) (to900v 632) (to900v 703)
      (eqRefl _) (eqRefl _) (weakHead (weakHead assumeHead)) h15
    exact candStepWorm_intro (tbv 702) (tbv 703) (tbv 620) (tbv 621) (tbv 622) (tbv 623) (tbv 624) (tbv 625)
      (tbv 626) (tbv 627) (tbv 628) (tbv 629) (tbv 630) (tbv 631) (tbv 632) (tbv 633)
      (andI h1 (andI h2 (andI h3 (andI h4 (andI h5 (andI h6 (andI h7 (andI h8' (andI h9 (andI h10 (andI h11 (andI h12 (andI h13 (andI h14 h15'))))))))))))))
  have hB : ∀ a b c d, AllBoundIn 800 934
      (.imp (.eq a c) (.imp (.eq b d) (.imp (CandStepWorm a b) (CandStepWorm c d)))) := fun _ _ _ _ =>
    allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (allBoundIn_eq _ _ _ _)
      (allBoundIn_imp (candStepWorm_boundIn _ _) (candStepWorm_boundIn _ _)))
  have hHigh : Prov [] (.all 940 (.all 941 (.all 942 (.all 943
      (.imp (.eq (.var 940) (.var 942)) (.imp (.eq (.var 941) (.var 943))
        (.imp (CandStepWorm (.var 940) (.var 941)) (CandStepWorm (.var 942) (.var 943))))))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) (allI 942 (freshInCtx_nil _) (allI 943 (freshInCtx_nil _) ?_)))
    have f1 := allE_outside (lo := 701) (hi := 934) 700 (.var 940) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))))
      (termOutside_var_ge (by omega)) hClosed
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide,
      show (703 : Nat) ≠ 700 by decide, ↓reduceIte, candStepWorm_subst _ _ 700 (Or.inl (by decide)), Term.subst] at f1
    have f2 := allE_outside (lo := 702) (hi := 934) 701 (.var 941) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))))
      (termOutside_var_ge (by omega)) f1
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide,
      show (940 : Nat) ≠ 701 by decide, ↓reduceIte, candStepWorm_subst _ _ 701 (Or.inl (by decide)), Term.subst] at f2
    have f3 := allE_outside (lo := 703) (hi := 934) 702 (.var 942) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))
      (termOutside_var_ge (by omega)) f2
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (940 : Nat) ≠ 702 by decide,
      show (941 : Nat) ≠ 702 by decide, ↓reduceIte, candStepWorm_subst _ _ 702 (Or.inl (by decide)), Term.subst] at f3
    have f4 := allE_outside (lo := 800) (hi := 934) 703 (.var 943) _ (hB _ _ _ _) (termOutside_var_ge (by omega)) f3
    simp only [Form.subst, show (940 : Nat) ≠ 703 by decide, show (941 : Nat) ≠ 703 by decide,
      show (942 : Nat) ≠ 703 by decide, ↓reduceIte, candStepWorm_subst _ _ 703 (Or.inl (by decide)), Term.subst] at f4
    exact f4
  have i1 := allE_below (lo := 800) (hi := 944) 940 W1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))))
    hW1 (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (941 : Nat) ≠ 940 by decide, show (942 : Nat) ≠ 940 by decide, show (943 : Nat) ≠ 940 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 940 (Or.inr (Or.inr (by decide))), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 944) 941 WN1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _)))) hWN1 i1
  simp only [Form.subst, show (942 : Nat) ≠ 941 by decide, show (943 : Nat) ≠ 941 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 941 (Or.inr (Or.inr (by decide))), Term.subst,
    term_subst_of_not_free W1 941 WN1 (termBelow_not_mem hW1 (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 944) 942 W2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _))) hW2 i2
  simp only [Form.subst, show (943 : Nat) ≠ 942 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 942 (Or.inr (Or.inr (by decide))), Term.subst,
    term_subst_of_not_free W1 942 W2 (termBelow_not_mem hW1 (by omega)),
    term_subst_of_not_free WN1 942 W2 (termBelow_not_mem hWN1 (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 934) 943 WN2 _ (hB _ _ _ _) hWN2 i3
  simp only [Form.subst, ↓reduceIte,
    candStepWorm_subst _ _ 943 (Or.inr (Or.inr (by decide))), Term.subst,
    term_subst_of_not_free W1 943 WN2 (termBelow_not_mem hW1 (by omega)),
    term_subst_of_not_free WN1 943 WN2 (termBelow_not_mem hWN1 (by omega)),
    term_subst_of_not_free W2 943 WN2 (termBelow_not_mem hW2 (by omega))] at i4
  exact impE (impE (impE i4 heW) heWN) hS

/-- `CandStepWorm W WNext` implies both `IsWord W` and `IsWord WNext`. -/
theorem candStepWorm_isWord {Γ : List Form} {W WNext : Term}
    (hW : TermBelow 800 W) (hWN : TermBelow 800 WNext)
    (hS : Prov Γ (CandStepWorm W WNext)) : Prov Γ (.and (IsWord W) (IsWord WNext)) := by
  have hClosed : Prov [] (.all 700 (.all 701 (.imp (CandStepWorm (.var 700) (.var 701)) (.and (IsWord (.var 700)) (IsWord (.var 701)))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (impI ?_))
    refine candStepWorm_elim 620 (by omega) (tbv 700) (tbv 701)
      (fun k hk => freshInCtx_cons (candStepWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      (fun k hk => not_mem_freeVars_and (isWord_not_free (by simp [Term.vars]; omega)) (isWord_not_free (by simp [Term.vars]; omega)))
      (fun k hk => by simp [Term.vars]; omega) (fun k hk => by simp [Term.vars]; omega) assumeHead ?_
    let Δw := candStepBody (.var 700) (.var 701) (.var 620) (.var 621) (.var 622) (.var 623) (.var 624) (.var 625)
      (.var 626) (.var 627) (.var 628) (.var 629) (.var 630) (.var 631) (.var 632) (.var 633) :: [CandStepWorm (.var 700) (.var 701)]
    have hB0 : Prov Δw (candStepBody (.var 700) (.var 701) (.var 620) (.var 621) (.var 622) (.var 623) (.var 624) (.var 625)
      (.var 626) (.var 627) (.var 628) (.var 629) (.var 630) (.var 631) (.var 632) (.var 633)) := assumeHead
    have hOlder := andEL hB0; have r1 := andER hB0
    have hHighs := andEL r1; have r2 := andER r1
    have hRev := andEL r2; have r3 := andER r2
    have r4 := andER r3; have r5 := andER r4
    have hRz := andEL r5; have r6 := andER r5
    have hApRds := andEL r6; have r7 := andER r6
    have hApW := andEL r7; have r8 := andER r7
    have hApB := andEL r8; have r9 := andER r8
    have hApPred := andEL r9; have r10 := andER r9
    have hTsc := andEL r10; have r11 := andER r10
    have hApCand := andEL r11; have r12 := andER r11
    have r13 := andER r12
    have hRpad := andEL r13; have hApWN := andER r13
    have hWRold := rev_isWord (tbv 633) (tbv 623) hOlder hRev
    have hWRds := app_isWord (tbv 623) (tbv 624) (tbv 622) hWRold hHighs hApRds
    have hWRz := repZero_isWord (tbv 620) (tbv 626) hRz
    have hWW := app_isWord (tbv 622) (termBelow_consT (termBelow_succ (tbv 621)) (tbv 626)) (tbv 700)
      hWRds (isWord_cons (termBelow_succ (tbv 621)) (tbv 626) hWRz) hApW
    have hWB := app_isWord (tbv 624) (termBelow_consT (tbv 621) tb0) (tbv 625)
      hHighs (isWord_cons (tbv 621) tb0 isWord_nil) hApB
    have hWPred := app_isWord (tbv 623) (tbv 625) (tbv 627) hWRold hWB hApPred
    have hWTsc := andEL (tsc_isWord_and_wormSize 640 (by decide) (tbv 625) (tbv 625) (termBelow_succ (tbv 620)) (tbv 628)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hWB hWB hTsc)
    have hWCand := app_isWord (tbv 627) (tbv 628) (tbv 629) hWPred hWTsc hApCand
    have hWRpad := repZero_isWord (tbv 630) (tbv 632) hRpad
    have hWWN := app_isWord (tbv 629) (tbv 632) (tbv 701) hWCand hWRpad hApWN
    exact andI hWW hWWN
  have hB : ∀ a b, AllBoundIn 800 934 (.imp (CandStepWorm a b) (.and (IsWord a) (IsWord b))) := fun _ _ =>
    allBoundIn_imp (candStepWorm_boundIn _ _)
      (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)))
  have hHigh : Prov [] (.all 940 (.all 941 (.imp (CandStepWorm (.var 940) (.var 941)) (.and (IsWord (.var 940)) (IsWord (.var 941)))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) ?_)
    have e1 := allE_outside (lo := 701) (hi := 934) 700 (.var 940) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _))) (termOutside_var_ge (by omega)) hClosed
    simp only [Form.and, Form.subst, show (701 : Nat) ≠ 700 by decide, ↓reduceIte,
      candStepWorm_subst _ _ 700 (Or.inl (by decide)), isWord_subst _ 700 (Or.inl (by decide)), Term.subst] at e1
    have e2 := allE_outside (lo := 800) (hi := 934) 701 (.var 941) _ (hB _ _) (termOutside_var_ge (by omega)) e1
    simp only [Form.and, Form.subst, show (940 : Nat) ≠ 701 by decide, ↓reduceIte,
      candStepWorm_subst _ _ 701 (Or.inl (by decide)), isWord_subst _ 701 (Or.inl (by decide)), Term.subst] at e2
    exact e2
  have i1 := allE_below (lo := 800) (hi := 942) 940 W _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _))) hW (ofDerives (Γ := Γ) hHigh)
  simp only [Form.and, Form.subst, show (941 : Nat) ≠ 940 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 940 (Or.inr (Or.inr (by decide))), isWord_subst _ 940 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 934) 941 WNext _ (hB _ _) hWN i1
  simp only [Form.and, Form.subst, ↓reduceIte,
    candStepWorm_subst _ _ 941 (Or.inr (Or.inr (by decide))), isWord_subst _ 941 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free W 941 WNext (termBelow_not_mem hW (by omega))] at i2
  exact impE i2 hS

/-- Strict wormSize growth across every canonical step (`TerminalBattle.grows`!):
    if `CandStepWorm W WNext`, `SumSize W s1 sz1`, `SumSize WNext s2 sz2`, then `sz1 < sz2` (i.e. `sz1 + 1 ≤ sz2`). -/
theorem candStepWorm_size_inc {Γ : List Form} {W WNext s1 sz1 s2 sz2 : Term}
    (hW : TermBelow 800 W) (hWN : TermBelow 800 WNext)
    (hs1 : TermBelow 800 s1) (hsz1 : TermBelow 800 sz1)
    (hs2 : TermBelow 800 s2) (hsz2 : TermBelow 800 sz2)
    (hStep : Prov Γ (CandStepWorm W WNext))
    (hSS1 : Prov Γ (SumSize W s1 sz1)) (hSS2 : Prov Γ (SumSize WNext s2 sz2)) :
    Prov Γ (.lt sz1 sz2) := by
  have hClosed : Prov [] (.all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705
      (.imp (CandStepWorm (.var 700) (.var 701))
        (.imp (SumSize (.var 700) (.var 702) (.var 703))
          (.imp (SumSize (.var 701) (.var 704) (.var 705)) (.lt (.var 703) (.var 705))))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
      (allI 703 (freshInCtx_nil _) (allI 704 (freshInCtx_nil _) (allI 705 (freshInCtx_nil _)
        (impI (impI (impI ?_))))))))
    let Δ0 := [SumSize (.var 701) (.var 704) (.var 705), SumSize (.var 700) (.var 702) (.var 703), CandStepWorm (.var 700) (.var 701)]
    refine candStepWorm_elim 620 (by omega) (tbv 700) (tbv 701)
      (fun k hk => freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (candStepWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      (fun k hk => not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      (fun k hk => by simp [Term.vars]; omega) (fun k hk => by simp [Term.vars]; omega)
      (weakHead (weakHead assumeHead)) ?_
    let bStep := candStepBody (.var 700) (.var 701) (.var 620) (.var 621) (.var 622) (.var 623) (.var 624) (.var 625)
      (.var 626) (.var 627) (.var 628) (.var 629) (.var 630) (.var 631) (.var 632) (.var 633)
    let Δ1 := bStep :: Δ0
    have hFr1 : ∀ u, 640 ≤ u → u ≤ 644 → FreshInCtx u Δ1 := fun u hlo hhi => by
      have hb : u ∉ bStep.freeVars := by
        unfold bStep candStepBody; intro hm
        simp only [Form.and, Form.freeVars, List.mem_append] at hm
        rcases hm with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
        · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
        · have := isWord_freeVars _ u h; simp [Term.vars] at this; omega
        · rcases rev_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases headLe_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases allGt_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases repZero_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
          · simp [Term.vars] at h; omega
        · rcases app_freeVars _ _ _ u h with h | h | h
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]) h
          · simp [Term.vars] at h; omega
        · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases tsc_freeVars _ _ _ _ u h with h | h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases sumSize_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
        · rcases repZero_freeVars _ _ u h with h | h <;> simp [Term.vars] at h <;> omega
        · rcases app_freeVars _ _ _ u h with h | h | h <;> simp [Term.vars] at h <;> omega
      exact freshInCtx_cons hb (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (candStepWorm_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
    have hGNF : ∀ u, 640 ≤ u → u ≤ 644 → u ∉ (Form.lt (.var 703) (.var 705)).freeVars :=
      fun u _ _ => not_mem_freeVars_lt (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
    have hOlder : Prov Δ1 (IsWord (.var 633)) := andEL assumeHead
    have hHighs : Prov Δ1 (IsWord (.var 624)) := andEL (andER assumeHead)
    have hRev : Prov Δ1 (Rev (.var 633) (.var 623)) := andEL (andER (andER assumeHead))
    have hWRold : Prov Δ1 (IsWord (.var 623)) := rev_isWord (tbv 633) (tbv 623) hOlder hRev
    have hExRold : Prov Δ1 _ := sumSize_total 640 641 (by decide) (by decide) (by decide) (tbv 623) (by simp [Term.vars]) (by simp [Term.vars]) hWRold
    refine exE2 640 641 (hFr1 640 (by omega) (by omega)) (hFr1 641 (by omega) (by omega)) (hGNF 640 (by omega) (by omega)) (hGNF 641 (by omega) (by omega)) hExRold ?_
    let Δ2 := SumSize (.var 623) (.var 640) (.var 641) :: Δ1
    have hExH : Prov Δ2 _ := sumSize_total 642 643 (by decide) (by decide) (by decide) (tbv 624) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead hHighs)
    have hFr2 : ∀ u, 642 ≤ u → u ≤ 644 → FreshInCtx u Δ2 := fun u hlo hhi =>
      freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (hFr1 u (by omega) (by omega))
    refine exE2 642 643 (hFr2 642 (by omega) (by omega)) (hFr2 643 (by omega) (by omega)) (hGNF 642 (by omega) (by omega)) (hGNF 643 (by omega) (by omega)) hExH ?_
    let Δ3 := SumSize (.var 624) (.var 642) (.var 643) :: Δ2
    have hStep3 : Prov Δ3 bStep := weakHead (weakHead assumeHead)
    have hHighs3 : Prov Δ3 (IsWord (.var 624)) := andEL (andER hStep3)
    have hApB3 : Prov Δ3 (App (.var 624) (consT (.var 621) .zero) (.var 625)) :=
      andEL (andER (andER (andER (andER (andER (andER (andER (andER hStep3))))))))
    have hWB3 : Prov Δ3 (IsWord (.var 625)) :=
      app_isWord (tbv 624) (termBelow_consT (tbv 621) tb0) (tbv 625) hHighs3 (isWord_cons (tbv 621) tb0 isWord_nil) hApB3
    have hTsc3 : Prov Δ3 (TruncStreamCycle (.var 625) (.var 625) (.succ (.var 620)) (.var 628)) :=
      andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hStep3))))))))))
    have hExTsc : Prov Δ3 _ := andER (tsc_isWord_and_wormSize 644 (by decide) (tbv 625) (tbv 625) (termBelow_succ (tbv 620)) (tbv 628)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hWB3 hWB3 hTsc3)
    refine exE 644
      (freshInCtx_cons (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (hFr2 644 (by omega) (by omega)))
      (hGNF 644 (by omega) (by omega)) hExTsc ?_
    let Δ4 := SumSize (.var 628) (.var 644) (.succ (.succ (.var 620))) :: Δ3
    have hS4 : Prov Δ4 bStep := weakHead hStep3
    have hSSRold : Prov Δ4 (SumSize (.var 623) (.var 640) (.var 641)) := weakHead (weakHead assumeHead)
    have hSSH : Prov Δ4 (SumSize (.var 624) (.var 642) (.var 643)) := weakHead assumeHead
    have hSSTsc : Prov Δ4 (SumSize (.var 628) (.var 644) (.succ (.succ (.var 620)))) := assumeHead
    have hWRold4 : Prov Δ4 (IsWord (.var 623)) := rev_isWord (tbv 633) (tbv 623) (andEL hS4) (andEL (andER (andER hS4)))
    have hHighs4 : Prov Δ4 (IsWord (.var 624)) := andEL (andER hS4)
    have hRz4 : Prov Δ4 (RepZero (.var 620) (.var 626)) := andEL (andER (andER (andER (andER (andER hS4)))))
    have hApRds4 : Prov Δ4 (App (.var 623) (.var 624) (.var 622)) := andEL (andER (andER (andER (andER (andER (andER hS4))))))
    have hApW4 : Prov Δ4 (App (.var 622) (consT (.succ (.var 621)) (.var 626)) (.var 700)) :=
      andEL (andER (andER (andER (andER (andER (andER (andER hS4)))))))
    have hApB4 : Prov Δ4 (App (.var 624) (consT (.var 621) .zero) (.var 625)) :=
      andEL (andER (andER (andER (andER (andER (andER (andER (andER hS4))))))))
    have hApPred4 : Prov Δ4 (App (.var 623) (.var 625) (.var 627)) :=
      andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER hS4)))))))))
    have hApCand4 : Prov Δ4 (App (.var 627) (.var 628) (.var 629)) :=
      andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hS4)))))))))))
    have hRpad4 : Prov Δ4 (RepZero (.var 630) (.var 632)) :=
      andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hS4)))))))))))))
    have hApWN4 : Prov Δ4 (App (.var 629) (.var 632) (.var 701)) :=
      andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hS4)))))))))))))
    have hSSRds := sumSize_app (tbv 623) (tbv 624) (tbv 622) (tbv 640) (tbv 641) (tbv 642) (tbv 643) hWRold4 hApRds4 hSSRold hSSH
    have hWRds4 := app_isWord (tbv 623) (tbv 624) (tbv 622) hWRold4 hHighs4 hApRds4
    have hSSRz := sumSize_repZero (tbv 620) (tbv 626) hRz4
    have hSSCs := sumSize_cons (termBelow_succ (tbv 621)) (tbv 626) tb0 (tbv 620) hSSRz
    have hSSW := sumSize_app (tbv 622) (termBelow_consT (termBelow_succ (tbv 621)) (tbv 626)) (tbv 700)
      (termBelow_add (tbv 640) (tbv 642)) (termBelow_add (tbv 641) (tbv 643))
      (termBelow_add (termBelow_succ (tbv 621)) tb0) (termBelow_add (termBelow_succ (termBelow_succ (tbv 621))) (tbv 620))
      hWRds4 hApW4 hSSRds hSSCs
    have hSSW_orig : Prov Δ4 (SumSize (.var 700) (.var 702) (.var 703)) :=
      weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))
    have hEqSz1 : Prov Δ4 (.eq (.var 703) (.add (.add (.var 641) (.var 643)) (.add (.succ (.succ (.var 621))) (.var 620)))) :=
      andER (sumSize_unique (tbv 700) (tbv 702) (tbv 703)
        (termBelow_add (termBelow_add (tbv 640) (tbv 642)) (termBelow_add (termBelow_succ (tbv 621)) tb0))
        (termBelow_add (termBelow_add (tbv 641) (tbv 643)) (termBelow_add (termBelow_succ (termBelow_succ (tbv 621))) (tbv 620)))
        (app_isWord (tbv 622) (termBelow_consT (termBelow_succ (tbv 621)) (tbv 626)) (tbv 700)
          hWRds4 (isWord_cons (termBelow_succ (tbv 621)) (tbv 626) (repZero_isWord (tbv 620) (tbv 626) hRz4)) hApW4)
        hSSW_orig hSSW)
    have hSS_B := sumSize_app (tbv 624) (termBelow_consT (tbv 621) tb0) (tbv 625)
      (tbv 642) (tbv 643) (tbv 621) (termBelow_succ (tbv 621))
      hHighs4 hApB4 hSSH (sumSize_singleton (tbv 621))
    have hWB4 := app_isWord (tbv 624) (termBelow_consT (tbv 621) tb0) (tbv 625) hHighs4 (isWord_cons (tbv 621) tb0 isWord_nil) hApB4
    have hWPred4 := app_isWord (tbv 623) (tbv 625) (tbv 627) hWRold4 hWB4 hApPred4
    have hSSPred := sumSize_app (tbv 623) (tbv 625) (tbv 627)
      (tbv 640) (tbv 641) (termBelow_add (tbv 642) (tbv 621)) (termBelow_add (tbv 643) (termBelow_succ (tbv 621)))
      hWRold4 hApPred4 hSSRold hSS_B
    have hWCand4 := app_isWord (tbv 627) (tbv 628) (tbv 629) hWPred4 (weakHead (andEL (tsc_isWord_and_wormSize 644 (by decide)
      (tbv 625) (tbv 625) (termBelow_succ (tbv 620)) (tbv 628)
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩ hWB3 hWB3 hTsc3))) hApCand4
    have hSSCand := sumSize_app (tbv 627) (tbv 628) (tbv 629)
      (termBelow_add (tbv 640) (termBelow_add (tbv 642) (tbv 621)))
      (termBelow_add (tbv 641) (termBelow_add (tbv 643) (termBelow_succ (tbv 621))))
      (tbv 644) (termBelow_succ (termBelow_succ (tbv 620)))
      hWPred4 hApCand4 hSSPred hSSTsc
    have hSSRpad := sumSize_repZero (tbv 630) (tbv 632) hRpad4
    have hSSWN := sumSize_app (tbv 629) (tbv 632) (tbv 701)
      (termBelow_add (termBelow_add (tbv 640) (termBelow_add (tbv 642) (tbv 621))) (tbv 644))
      (termBelow_add (termBelow_add (tbv 641) (termBelow_add (tbv 643) (termBelow_succ (tbv 621)))) (termBelow_succ (termBelow_succ (tbv 620))))
      tb0 (tbv 630) hWCand4 hApWN4 hSSCand hSSRpad
    have hSSWN_orig : Prov Δ4 (SumSize (.var 701) (.var 704) (.var 705)) :=
      weakHead (weakHead (weakHead (weakHead assumeHead)))
    have hEqSz2 : Prov Δ4 (.eq (.var 705)
        (.add (.add (.add (.var 641) (.add (.var 643) (.succ (.var 621)))) (.succ (.succ (.var 620)))) (.var 630))) :=
      andER (sumSize_unique (tbv 701) (tbv 704) (tbv 705)
        (termBelow_add (termBelow_add (termBelow_add (tbv 640) (termBelow_add (tbv 642) (tbv 621))) (tbv 644)) tb0)
        (termBelow_add (termBelow_add (termBelow_add (tbv 641) (termBelow_add (tbv 643) (termBelow_succ (tbv 621)))) (termBelow_succ (termBelow_succ (tbv 620)))) (tbv 630))
        (app_isWord (tbv 629) (tbv 632) (tbv 701) hWCand4 (repZero_isWord (tbv 630) (tbv 632) hRpad4) hApWN4)
        hSSWN_orig hSSWN)
    let A := Term.add (.var 641) (.var 643)
    let C := Term.var 621
    let Z := Term.var 620
    have hStep1 : Prov Δ4 (.eq (.add (.var 641) (.add (.var 643) (.succ C))) (.add A (.succ C))) :=
      eqSymm (addAssoc (.var 641) (.var 643) (.succ C))
    have hStep2 : Prov Δ4 (.eq (.add (.add A (.succ C)) (.succ (.succ Z))) (.add A (.add (.succ C) (.succ (.succ Z))))) :=
      addAssoc A (.succ C) (.succ (.succ Z))
    have hStep3 : Prov Δ4 (.eq (.add (.succ C) (.succ (.succ Z))) (.succ (.add (.succ (.succ C)) Z))) :=
      eqTrans (addSucc (.succ C) (.succ Z))
        (congrSucc (eqTrans (addSucc (.succ C) Z) (eqSymm (succAdd (.succ C) Z))))
    have hCandEq : Prov Δ4 (.eq (.add (.add (.var 641) (.add (.var 643) (.succ C))) (.succ (.succ Z)))
        (.succ (.add A (.add (.succ (.succ C)) Z)))) :=
      eqTrans (congrAdd hStep1 (eqRefl _))
        (eqTrans hStep2 (eqTrans (congrAdd (eqRefl A) hStep3) (addSucc A (.add (.succ (.succ C)) Z))))
    have hSz2Eq : Prov Δ4 (.eq (.var 705) (.add (.succ (.var 703)) (.var 630))) :=
      eqTrans hEqSz2 (congrAdd (eqTrans hCandEq (congrSucc (eqSymm hEqSz1))) (eqRefl _))
    exact ltRwR (.var 703) (eqSymm hSz2Eq) (lt_add_succ_left (.var 703) (.var 630))
  have hB : ∀ a b c d e f, AllBoundIn 800 934
      (.imp (CandStepWorm a b) (.imp (SumSize a c d) (.imp (SumSize b e f) (.lt d f)))) := fun _ _ _ _ _ _ =>
    allBoundIn_imp (candStepWorm_boundIn _ _)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _)) (allBoundIn_lt _ _ _ _)))
  have hHigh : Prov [] (.all 940 (.all 941 (.all 942 (.all 943 (.all 944 (.all 945
      (.imp (CandStepWorm (.var 940) (.var 941))
        (.imp (SumSize (.var 940) (.var 942) (.var 943))
          (.imp (SumSize (.var 941) (.var 944) (.var 945)) (.lt (.var 943) (.var 945))))))))))) := by
    refine allI 940 (freshInCtx_nil _) (allI 941 (freshInCtx_nil _) (allI 942 (freshInCtx_nil _)
      (allI 943 (freshInCtx_nil _) (allI 944 (freshInCtx_nil _) (allI 945 (freshInCtx_nil _) ?_)))))
    have e1 := allE_outside (lo := 701) (hi := 934) 700 (.var 940) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))))
      (termOutside_var_ge (by omega)) hClosed
    simp only [Form.subst, show (701 : Nat) ≠ 700 by decide, show (702 : Nat) ≠ 700 by decide,
      show (703 : Nat) ≠ 700 by decide, show (704 : Nat) ≠ 700 by decide, show (705 : Nat) ≠ 700 by decide, ↓reduceIte,
      candStepWorm_subst _ _ 700 (Or.inl (by decide)), sumSize_subst _ _ _ 700 (Or.inl (by decide)), Term.subst] at e1
    have e2 := allE_outside (lo := 702) (hi := 934) 701 (.var 941) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))))
      (termOutside_var_ge (by omega)) e1
    simp only [Form.subst, show (702 : Nat) ≠ 701 by decide, show (703 : Nat) ≠ 701 by decide,
      show (704 : Nat) ≠ 701 by decide, show (705 : Nat) ≠ 701 by decide, show (940 : Nat) ≠ 701 by decide, ↓reduceIte,
      candStepWorm_subst _ _ 701 (Or.inl (by decide)), sumSize_subst _ _ _ 701 (Or.inl (by decide)), Term.subst] at e2
    have e3 := allE_outside (lo := 703) (hi := 934) 702 (.var 942) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))
      (termOutside_var_ge (by omega)) e2
    simp only [Form.subst, show (703 : Nat) ≠ 702 by decide, show (704 : Nat) ≠ 702 by decide,
      show (705 : Nat) ≠ 702 by decide, show (940 : Nat) ≠ 702 by decide, show (941 : Nat) ≠ 702 by decide, ↓reduceIte,
      candStepWorm_subst _ _ 702 (Or.inl (by decide)), sumSize_subst _ _ _ 702 (Or.inl (by decide)), Term.subst] at e3
    have e4 := allE_outside (lo := 704) (hi := 934) 703 (.var 943) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))
      (termOutside_var_ge (by omega)) e3
    simp only [Form.subst, show (704 : Nat) ≠ 703 by decide, show (705 : Nat) ≠ 703 by decide,
      show (940 : Nat) ≠ 703 by decide, show (941 : Nat) ≠ 703 by decide, show (942 : Nat) ≠ 703 by decide, ↓reduceIte,
      candStepWorm_subst _ _ 703 (Or.inl (by decide)), sumSize_subst _ _ _ 703 (Or.inl (by decide)), Term.subst] at e4
    have e5 := allE_outside (lo := 705) (hi := 934) 704 (.var 944) _
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))
      (termOutside_var_ge (by omega)) e4
    simp only [Form.subst, show (705 : Nat) ≠ 704 by decide, show (940 : Nat) ≠ 704 by decide,
      show (941 : Nat) ≠ 704 by decide, show (942 : Nat) ≠ 704 by decide, show (943 : Nat) ≠ 704 by decide, ↓reduceIte,
      candStepWorm_subst _ _ 704 (Or.inl (by decide)), sumSize_subst _ _ _ 704 (Or.inl (by decide)), Term.subst] at e5
    have e6 := allE_outside (lo := 800) (hi := 934) 705 (.var 945) _ (hB _ _ _ _ _ _)
      (termOutside_var_ge (by omega)) e5
    simp only [Form.subst, show (940 : Nat) ≠ 705 by decide, show (941 : Nat) ≠ 705 by decide,
      show (942 : Nat) ≠ 705 by decide, show (943 : Nat) ≠ 705 by decide, show (944 : Nat) ≠ 705 by decide, ↓reduceIte,
      candStepWorm_subst _ _ 705 (Or.inl (by decide)), sumSize_subst _ _ _ 705 (Or.inl (by decide)), Term.subst] at e6
    exact e6
  have i1 := allE_below (lo := 800) (hi := 946) 940 W _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))))
    hW (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (941 : Nat) ≠ 940 by decide, show (942 : Nat) ≠ 940 by decide,
    show (943 : Nat) ≠ 940 by decide, show (944 : Nat) ≠ 940 by decide, show (945 : Nat) ≠ 940 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 940 (Or.inr (Or.inr (by decide))), sumSize_subst _ _ _ 940 (Or.inr (by decide)), Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 946) 941 WNext _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))))) hWN i1
  simp only [Form.subst, show (942 : Nat) ≠ 941 by decide, show (943 : Nat) ≠ 941 by decide,
    show (944 : Nat) ≠ 941 by decide, show (945 : Nat) ≠ 941 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 941 (Or.inr (Or.inr (by decide))), sumSize_subst _ _ _ 941 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free W 941 WNext (termBelow_not_mem hW (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 946) 942 s1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))))) hs1 i2
  simp only [Form.subst, show (943 : Nat) ≠ 942 by decide, show (944 : Nat) ≠ 942 by decide, show (945 : Nat) ≠ 942 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 942 (Or.inr (Or.inr (by decide))), sumSize_subst _ _ _ 942 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free W 942 s1 (termBelow_not_mem hW (by omega)),
    term_subst_of_not_free WNext 942 s1 (termBelow_not_mem hWN (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 946) 943 sz1 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _)))) hsz1 i3
  simp only [Form.subst, show (944 : Nat) ≠ 943 by decide, show (945 : Nat) ≠ 943 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 943 (Or.inr (Or.inr (by decide))), sumSize_subst _ _ _ 943 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free W 943 sz1 (termBelow_not_mem hW (by omega)),
    term_subst_of_not_free WNext 943 sz1 (termBelow_not_mem hWN (by omega)),
    term_subst_of_not_free s1 943 sz1 (termBelow_not_mem hs1 (by omega))] at i4
  have i5 := allE_below (lo := 800) (hi := 946) 944 s2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _ _))) hs2 i4
  simp only [Form.subst, show (945 : Nat) ≠ 944 by decide, ↓reduceIte,
    candStepWorm_subst _ _ 944 (Or.inr (Or.inr (by decide))), sumSize_subst _ _ _ 944 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free W 944 s2 (termBelow_not_mem hW (by omega)),
    term_subst_of_not_free WNext 944 s2 (termBelow_not_mem hWN (by omega)),
    term_subst_of_not_free s1 944 s2 (termBelow_not_mem hs1 (by omega)),
    term_subst_of_not_free sz1 944 s2 (termBelow_not_mem hsz1 (by omega))] at i5
  have i6 := allE_below (lo := 800) (hi := 934) 945 sz2 _ (hB _ _ _ _ _ _) hsz2 i5
  simp only [Form.subst, ↓reduceIte,
    candStepWorm_subst _ _ 945 (Or.inr (Or.inr (by decide))), sumSize_subst _ _ _ 945 (Or.inr (by decide)), Term.subst,
    term_subst_of_not_free W 945 sz2 (termBelow_not_mem hW (by omega)),
    term_subst_of_not_free WNext 945 sz2 (termBelow_not_mem hWN (by omega)),
    term_subst_of_not_free s1 945 sz2 (termBelow_not_mem hs1 (by omega)),
    term_subst_of_not_free sz1 945 sz2 (termBelow_not_mem hsz1 (by omega)),
    term_subst_of_not_free s2 945 sz2 (termBelow_not_mem hs2 (by omega))] at i6
  exact impE (impE (impE i6 hStep) hSS1) hSS2

end Stair28ToHardy.CycleCandPA

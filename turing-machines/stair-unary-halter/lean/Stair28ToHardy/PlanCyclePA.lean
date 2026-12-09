import Stair28ToHardy.BattleOpsPA

/-!
# `splitTrailingZeros`, `SumSize`, `AllGt`, `Plan`, `TruncStreamCycle`, and `CandStepWorm` in PA

Shared word/plan/cycle algebra imported by both `RadixOpsPA` / `GuardSimulationPA`
and `WormBattlePA`.
-/
namespace Stair28ToHardy.PlanCyclePA

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn
open Stair28ToHardy.Radix7Tape Stair28ToHardy.GuardStepPA Stair28ToHardy.WormOpsPA Stair28ToHardy.BattleOpsPA
set_option autoImplicit false

abbrev allBoundIn_le (lo hi : Nat) (a b : Term) : AllBoundIn lo hi (.le a b) :=
  allBoundIn_lt lo hi a (.succ b)

theorem vars_in_bound_zero {bound : List Nat} : ∀ x ∈ Term.zero.vars, x = hornV ∨ x ∈ bound :=
  fun _ h => nomatch h

theorem vars_in_bound_var {bound : List Nat} {v : Nat} (hv : v = hornV ∨ v ∈ bound) :
    ∀ x ∈ (Term.var v).vars, x = hornV ∨ x ∈ bound := fun _ h => by
  simp [Term.vars] at h; subst h; exact hv

theorem vars_in_bound_succ {bound : List Nat} {a : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) :
    ∀ x ∈ (Term.succ a).vars, x = hornV ∨ x ∈ bound := fun x hx =>
  ha x (by simpa [Term.vars] using hx)

theorem vars_in_bound_add {bound : List Nat} {a b : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) :
    ∀ x ∈ (Term.add a b).vars, x = hornV ∨ x ∈ bound := fun x hx =>
  (List.mem_append.mp (by simpa [Term.vars] using hx)).elim (ha x) (hb x)

theorem vars_in_bound_pairT {bound : List Nat} {a b : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) :
    ∀ x ∈ (pairT a b).vars, x = hornV ∨ x ∈ bound := fun x hx =>
  ((pairT_vars a b x).mp hx).elim (ha x) (hb x)

theorem vars_in_bound_consT {bound : List Nat} {a b : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) :
    ∀ x ∈ (consT a b).vars, x = hornV ∨ x ∈ bound := fun x hx =>
  ((pairT_vars (.succ a) (.succ b) x).mp (by simpa [consT, Term.vars] using hx)).elim
    (fun h => ha x (by simpa [Term.vars] using h))
    (fun h => hb x (by simpa [Term.vars] using h))

theorem vars_in_bound_tup3 {bound : List Nat} {a b c : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound)
    (hc : ∀ x ∈ c.vars, x = hornV ∨ x ∈ bound) :
    ∀ x ∈ (tup3 a b c).vars, x = hornV ∨ x ∈ bound :=
  vars_in_bound_pairT ha (vars_in_bound_pairT hb hc)

theorem vars_in_bound_tup4 {bound : List Nat} {a b c d : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound)
    (hc : ∀ x ∈ c.vars, x = hornV ∨ x ∈ bound) (hd : ∀ x ∈ d.vars, x = hornV ∨ x ∈ bound) :
    ∀ x ∈ (tup4 a b c d).vars, x = hornV ∨ x ∈ bound :=
  vars_in_bound_pairT ha (vars_in_bound_tup3 hb hc hd)

theorem vars_in_bound_tup5 {bound : List Nat} {a b c d e : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound)
    (hc : ∀ x ∈ c.vars, x = hornV ∨ x ∈ bound) (hd : ∀ x ∈ d.vars, x = hornV ∨ x ∈ bound)
    (he : ∀ x ∈ e.vars, x = hornV ∨ x ∈ bound) :
    ∀ x ∈ (tup5 a b c d e).vars, x = hornV ∨ x ∈ bound :=
  vars_in_bound_pairT ha (vars_in_bound_tup4 hb hc hd he)

theorem valid_pure_eq {bound : List Nat} {a b : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (.eq a b)) :=
  valid_pure_qf rfl (fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x))

theorem valid_pure_and_qf {bound : List Nat} {f g : Form}
    (hf : HornBody.Valid bound (.pure f)) (hg : HornBody.Valid bound (.pure g)) :
    HornBody.Valid bound (.pure (.and f g)) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Form.and, boundVars, List.mem_append] at hx
    rcases hx with h | h; exact hf.1 x h; exact hg.1 x h
  · simp only [Form.and, Form.freeVars, List.mem_append] at hx
    rcases hx with h | h; exact hf.2 x h; exact hg.2 x h

theorem valid_pure_lt {bound : List Nat} {a b : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (.lt a b)) :=
  valid_pure_qf rfl (fun x hx => (List.mem_append.mp hx).elim (ha x) (hb x))

theorem valid_pure_le {bound : List Nat} {a b : Term}
    (ha : ∀ x ∈ a.vars, x = hornV ∨ x ∈ bound) (hb : ∀ x ∈ b.vars, x = hornV ∨ x ∈ bound) :
    HornBody.Valid bound (.pure (.le a b)) :=
  valid_pure_lt ha (vars_in_bound_succ hb)

/-! ## 1. `SumSize(w, s, sz)`: Simultaneous Digit Sum and `wormSize = sum + length` -/

def sumSizeBody : HornBody :=
  .or
    (.pure (.eq (.var hornV) (tup3 .zero .zero .zero)))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.pure (.eq (.var hornV)
              (tup3 (consT (.var hv0) (.var hv1))
                    (.add (.var hv0) (.var hv2))
                    (.add (.succ (.var hv0)) (.var hv3)))))
            (.req (tup3 (.var hv1) (.var hv2) (.var hv3))))))))

theorem sumSizeBody_valid : sumSizeBody.Valid [] :=
  ⟨valid_pure_qf rfl (by decide),
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def SumSize (w s sz : Term) : Form := hornDerivable sumSizeBody (tup3 w s sz)

theorem sumSize_boundIn (w s sz : Term) : AllBoundIn 800 906 (SumSize w s sz) :=
  hornDerivable_boundIn sumSizeBody_valid (tup3 w s sz)

theorem sumSize_freeVars (w s sz : Term) :
    ∀ z ∈ (SumSize w s sz).freeVars, z ∈ w.vars ∨ z ∈ s.vars ∨ z ∈ sz.vars := fun z hz => by
  have hm := hornDerivable_freeVars sumSizeBody_valid (tup3 w s sz) z hz
  rcases (pairT_vars w (pairT s sz) z).mp hm with h1 | h2
  · exact Or.inl h1
  · exact Or.inr ((pairT_vars s sz z).mp h2)

theorem sumSize_not_free {w s sz : Term} {z : Nat}
    (h1 : z ∉ w.vars) (h2 : z ∉ s.vars) (h3 : z ∉ sz.vars) :
    z ∉ (SumSize w s sz).freeVars := fun hm => by
  rcases sumSize_freeVars w s sz z hm with h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h

theorem sumSize_subst (w s sz : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (t : Term) :
    (SumSize w s sz).subst x t = SumSize (w.subst x t) (s.subst x t) (sz.subst x t) := by
  simpa only [SumSize, tup3, pairT_subst] using hornDerivable_subst sumSizeBody_valid (tup3 w s sz) hx t

theorem sumSize_eval_subst (t : Term) :
    (sumSizeBody.eval (hornDerivable sumSizeBody)).subst hornV t =
    .or (.eq t (tup3 .zero .zero .zero))
        (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq t (tup3 (consT (.var hv0) (.var hv1))
                             (.add (.var hv0) (.var hv2))
                             (.add (.succ (.var hv0)) (.var hv3))))
                (SumSize (.var hv1) (.var hv2) (.var hv3))))))) := by
  change (Form.or (.eq (.var hornV) (tup3 .zero .zero .zero))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.eq (.var hornV) (tup3 (consT (.var hv0) (.var hv1))
                                    (.add (.var hv0) (.var hv2))
                                    (.add (.succ (.var hv0)) (.var hv3))))
            (SumSize (.var hv1) (.var hv2) (.var hv3)))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide,
    show hv3 ≠ hornV by decide, ↓reduceIte, tup3, pairT_subst, consT_subst,
    sumSize_subst _ _ _ hornV (Or.inl (by decide)), Term.subst]

theorem sumSize_congr {Γ : List Form} {w1 s1 z1 w2 s2 z2 : Term}
    (hw1 : TermOutside 900 906 w1) (hs1 : TermOutside 900 906 s1) (hz1 : TermOutside 900 906 z1)
    (hw2 : TermOutside 900 906 w2) (hs2 : TermOutside 900 906 s2) (hz2 : TermOutside 900 906 z2)
    (ew : Prov Γ (.eq w1 w2)) (es : Prov Γ (.eq s1 s2)) (ez : Prov Γ (.eq z1 z2))
    (h : Prov Γ (SumSize w1 s1 z1)) : Prov Γ (SumSize w2 s2 z2) :=
  hornDerivable_congr_any sumSizeBody_valid
    (termOutside_tup3 hw1 hs1 hz1) (termOutside_tup3 hw2 hs2 hz2) (tup3_congr ew es ez) h

theorem sumSize_nil {Γ : List Form} : Prov Γ (SumSize .zero .zero .zero) := by
  refine horn_intro sumSizeBody_valid (termBelow_tup3 tb0 tb0 tb0) ?_
  rw [sumSize_eval_subst]; exact orIL (eqRefl _)

theorem sumSize_cons {Γ : List Form} {a w s sz : Term}
    (ha : TermBelow 800 a) (hw : TermBelow 800 w) (hs : TermBelow 800 s) (hsz : TermBelow 800 sz)
    (h : Prov Γ (SumSize w s sz)) :
    Prov Γ (SumSize (consT a w) (.add a s) (.add (.succ a) sz)) := by
  refine horn_intro sumSizeBody_valid
    (termBelow_tup3 (termBelow_consT ha hw) (termBelow_add ha hs) (termBelow_add (termBelow_succ ha) hsz)) ?_
  rw [sumSize_eval_subst]
  refine orIR (exI_below hv0 a _
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSize_boundIn _ _ _))))) ha ?_)
  rw [show (Form.ex hv1 (.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT a w) (.add a s) (.add (.succ a) sz))
             (tup3 (consT (.var hv0) (.var hv1)) (.add (.var hv0) (.var hv2)) (.add (.succ (.var hv0)) (.var hv3))))
        (SumSize (.var hv1) (.var hv2) (.var hv3)))))).subst hv0 a =
      .ex hv1 (.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT a w) (.add a s) (.add (.succ a) sz))
             (tup3 (consT a (.var hv1)) (.add a (.var hv2)) (.add (.succ a) (.var hv3))))
        (SumSize (.var hv1) (.var hv2) (.var hv3))))) by
    simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide,
      show hv3 ≠ hv0 by decide, ↓reduceIte, tup3, pairT_subst, consT_subst,
      sumSize_subst _ _ _ hv0 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free a hv0 a (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free w hv0 a (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free s hv0 a (termBelow_not_mem hs (by omega)),
      term_subst_of_not_free sz hv0 a (termBelow_not_mem hsz (by omega))]]
  refine exI_below hv1 w _
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSize_boundIn _ _ _)))) hw ?_
  rw [show (Form.ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT a w) (.add a s) (.add (.succ a) sz))
             (tup3 (consT a (.var hv1)) (.add a (.var hv2)) (.add (.succ a) (.var hv3))))
        (SumSize (.var hv1) (.var hv2) (.var hv3))))).subst hv1 w =
      .ex hv2 (.ex hv3 (.and
        (.eq (tup3 (consT a w) (.add a s) (.add (.succ a) sz))
             (tup3 (consT a w) (.add a (.var hv2)) (.add (.succ a) (.var hv3))))
        (SumSize w (.var hv2) (.var hv3)))) by
    simp only [Form.ex, Form.and, Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
      tup3, pairT_subst, consT_subst, sumSize_subst _ _ _ hv1 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free a hv1 w (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free w hv1 w (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free s hv1 w (termBelow_not_mem hs (by omega)),
      term_subst_of_not_free sz hv1 w (termBelow_not_mem hsz (by omega))]]
  refine exI_below hv2 s _
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSize_boundIn _ _ _))) hs ?_
  rw [show (Form.ex hv3 (.and
        (.eq (tup3 (consT a w) (.add a s) (.add (.succ a) sz))
             (tup3 (consT a w) (.add a (.var hv2)) (.add (.succ a) (.var hv3))))
        (SumSize w (.var hv2) (.var hv3)))).subst hv2 s =
      .ex hv3 (.and
        (.eq (tup3 (consT a w) (.add a s) (.add (.succ a) sz))
             (tup3 (consT a w) (.add a s) (.add (.succ a) (.var hv3))))
        (SumSize w s (.var hv3))) by
    simp only [Form.ex, Form.and, Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte,
      tup3, pairT_subst, consT_subst, sumSize_subst _ _ _ hv2 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free a hv2 s (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free w hv2 s (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free s hv2 s (termBelow_not_mem hs (by omega)),
      term_subst_of_not_free sz hv2 s (termBelow_not_mem hsz (by omega))]]
  refine exI_below hv3 sz _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (sumSize_boundIn _ _ _)) hsz ?_
  rw [show (Form.and
        (.eq (tup3 (consT a w) (.add a s) (.add (.succ a) sz))
             (tup3 (consT a w) (.add a s) (.add (.succ a) (.var hv3))))
        (SumSize w s (.var hv3))).subst hv3 sz =
      .and (.eq (tup3 (consT a w) (.add a s) (.add (.succ a) sz))
                (tup3 (consT a w) (.add a s) (.add (.succ a) sz)))
           (SumSize w s sz) by
    simp only [Form.and, Form.subst, tup3, pairT_subst, consT_subst,
      sumSize_subst _ _ _ hv3 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free a hv3 sz (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free w hv3 sz (termBelow_not_mem hw (by omega)),
      term_subst_of_not_free s hv3 sz (termBelow_not_mem hs (by omega)),
      term_subst_of_not_free sz hv3 sz (termBelow_not_mem hsz (by omega))]]
  exact andI (eqRefl _) h

theorem sumSize_singleton {Γ : List Form} {a : Term} (ha : TermBelow 800 a) :
    Prov Γ (SumSize (consT a .zero) a (.succ a)) :=
  sumSize_congr (to900 (termBelow_consT ha tb0)) (to900 (termBelow_add ha tb0))
    (to900 (termBelow_add (termBelow_succ ha) tb0))
    (to900 (termBelow_consT ha tb0)) (to900 ha) (to900 (termBelow_succ ha))
    (eqRefl _) (addZero a) (addZero (.succ a)) (sumSize_cons ha tb0 tb0 tb0 sumSize_nil)

theorem sumSize_elim_nil {Γ : List Form} {s sz : Term}
    (hs : TermBelow 800 s) (hsz : TermBelow 800 sz)
    (h : Prov Γ (SumSize .zero s sz)) : Prov Γ (.and (.eq s .zero) (.eq sz .zero)) := by
  have hClosed : Prov [] (.imp (SumSize .zero s sz) (.and (.eq s .zero) (.eq sz .zero))) := by
    refine impI ?_
    have he := horn_elim sumSizeBody_valid (termBelow_tup3 tb0 hs hsz)
      (assumeHead (Γ := []) (p := SumSize .zero s sz))
    rw [sumSize_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (SumSize .zero s sz).freeVars ∧
        z ∉ (Form.and (.eq s .zero) (.eq sz .zero)).freeVars := fun z hz =>
      ⟨sumSize_not_free (by simp [Term.vars]) (termBelow_not_mem hs hz) (termBelow_not_mem hsz hz),
       not_mem_freeVars_and (not_mem_freeVars_eq_pair (termBelow_not_mem hs hz) (by simp [Term.vars]))
         (not_mem_freeVars_eq_pair (termBelow_not_mem hsz hz) (by simp [Term.vars]))⟩
    refine orE he ?_ ?_
    · exact andER (tup3_inj (assumeHead : Prov [_, _] _))
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 assumeHead ?_
      exact negE (cons_ne_zero (.var hv0) (.var hv1)) (eqSymm (andEL (tup3_inj (andEL (assumeHead : Prov [_, _, _] _)))))
  exact impE (ofDerives hClosed) h

theorem sumSize_elim_cons {Γ : List Form} (sV szV : Nat) {a w s sz : Term}
    (hsV : sV < 800) (hszV : szV < 800) (hne : sV ≠ szV)
    (ha : TermBelow 800 a) (hw : TermBelow 800 w) (hs : TermBelow 800 s) (hsz : TermBelow 800 sz)
    (hs_a : sV ∉ a.vars) (hs_w : sV ∉ w.vars) (hs_s : sV ∉ s.vars) (hs_sz : sV ∉ sz.vars)
    (hsz_a : szV ∉ a.vars) (hsz_w : szV ∉ w.vars) (hsz_s : szV ∉ s.vars) (hsz_sz : szV ∉ sz.vars)
    (h : Prov Γ (SumSize (consT a w) s sz)) :
    Prov Γ (.ex sV (.ex szV
      (.and (.and (.eq s (.add a (.var sV))) (.eq sz (.add (.succ a) (.var szV))))
            (SumSize w (.var sV) (.var szV))))) := by
  let Q := Form.ex sV (.ex szV
    (.and (.and (.eq s (.add a (.var sV))) (.eq sz (.add (.succ a) (.var szV))))
          (SumSize w (.var sV) (.var szV))))
  have hClosed : Prov [] (.imp (SumSize (consT a w) s sz) Q) := by
    refine impI ?_
    have he := horn_elim sumSizeBody_valid (termBelow_tup3 (termBelow_consT ha hw) hs hsz)
      (assumeHead (Γ := []) (p := SumSize (consT a w) s sz))
    rw [sumSize_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (SumSize (consT a w) s sz).freeVars ∧ z ∉ Q.freeVars := fun z hz =>
      ⟨sumSize_not_free (not_mem_consT (termBelow_not_mem ha hz) (termBelow_not_mem hw hz))
         (termBelow_not_mem hs hz) (termBelow_not_mem hsz hz),
       not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_and
         (not_mem_freeVars_and
           (not_mem_freeVars_eq_pair (termBelow_not_mem hs hz) (by intro hm; rcases List.mem_append.mp hm with h | h; exact termBelow_not_mem ha hz h; simp [Term.vars] at h; omega))
           (not_mem_freeVars_eq_pair (termBelow_not_mem hsz hz) (by intro hm; rcases List.mem_append.mp hm with h | h; exact termBelow_not_mem ha hz (by simpa [Term.vars] using h); simp [Term.vars] at h; omega)))
         (sumSize_not_free (termBelow_not_mem hw hz) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))))))⟩
    refine orE he ?_ ?_
    · exact negE (cons_ne_zero a w) (andEL (tup3_inj (assumeHead : Prov [_, _] _)))
    · let exB := Form.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
        (.and (.eq (tup3 (consT a w) s sz)
                   (tup3 (consT (.var hv0) (.var hv1)) (.add (.var hv0) (.var hv2)) (.add (.succ (.var hv0)) (.var hv3))))
              (SumSize (.var hv1) (.var hv2) (.var hv3))))))
      refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 assumeHead ?_
      let bodyB := Form.and (.eq (tup3 (consT a w) s sz)
        (tup3 (consT (.var hv0) (.var hv1)) (.add (.var hv0) (.var hv2)) (.add (.succ (.var hv0)) (.var hv3))))
        (SumSize (.var hv1) (.var hv2) (.var hv3))
      have hBodyNF : ∀ u, u < 800 → u ∉ a.vars → u ∉ w.vars → u ∉ s.vars → u ∉ sz.vars → u ∉ bodyB.freeVars :=
        fun u hu ua uw us usz => not_mem_freeVars_and
          (not_mem_freeVars_eq_pair
            (not_mem_tup3_vars (not_mem_consT ua uw) us usz)
            (not_mem_tup3_vars (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (by intro hm; simp [Term.vars] at hm; omega) (by intro hm; simp [Term.vars] at hm; omega)))
          (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hFrS : FreshInCtx sV [bodyB, exB, SumSize (consT a w) s sz] :=
        freshInCtx_cons (hBodyNF sV hsV hs_a hs_w hs_s hs_sz)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hBodyNF sV hsV hs_a hs_w hs_s hs_sz)))))))))
            (freshInCtx_cons (sumSize_not_free (not_mem_consT hs_a hs_w) hs_s hs_sz) (freshInCtx_nil _)))
      refine exE sV hFrS (not_mem_freeVars_ex_self sV _)
        (ex_eq_var sV (.var hv2) (by simp [Term.vars]; omega)) ?_
      have hFrSz : FreshInCtx szV [Form.eq (.var sV) (.var hv2), bodyB, exB, SumSize (consT a w) s sz] :=
        freshInCtx_cons (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (hBodyNF szV hszV hsz_a hsz_w hsz_s hsz_sz)
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (hBodyNF szV hszV hsz_a hsz_w hsz_s hsz_sz)))))))))
              (freshInCtx_cons (sumSize_not_free (not_mem_consT hsz_a hsz_w) hsz_s hsz_sz) (freshInCtx_nil _))))
      refine exE szV hFrSz (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self szV _)))
        (ex_eq_var szV (.var hv3) (by simp [Term.vars]; omega)) ?_
      let Δc := Form.eq (.var szV) (.var hv3) :: Form.eq (.var sV) (.var hv2) :: [bodyB, exB, SumSize (consT a w) s sz]
      have hEqSzV : Prov Δc (.eq (.var szV) (.var hv3)) := assumeHead
      have hEqSV : Prov Δc (.eq (.var sV) (.var hv2)) := weakHead assumeHead
      have hB : Prov Δc bodyB := weakHead (weakHead assumeHead)
      have hi : Prov Δc _ := tup3_inj (andEL hB)
      have haEq : Prov Δc (.eq a (.var hv0)) := andEL (cons_inj (andEL hi))
      have hwEq : Prov Δc (.eq w (.var hv1)) := andER (cons_inj (andEL hi))
      have hsEq : Prov Δc (.eq s (.add a (.var sV))) :=
        eqTrans (andEL (andER hi)) (congrAdd (eqSymm haEq) (eqSymm hEqSV))
      have hszEq : Prov Δc (.eq sz (.add (.succ a) (.var szV))) :=
        eqTrans (andER (andER hi)) (congrAdd (congrSucc (eqSymm haEq)) (eqSymm hEqSzV))
      have hSS : Prov Δc (SumSize w (.var sV) (.var szV)) :=
        sumSize_congr (to900v hv1) (to900v hv2) (to900v hv3)
          (to900 hw) (to900v sV (by omega)) (to900v szV (by omega))
          (eqSymm hwEq) (eqSymm hEqSV) (eqSymm hEqSzV) (andER hB)
      exact exI_self sV _ (exI_self szV _ (andI (andI hsEq hszEq) hSS))
  exact impE (ofDerives hClosed) h

theorem sumSize_total {Γ : List Form} (sV szV : Nat) {w : Term}
    (hsV : sV < 800) (hszV : szV < 800) (hne : sV ≠ szV)
    (hw : TermBelow 800 w) (hs_w : sV ∉ w.vars) (hsz_w : szV ∉ w.vars)
    (hW : Prov Γ (IsWord w)) :
    Prov Γ (.ex sV (.ex szV (SumSize w (.var sV) (.var szV)))) := by
  let P : Form := .ex 710 (.ex 711 (SumSize (.var 700) (.var 710) (.var 711)))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _)))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases sumSize_freeVars _ _ _ z hz.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega
  have hPsub : ∀ s, P.subst 700 s = .ex 710 (.ex 711 (SumSize s (.var 710) (.var 711))) := fun s => by
    simp only [P, Form.ex, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, ↓reduceIte,
      sumSize_subst _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hInd : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine exI 710 .zero _ (safe_of_boundIn_below (lo := 711) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _)))
        (termBelow_zero 711)) ?_
      simp only [Form.ex, Form.subst, show (711 : Nat) ≠ 710 by decide, ↓reduceIte,
        sumSize_subst _ _ _ 710 (Or.inl (by decide)), Term.subst]
      refine exI_below 711 .zero _ (sumSize_boundIn _ _ _) tb0 ?_
      simp only [sumSize_subst _ _ _ 711 (Or.inl (by decide)), Term.subst, ↓reduceIte]
      exact sumSize_nil
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : ∀ u, 710 ≤ u → u ≤ 711 → FreshInCtx u [IsWord (.var 703)] := fun u hlo hhi =>
        freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)
      refine exE 710 (freshInCtx_cons (not_mem_freeVars_ex_self 710 _) (hFr 710 (by omega) (by omega)))
        (not_mem_freeVars_ex_self 710 _) assumeHead ?_
      refine exE 711
        (freshInCtx_cons (not_mem_freeVars_ex_self 711 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 711 _))) (hFr 711 (by omega) (by omega))))
        (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 711 _))) assumeHead ?_
      refine exI 710 (.add (.var 702) (.var 710)) _
        (safe_of_boundIn_below (lo := 711) (hi := 906)
          (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _)))
          (termBelow_add (termBelow_var (by decide)) (termBelow_var (by decide)))) ?_
      simp only [Form.ex, Form.subst, show (711 : Nat) ≠ 710 by decide, show (702 : Nat) ≠ 710 by decide,
        show (703 : Nat) ≠ 710 by decide, ↓reduceIte, consT_subst,
        sumSize_subst _ _ _ 710 (Or.inl (by decide)), Term.subst]
      refine exI_below 711 (.add (.succ (.var 702)) (.var 711)) _ (sumSize_boundIn _ _ _)
        (termBelow_add (termBelow_succ (tbv 702)) (tbv 711)) ?_
      simp only [consT_subst, sumSize_subst _ _ _ 711 (Or.inl (by decide)), Term.subst,
        show (702 : Nat) ≠ 711 by decide, show (703 : Nat) ≠ 711 by decide,
        show (710 : Nat) ≠ 711 by decide, ↓reduceIte]
      exact sumSize_cons (tbv 702) (tbv 703) (tbv 710) (tbv 711) assumeHead
  -- Bounce 700 → 910, 710 → 911, 711 → 912, instantiate at `w`, rename 911, 912 → sV, szV
  have hE1 := allE_ge906 (lo := 0) 700 910 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_mono (by omega) (by omega) hPbound)) (by omega) hInd
  rw [show (Form.imp (IsWord (.var 700)) P).subst 700 (.var 910) =
      .imp (IsWord (.var 910)) (.ex 710 (.ex 711 (SumSize (.var 910) (.var 710) (.var 711)))) by
    simp only [Form.subst, isWord_subst _ 700 (Or.inl (by decide)), hPsub, Term.subst, ↓reduceIte]] at hE1
  have hHigh : Prov [] (.all 910 (.imp (IsWord (.var 910)) (.ex 911 (.ex 912 (SumSize (.var 910) (.var 911) (.var 912)))))) := by
    refine allI 910 (freshInCtx_nil _) (impI ?_)
    have hD := impE (weakHead hE1) (assumeHead : Prov [IsWord (.var 910)] _)
    refine exE 710 (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))) hD ?_
    refine exE 711
      (freshInCtx_cons (not_mem_freeVars_ex_self 711 _) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])))))) assumeHead ?_
    refine exI 911 (.var 710) _
      (safe_of_boundIn_below (lo := 800) (hi := 920)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _))) (tbv 710)) ?_
    simp only [Form.ex, Form.subst, show (912 : Nat) ≠ 911 by decide, show (910 : Nat) ≠ 911 by decide, ↓reduceIte,
      sumSize_subst _ _ _ 911 (Or.inr (by decide)), Term.subst]
    refine exI_below 912 (.var 711) _ (sumSize_boundIn _ _ _) (tbv 711) ?_
    simp only [sumSize_subst _ _ _ 912 (Or.inr (by decide)), Term.subst,
      show (910 : Nat) ≠ 912 by decide, show (710 : Nat) ≠ 912 by decide, ↓reduceIte]
    exact assumeHead
  have hI1 := allE_below (lo := 800) (hi := 920) 910 w _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _)))))
    hw (ofDerives (Γ := Γ) hHigh)
  simp only [Form.ex, Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, ↓reduceIte,
    isWord_subst _ 910 (Or.inr (by decide)), sumSize_subst _ _ _ 910 (Or.inr (by decide)), Term.subst] at hI1
  have hRenClosed : Prov [] (.imp (.ex 911 (.ex 912 (SumSize w (.var 911) (.var 912))))
      (.ex sV (.ex szV (SumSize w (.var sV) (.var szV))))) := by
    refine impI ?_
    refine exE 911 (freshInCtx_cons (not_mem_freeVars_ex_self 911 _) (freshInCtx_nil _))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (sumSize_not_free (termBelow_not_mem hw (by omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))) assumeHead ?_
    refine exE 912 (freshInCtx_cons (not_mem_freeVars_ex_self 912 _)
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self 912 _))) (freshInCtx_nil _)))
      (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (sumSize_not_free (termBelow_not_mem hw (by omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))))) assumeHead ?_
    refine exI sV (.var 911) _
      (safe_of_boundIn_outside (lo := 0) (hi := 906)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (sumSize_boundIn _ _ _)))
        (termOutside_var_ge (by omega))) ?_
    simp only [Form.ex, Form.subst, Ne.symm hne, ↓reduceIte, sumSize_subst _ _ _ sV (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free w sV (.var 911) hs_w]
    refine exI szV (.var 912) _
      (safe_of_boundIn_outside (lo := 800) (hi := 906) (sumSize_boundIn _ _ _) (termOutside_var_ge (by omega))) ?_
    simp only [sumSize_subst _ _ _ szV (Or.inl (by omega)), Term.subst,
      show (911 : Nat) ≠ szV by omega, ↓reduceIte, term_subst_of_not_free w szV (.var 912) hsz_w]
    exact assumeHead
  exact impE (ofDerives hRenClosed) (impE hI1 hW)

theorem sumSize_unique {Γ : List Form} {w s1 z1 s2 z2 : Term}
    (hw : TermBelow 800 w) (hs1 : TermBelow 800 s1) (hz1 : TermBelow 800 z1)
    (hs2 : TermBelow 800 s2) (hz2 : TermBelow 800 z2)
    (hW : Prov Γ (IsWord w))
    (h1 : Prov Γ (SumSize w s1 z1)) (h2 : Prov Γ (SumSize w s2 z2)) :
    Prov Γ (.and (.eq s1 s2) (.eq z1 z2)) := by
  let F (w' a b c d : Term) : Form :=
    .imp (SumSize w' a b) (.imp (SumSize w' c d) (.and (.eq a c) (.eq b d)))
  have hB : ∀ w' a b c d, AllBoundIn 800 906 (F w' a b c d) := fun _ _ _ _ _ =>
    allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (sumSize_boundIn _ _ _)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
  have hFV : ∀ w' a b c d z, z ∈ (F w' a b c d).freeVars →
      z ∈ w'.vars ∨ z ∈ a.vars ∨ z ∈ b.vars ∨ z ∈ c.vars ∨ z ∈ d.vars := fun _ _ _ _ _ z hz => by
    simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with h1' | h2' | h3' | h4'
    · rcases sumSize_freeVars _ _ _ z h1' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
    · rcases sumSize_freeVars _ _ _ z h2' with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · rcases h3' with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · rcases h4' with h | h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inr h)))
  have hSub : ∀ w' a b c d v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F w' a b c d).subst v s = F (w'.subst v s) (a.subst v s) (b.subst v s) (c.subst v s) (d.subst v s) :=
    fun _ _ _ _ _ v hv _ => by simp only [F, Form.and, Form.subst, sumSize_subst _ _ _ v (hv.imp (by omega) id)]
  have hAll := word_ind_fn4 (Γ := Γ) F hB hFV hSub
    (impI (impI (by
      let Δb := [SumSize .zero (.var 712) (.var 713), SumSize .zero (.var 710) (.var 711)]
      have h1' : Prov Δb _ := sumSize_elim_nil (tbv 710) (tbv 711) (weakHead assumeHead)
      have h2' : Prov Δb _ := sumSize_elim_nil (tbv 712) (tbv 713) assumeHead
      exact andI (eqTrans (andEL h1') (eqSymm (andEL h2'))) (eqTrans (andER h1') (eqSymm (andER h2'))))))
    (impI (impI (by
      let Δ0 := [SumSize (consT (.var 702) (.var 703)) (.var 712) (.var 713),
                 SumSize (consT (.var 702) (.var 703)) (.var 710) (.var 711),
                 .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))),
                 IsWord (.var 703)]
      have hFr0 : ∀ u, 720 ≤ u → u ≤ 723 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (sumSize_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (sumSize_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                                 rcases hFV _ _ _ _ _ u hm.1.1.1.1 with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF : ∀ u, 720 ≤ u → u ≤ 723 → u ∉ (Form.and (.eq (.var 710) (.var 712)) (.eq (.var 711) (.var 713))).freeVars :=
        fun u hlo hhi => not_mem_freeVars_and
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      have hEx1 : Prov Δ0 _ := sumSize_elim_cons 720 721 (by decide) (by decide) (by decide)
        (tbv 702) (tbv 703) (tbv 710) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead assumeHead)
      refine exE 720 (hFr0 720 (by omega) (by omega)) (hGNF 720 (by omega) (by omega)) hEx1 ?_
      refine exE 721 (freshInCtx_cons (not_mem_freeVars_ex_self 721 _) (hFr0 721 (by omega) (by omega)))
        (hGNF 721 (by omega) (by omega)) assumeHead ?_
      let b1 := Form.and (.and (.eq (.var 710) (.add (.var 702) (.var 720))) (.eq (.var 711) (.add (.succ (.var 702)) (.var 721))))
        (SumSize (.var 703) (.var 720) (.var 721))
      let Δ1 := b1 :: .ex 721 b1 :: Δ0
      have hEx2 : Prov Δ1 _ := sumSize_elim_cons 722 723 (by decide) (by decide) (by decide)
        (tbv 702) (tbv 703) (tbv 712) (tbv 713)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead assumeHead))
      have hB1NF : ∀ u, 722 ≤ u → u ≤ 723 → u ∉ b1.freeVars := fun u hlo hhi =>
        not_mem_freeVars_and
          (not_mem_freeVars_and
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega))
            (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (by intro hm; simp [Term.vars] at hm; omega)))
          (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      refine exE 722 (freshInCtx_cons (hB1NF 722 (by omega) (by omega))
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB1NF 722 (by omega) (by omega)))) (hFr0 722 (by omega) (by omega))))
        (hGNF 722 (by omega) (by omega)) hEx2 ?_
      refine exE 723 (freshInCtx_cons (not_mem_freeVars_ex_self 723 _)
          (freshInCtx_cons (hB1NF 723 (by omega) (by omega))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (hB1NF 723 (by omega) (by omega)))) (hFr0 723 (by omega) (by omega)))))
        (hGNF 723 (by omega) (by omega)) assumeHead ?_
      let b2 := Form.and (.and (.eq (.var 712) (.add (.var 702) (.var 722))) (.eq (.var 713) (.add (.succ (.var 702)) (.var 723))))
        (SumSize (.var 703) (.var 722) (.var 723))
      let Δ2 := b2 :: .ex 723 b2 :: Δ1
      have hIH : Prov Δ2 _ := inst_all_fn4 (fun a b c d => F (.var 703) a b c d) (fun _ _ _ _ => hB _ _ _ _ _)
        (fun z hz => by rcases hFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ _ v hv s => by simp only [hSub _ _ _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (tbv 721) (tbv 722) (tbv 723)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hEq : Prov Δ2 (.and (.eq (.var 720) (.var 722)) (.eq (.var 721) (.var 723))) :=
        impE (impE hIH (andER (weakHead (weakHead assumeHead)))) (andER assumeHead)
      have hb1 : Prov Δ2 b1 := weakHead (weakHead assumeHead)
      have hb2 : Prov Δ2 b2 := assumeHead
      exact andI
        (eqTrans (andEL (andEL hb1)) (eqTrans (congrAddR (.var 702) (andEL hEq)) (eqSymm (andEL (andEL hb2)))))
        (eqTrans (andER (andEL hb1)) (eqTrans (congrAddR (.succ (.var 702)) (andER hEq)) (eqSymm (andER (andEL hb2))))))))
    hw hs1 hz1 hs2 hz2 hW
  exact impE (impE hAll h1) h2

theorem sumSize_app {Γ : List Form} {u v w su szu sv szv : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hsu : TermBelow 800 su) (hszu : TermBelow 800 szu) (hsv : TermBelow 800 sv) (hszv : TermBelow 800 szv)
    (hWu : Prov Γ (IsWord u)) (hA : Prov Γ (App u v w))
    (hSu : Prov Γ (SumSize u su szu)) (hSv : Prov Γ (SumSize v sv szv)) :
    Prov Γ (SumSize w (.add su sv) (.add szu szv)) := by
  let F (u' v' w' su' szu' : Term) : Form :=
    .imp (App u' v' w') (.imp (SumSize u' su' szu') (.imp (SumSize v' (.var 600) (.var 601))
      (SumSize w' (.add su' (.var 600)) (.add szu' (.var 601)))))
  have hB : ∀ u' v' w' su' szu', AllBoundIn 800 906 (F u' v' w' su' szu') := fun _ _ _ _ _ =>
    allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (sumSize_boundIn _ _ _)
      (allBoundIn_imp (sumSize_boundIn _ _ _) (sumSize_boundIn _ _ _)))
  have hFV : ∀ u' v' w' su' szu' z, z ∈ (F u' v' w' su' szu').freeVars →
      z ∈ u'.vars ∨ z ∈ v'.vars ∨ z ∈ w'.vars ∨ z ∈ su'.vars ∨ z ∈ szu'.vars ∨ z = 600 ∨ z = 601 :=
    fun _ _ _ _ _ z hz => by
      simp only [F, Form.freeVars, List.mem_append] at hz
      rcases hz with h1 | h2 | h3 | h4
      · rcases app_freeVars _ _ _ z h1 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
      · rcases sumSize_freeVars _ _ _ z h2 with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · rcases sumSize_freeVars _ _ _ z h3 with h | h | h
        · exact Or.inr (Or.inl h)
        · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
      · rcases sumSize_freeVars _ _ _ z h4 with h | h | h
        · exact Or.inr (Or.inr (Or.inl h))
        · rcases List.mem_append.mp h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
        · rcases List.mem_append.mp h with h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
          · simp [Term.vars] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  -- Keep `v = 602, sv = 600, szv = 601` fixed during `word_ind` on `u = 700` with extra `w = 710, su = 711, szu = 712`!
  let G (u' w' su' szu' : Term) : Form := F u' (.var 602) w' su' szu'
  let P : Form := .all 710 (.all 711 (.all 712 (G (.var 700) (.var 710) (.var 711) (.var 712))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hB _ _ _ _ _))))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, G, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hFV _ _ _ _ _ z hz.1.1.1 with h | h | h | h | h | rfl | rfl <;> (try simp [Term.vars] at h) <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (.all 712 (G s (.var 710) (.var 711) (.var 712)))) := fun s => by
    simp only [P, G, F, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (712 : Nat) ≠ 700 by decide, show (600 : Nat) ≠ 700 by decide, show (601 : Nat) ≠ 700 by decide,
      show (602 : Nat) ≠ 700 by decide, ↓reduceIte, app_subst _ _ _ 700 (Or.inl (by decide)),
      sumSize_subst _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (impI (impI (impI ?_)))))
      let Δb := [SumSize (.var 602) (.var 600) (.var 601), SumSize .zero (.var 711) (.var 712), App .zero (.var 602) (.var 710)]
      have hwe : Prov Δb (.eq (.var 710) (.var 602)) := app_elim_nil (tbv 602) (tbv 710) (weakHead (weakHead assumeHead))
      have hs0 : Prov Δb (.and (.eq (.var 711) .zero) (.eq (.var 712) .zero)) :=
        sumSize_elim_nil (tbv 711) (tbv 712) (weakHead assumeHead)
      exact sumSize_congr (to900v 602) (to900v 600) (to900v 601)
        (to900v 710) (to900 (termBelow_add (tbv 711) (tbv 600))) (to900 (termBelow_add (tbv 712) (tbv 601)))
        (eqSymm hwe)
        (eqSymm (eqTrans (congrAddL (.var 600) (andEL hs0)) (zeroAdd (.var 600))))
        (eqSymm (eqTrans (congrAddL (.var 601) (andER hs0)) (zeroAdd (.var 601)))) assumeHead
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.all 710 (.all 711 (.all 712 (G (.var 703) (.var 710) (.var 711) (.var 712)))), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (by
          intro hm; simp only [G, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hFV _ _ _ _ _ u hm.1.1.1 with h | h | h | h | h | rfl | rfl <;> (try simp [Term.vars] at h) <;> omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (allI 712 (hFr 712 (by omega)) (impI (impI (impI ?_)))))
      let Δ0 := [SumSize (.var 602) (.var 600) (.var 601),
                 SumSize (consT (.var 702) (.var 703)) (.var 711) (.var 712),
                 App (consT (.var 702) (.var 703)) (.var 602) (.var 710),
                 .all 710 (.all 711 (.all 712 (G (.var 703) (.var 710) (.var 711) (.var 712)))),
                 IsWord (.var 703)]
      have hFr0 : ∀ u, 720 ≤ u → u ≤ 722 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (sumSize_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
              (hFr u (by omega))))
      have hGNF : ∀ u, 720 ≤ u → u ≤ 722 → u ∉ (SumSize (.var 710) (.add (.var 711) (.var 600)) (.add (.var 712) (.var 601))).freeVars :=
        fun u hlo hhi => sumSize_not_free (by simp [Term.vars]; omega)
          (by intro hm; simp [Term.vars] at hm; omega) (by intro hm; simp [Term.vars] at hm; omega)
      have hExA : Prov Δ0 _ := app_elim_cons 720 (by decide) (tbv 702) (tbv 703) (tbv 602) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead))
      refine exE 720 (hFr0 720 (by omega) (by omega)) (hGNF 720 (by omega) (by omega)) hExA ?_
      let bA := Form.and (.eq (.var 710) (consT (.var 702) (.var 720))) (App (.var 703) (.var 602) (.var 720))
      let Δ1 := bA :: Δ0
      have hExS : Prov Δ1 _ := sumSize_elim_cons 721 722 (by decide) (by decide) (by decide)
        (tbv 702) (tbv 703) (tbv 711) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead assumeHead))
      have hbANF : ∀ u, 721 ≤ u → u ≤ 722 → u ∉ bA.freeVars := fun u hlo hhi =>
        not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (app_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
      refine exE 721 (freshInCtx_cons (hbANF 721 (by omega) (by omega)) (hFr0 721 (by omega) (by omega)))
        (hGNF 721 (by omega) (by omega)) hExS ?_
      refine exE 722 (freshInCtx_cons (not_mem_freeVars_ex_self 722 _)
          (freshInCtx_cons (hbANF 722 (by omega) (by omega)) (hFr0 722 (by omega) (by omega))))
        (hGNF 722 (by omega) (by omega)) assumeHead ?_
      let bS := Form.and (.and (.eq (.var 711) (.add (.var 702) (.var 721))) (.eq (.var 712) (.add (.succ (.var 702)) (.var 722))))
        (SumSize (.var 703) (.var 721) (.var 722))
      let Δ2 := bS :: .ex 722 bS :: Δ1
      have hIH : Prov Δ2 _ := inst_all_fn3 (fun w' su' szu' => G (.var 703) w' su' szu')
        (fun _ _ _ => hB _ _ _ _ _)
        (fun z hz => by rcases hFV _ _ _ _ _ z hz with h | h | h | h | h | rfl | rfl <;> (try simp [Term.vars] at h) <;> omega)
        (fun _ _ _ v hv _ => by
          simp only [G, F, Form.subst, Term.subst, app_subst _ _ _ v (hv.imp (fun h => by omega) id),
            sumSize_subst _ _ _ v (hv.imp (fun h => by omega) id),
            show (703 : Nat) ≠ v by omega, show (600 : Nat) ≠ v by omega,
            show (601 : Nat) ≠ v by omega, show (602 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (tbv 721) (tbv 722)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hRec : Prov Δ2 (SumSize (.var 720) (.add (.var 721) (.var 600)) (.add (.var 722) (.var 601))) :=
        impE (impE (impE hIH (andER (weakHead (weakHead assumeHead)))) (andER assumeHead))
          (weakHead (weakHead (weakHead assumeHead)))
      have hCons : Prov Δ2 (SumSize (consT (.var 702) (.var 720))
          (.add (.var 702) (.add (.var 721) (.var 600)))
          (.add (.succ (.var 702)) (.add (.var 722) (.var 601)))) :=
        sumSize_cons (tbv 702) (tbv 720) (termBelow_add (tbv 721) (tbv 600)) (termBelow_add (tbv 722) (tbv 601)) hRec
      have hsEq : Prov Δ2 (.eq (.add (.var 702) (.add (.var 721) (.var 600))) (.add (.var 711) (.var 600))) :=
        eqTrans (eqSymm (addAssoc (.var 702) (.var 721) (.var 600))) (congrAddL (.var 600) (eqSymm (andEL (andEL assumeHead))))
      have hszEq : Prov Δ2 (.eq (.add (.succ (.var 702)) (.add (.var 722) (.var 601))) (.add (.var 712) (.var 601))) :=
        eqTrans (eqSymm (addAssoc (.succ (.var 702)) (.var 722) (.var 601))) (congrAddL (.var 601) (eqSymm (andER (andEL assumeHead))))
      exact sumSize_congr (to900 (termBelow_consT (tbv 702) (tbv 720)))
        (to900 (termBelow_add (tbv 702) (termBelow_add (tbv 721) (tbv 600))))
        (to900 (termBelow_add (termBelow_succ (tbv 702)) (termBelow_add (tbv 722) (tbv 601))))
        (to900v 710) (to900 (termBelow_add (tbv 711) (tbv 600))) (to900 (termBelow_add (tbv 712) (tbv 601)))
        (eqSymm (andEL (weakHead (weakHead assumeHead)))) hsEq hszEq hCons
  -- Instantiate closed 7-quantifier sentence via `allE_ge906` (910..916) → `allE_below`!
  have hC : Prov [] (.all 700 (.all 602 (.all 710 (.all 711 (.all 712 (.all 600 (.all 601
      (.imp (IsWord (.var 700)) (G (.var 700) (.var 710) (.var 711) (.var 712)))))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 602 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _)
      (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) (allI 600 (freshInCtx_nil _) (allI 601 (freshInCtx_nil _) (impI ?_)))))))
    exact allE_self 712 _ (allE_self 711 _ (allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW')) assumeHead)))
  -- Bounce 600, 601 first via `allE_ge906` to 915, 916, then `inst_closed5` on 700, 602, 710, 711, 712!
  have hC1 : Prov [] (.all 600 (.all 601 (.all 700 (.all 602 (.all 710 (.all 711 (.all 712
      (.imp (IsWord (.var 700)) (G (.var 700) (.var 710) (.var 711) (.var 712)))))))))) := by
    refine allI 600 (freshInCtx_nil _) (allI 601 (freshInCtx_nil _) (allI 700 (freshInCtx_nil _)
      (allI 602 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (allI 712 (freshInCtx_nil _) ?_))))))
    exact allE_self 601 _ (allE_self 600 _ (allE_self 712 _ (allE_self 711 _ (allE_self 710 _ (allE_self 602 _ (allE_self 700 _ hC))))))
  have hB7 : AllBoundIn 800 906 (.imp (IsWord (.var 700)) (G (.var 700) (.var 710) (.var 711) (.var 712))) :=
    allBoundIn_imp (isWord_boundIn _) (hB _ _ _ _ _)
  have e600 := allE_ge906 (lo := 0) 600 915 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) hB7))))))) (by omega) hC1
  simp only [G, F, Form.subst, show (601 : Nat) ≠ 600 by decide, show (700 : Nat) ≠ 600 by decide,
    show (602 : Nat) ≠ 600 by decide, show (710 : Nat) ≠ 600 by decide, show (711 : Nat) ≠ 600 by decide,
    show (712 : Nat) ≠ 600 by decide, ↓reduceIte, isWord_subst _ 600 (Or.inl (by decide)),
    app_subst _ _ _ 600 (Or.inl (by decide)), sumSize_subst _ _ _ 600 (Or.inl (by decide)), Term.subst] at e600
  have e601 := allE_ge906 (lo := 0) 601 916 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
          (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (sumSize_boundIn _ _ _) (sumSize_boundIn _ _ _)))))))))))
    (by omega) e600
  simp only [Form.subst, show (700 : Nat) ≠ 601 by decide, show (602 : Nat) ≠ 601 by decide,
    show (710 : Nat) ≠ 601 by decide, show (711 : Nat) ≠ 601 by decide, show (712 : Nat) ≠ 601 by decide,
    show (915 : Nat) ≠ 601 by decide, ↓reduceIte, isWord_subst _ 601 (Or.inl (by decide)),
    app_subst _ _ _ 601 (Or.inl (by decide)), sumSize_subst _ _ _ 601 (Or.inl (by decide)), Term.subst] at e601
  have h5 := inst_closed5 (Γ := []) 700 602 710 711 712
    (.imp (IsWord (.var 700)) (.imp (App (.var 700) (.var 602) (.var 710))
      (.imp (SumSize (.var 700) (.var 711) (.var 712))
        (.imp (SumSize (.var 602) (.var 915) (.var 916))
          (SumSize (.var 710) (.add (.var 711) (.var 915)) (.add (.var 712) (.var 916)))))))
    u v w su szu
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
      (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (sumSize_boundIn _ _ _) (sumSize_boundIn _ _ _)))))
    hu hv hw hsu hszu e601
  have hS5 : ∀ a b c d e x, (x < 900 ∨ 906 ≤ x) → x ≠ 915 → x ≠ 916 → ∀ s,
      (Form.imp (IsWord a) (.imp (App a b c) (.imp (SumSize a d e)
        (.imp (SumSize b (.var 915) (.var 916)) (SumSize c (.add d (.var 915)) (.add e (.var 916))))))).subst x s =
      .imp (IsWord (a.subst x s)) (.imp (App (a.subst x s) (b.subst x s) (c.subst x s))
        (.imp (SumSize (a.subst x s) (d.subst x s) (e.subst x s))
          (.imp (SumSize (b.subst x s) (.var 915) (.var 916))
            (SumSize (c.subst x s) (.add (d.subst x s) (.var 915)) (.add (e.subst x s) (.var 916)))))) :=
    fun _ _ _ _ _ x hx h15 h16 _ => by
      simp only [Form.subst, Term.subst, isWord_subst _ x hx, app_subst _ _ _ x hx, sumSize_subst _ _ _ x hx,
        Ne.symm h15, Ne.symm h16, ↓reduceIte]
  rw [hS5 _ _ _ _ _ 700 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 602 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 710 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 711 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 712 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 910 (Or.inr (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 911 (Or.inr (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 912 (Or.inr (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 913 (Or.inr (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 914 (Or.inr (by decide)) (by decide) (by decide)] at h5
  simp only [Term.subst, ↓reduceIte,
    show (602 : Nat) ≠ 700 by decide, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide,
    show (710 : Nat) ≠ 602 by decide, show (711 : Nat) ≠ 602 by decide, show (712 : Nat) ≠ 602 by decide,
    show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 711 by decide,
    show (910 : Nat) ≠ 602 by decide, show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 710 by decide, show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 712 by decide,
    show (912 : Nat) ≠ 711 by decide, show (912 : Nat) ≠ 712 by decide, show (913 : Nat) ≠ 712 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 913 by decide,
    term_subst_of_not_free u 911 v (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free u 912 w (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free u 913 su (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free u 914 szu (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 912 w (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free v 913 su (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free v 914 szu (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free w 913 su (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free w 914 szu (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free su 914 szu (termBelow_not_mem hsu (by omega))] at h5
  have h5all : Prov Γ (.all 915 (.all 916
      (.imp (IsWord u) (.imp (App u v w) (.imp (SumSize u su szu)
        (.imp (SumSize v (.var 915) (.var 916)) (SumSize w (.add su (.var 915)) (.add szu (.var 916))))))))) :=
    ofDerives (allI 915 (freshInCtx_nil _) (allI 916 (freshInCtx_nil _) h5))
  have i15 := allE_below (lo := 800) (hi := 920) 915 sv _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
        (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (sumSize_boundIn _ _ _) (sumSize_boundIn _ _ _)))))))
    hsv h5all
  simp only [Form.subst, Term.subst, show (916 : Nat) ≠ 915 by decide, ↓reduceIte,
    isWord_subst _ 915 (Or.inr (by decide)), app_subst _ _ _ 915 (Or.inr (by decide)),
    sumSize_subst _ _ _ 915 (Or.inr (by decide)),
    term_subst_of_not_free u 915 sv (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 915 sv (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free w 915 sv (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free su 915 sv (termBelow_not_mem hsu (by omega)),
    term_subst_of_not_free szu 915 sv (termBelow_not_mem hszu (by omega))] at i15
  have i16 := allE_below (lo := 800) (hi := 906) 916 szv _
    (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (app_boundIn _ _ _)
      (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_imp (sumSize_boundIn _ _ _) (sumSize_boundIn _ _ _)))))
    hszv i15
  simp only [Form.subst, Term.subst, ↓reduceIte,
    isWord_subst _ 916 (Or.inr (by decide)), app_subst _ _ _ 916 (Or.inr (by decide)),
    sumSize_subst _ _ _ 916 (Or.inr (by decide)),
    term_subst_of_not_free u 916 szv (termBelow_not_mem hu (by omega)),
    term_subst_of_not_free v 916 szv (termBelow_not_mem hv (by omega)),
    term_subst_of_not_free w 916 szv (termBelow_not_mem hw (by omega)),
    term_subst_of_not_free su 916 szv (termBelow_not_mem hsu (by omega)),
    term_subst_of_not_free szu 916 szv (termBelow_not_mem hszu (by omega)),
    term_subst_of_not_free sv 916 szv (termBelow_not_mem hsv (by omega))] at i16
  exact impE (impE (impE (impE i16 hWu) hA) hSu) hSv

theorem sumSize_rev {Γ : List Form} {u v s sz : Term}
    (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hs : TermBelow 800 s) (hsz : TermBelow 800 sz)
    (hWu : Prov Γ (IsWord u)) (hR : Prov Γ (Rev u v)) (hS : Prov Γ (SumSize u s sz)) :
    Prov Γ (SumSize v s sz) := by
  let F (u' v' s' sz' : Term) : Form := .imp (Rev u' v') (.imp (SumSize u' s' sz') (SumSize v' s' sz'))
  have hB : ∀ u' v' s' sz', AllBoundIn 800 906 (F u' v' s' sz') := fun _ _ _ _ =>
    allBoundIn_imp (rev_boundIn _ _) (allBoundIn_imp (sumSize_boundIn _ _ _) (sumSize_boundIn _ _ _))
  have hFV : ∀ u' v' s' sz' z, z ∈ (F u' v' s' sz').freeVars →
      z ∈ u'.vars ∨ z ∈ v'.vars ∨ z ∈ s'.vars ∨ z ∈ sz'.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · rcases rev_freeVars _ _ z h1 with h | h; exact Or.inl h; exact Or.inr (Or.inl h)
    · rcases sumSize_freeVars _ _ _ z h2 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases sumSize_freeVars _ _ _ z h3 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  have hSub : ∀ u' v' s' sz' v, (v < 800 ∨ 906 ≤ v) → ∀ t,
      (F u' v' s' sz').subst v t = F (u'.subst v t) (v'.subst v t) (s'.subst v t) (sz'.subst v t) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.subst, rev_subst _ _ v (hv.imp (by omega) id), sumSize_subst _ _ _ v (hv.imp (by omega) id)]
  have hAll := word_ind_fn3 (Γ := Γ) F hB hFV hSub
    (impI (impI (sumSize_congr (to900 tb0) (to900v 711) (to900v 712) (to900v 710) (to900v 711) (to900v 712)
      (eqSymm (revAcc_elim_nil tb0 (tbv 710) (weakHead assumeHead))) (eqRefl _) (eqRefl _) assumeHead)))
    (impI (impI (by
      let Δ0 := [SumSize (consT (.var 702) (.var 703)) (.var 711) (.var 712),
                 Rev (consT (.var 702) (.var 703)) (.var 710),
                 .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))),
                 IsWord (.var 703)]
      have hFr0 : ∀ u, 720 ≤ u → u ≤ 723 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (sumSize_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
          (freshInCtx_cons (rev_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                                 rcases hFV _ _ _ _ u hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h <;> omega)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF : ∀ u, 720 ≤ u → u ≤ 723 → u ∉ (SumSize (.var 710) (.var 711) (.var 712)).freeVars :=
        fun u hlo hhi => sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      have hExR : Prov Δ0 _ := rev_total 720 (by decide) (tbv 703) (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead)))
      refine exE 720 (hFr0 720 (by omega) (by omega)) (hGNF 720 (by omega) (by omega)) hExR ?_
      let Δ1 := Rev (.var 703) (.var 720) :: Δ0
      have hWr : Prov Δ1 (IsWord (.var 720)) := rev_isWord (tbv 703) (tbv 720)
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) assumeHead
      have hExA : Prov Δ1 _ := app_total 721 (by decide) (tbv 720) (termBelow_consT (tbv 702) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWr
      refine exE 721 (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 721 (by omega) (by omega)))
        (hGNF 721 (by omega) (by omega)) hExA ?_
      let Δ2 := App (.var 720) (consT (.var 702) .zero) (.var 721) :: Δ1
      have hEqV : Prov Δ2 (.eq (.var 721) (.var 710)) :=
        rev_unique (termBelow_consT (tbv 702) (tbv 703)) (tbv 721) (tbv 710)
          (isWord_cons (tbv 702) (tbv 703) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (rev_cons (tbv 702) (tbv 703) (tbv 720) (tbv 721)
            (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead assumeHead) assumeHead)
          (weakHead (weakHead (weakHead assumeHead)))
      have hExS : Prov Δ2 _ := sumSize_elim_cons 722 723 (by decide) (by decide) (by decide)
        (tbv 702) (tbv 703) (tbv 711) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
        (weakHead (weakHead assumeHead))
      have hFr2 : ∀ u, 722 ≤ u → u ≤ 723 → FreshInCtx u Δ2 := fun u hlo hhi =>
        freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (freshInCtx_cons (rev_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (hFr0 u (by omega) (by omega)))
      refine exE 722 (hFr2 722 (by omega) (by omega)) (hGNF 722 (by omega) (by omega)) hExS ?_
      refine exE 723 (freshInCtx_cons (not_mem_freeVars_ex_self 723 _) (hFr2 723 (by omega) (by omega)))
        (hGNF 723 (by omega) (by omega)) assumeHead ?_
      let bS := Form.and (.and (.eq (.var 711) (.add (.var 702) (.var 722))) (.eq (.var 712) (.add (.succ (.var 702)) (.var 723))))
        (SumSize (.var 703) (.var 722) (.var 723))
      let Δ3 := bS :: .ex 723 bS :: Δ2
      have hIH : Prov Δ3 _ := inst_all_fn3 (fun v' s' sz' => F (.var 703) v' s' sz') (fun _ _ _ => hB _ _ _ _)
        (fun z hz => by rcases hFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv s => by simp only [hSub _ _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (tbv 722) (tbv 723)
        (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      have hSr : Prov Δ3 (SumSize (.var 720) (.var 722) (.var 723)) :=
        impE (impE hIH (weakHead (weakHead (weakHead assumeHead)))) (andER assumeHead)
      have hSapp : Prov Δ3 (SumSize (.var 721) (.add (.var 722) (.var 702)) (.add (.var 723) (.succ (.var 702)))) :=
        sumSize_app (tbv 720) (termBelow_consT (tbv 702) tb0) (tbv 721) (tbv 722) (tbv 723) (tbv 702) (termBelow_succ (tbv 702))
          (weakHead (weakHead (weakHead hWr))) (weakHead (weakHead assumeHead)) hSr (sumSize_singleton (tbv 702))
      exact sumSize_congr (to900v 721) (to900 (termBelow_add (tbv 722) (tbv 702))) (to900 (termBelow_add (tbv 723) (termBelow_succ (tbv 702))))
        (to900v 710) (to900v 711) (to900v 712)
        (weakHead (weakHead hEqV))
        (eqTrans (addComm (.var 722) (.var 702)) (eqSymm (andEL (andEL assumeHead))))
        (eqTrans (addComm (.var 723) (.succ (.var 702))) (eqSymm (andER (andEL assumeHead)))) hSapp)))
    hu hv hs hsz hWu
  exact impE (impE hAll hR) hS

theorem sumSize_repZero {Γ : List Form} {n w : Term}
    (hn : TermBelow 800 n) (hw : TermBelow 800 w) (h : Prov Γ (RepZero n w)) :
    Prov Γ (SumSize w .zero n) := by
  let F (n' w' : Term) : Form := .imp (RepZero n' w') (SumSize w' .zero n')
  have hB : ∀ n' w', AllBoundIn 800 906 (F n' w') := fun _ _ => allBoundIn_imp (repZero_boundIn _ _) (sumSize_boundIn _ _ _)
  have hSub : ∀ n' w' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F n' w').subst v s = F (n'.subst v s) (w'.subst v s) :=
    fun _ _ v hv _ => by simp only [F, Form.subst, Term.subst, repZero_subst _ _ v (hv.imp (by omega) id), sumSize_subst _ _ _ v (hv.imp (by omega) id)]
  have hAll := nat_ind_fn1 (Γ := Γ) F hB hSub
    (impI (sumSize_congr (to900 tb0) (to900 tb0) (to900 tb0) (to900v 710) (to900 tb0) (to900 tb0)
      (eqSymm (repZero_elim_zero (tbv 710) assumeHead)) (eqRefl _) (eqRefl _) sumSize_nil))
    (impI (by
      let Δ0 := [RepZero (.succ (.var 700)) (.var 710), .all 710 (F (.var 700) (.var 710))]
      have hEx : Prov Δ0 _ := repZero_elim_succ 720 (by decide) (tbv 700) (tbv 710)
        (by simp [Term.vars]) (by simp [Term.vars]) assumeHead
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (repZero_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (by
            intro hm; simp only [F, Form.freeVars, List.mem_filter, List.mem_append] at hm
            rcases hm.1 with h | h
            · rcases repZero_freeVars _ _ 720 h with h | h <;> simp [Term.vars] at h
            · rcases sumSize_freeVars _ _ _ 720 h with h | h | h <;> simp [Term.vars] at h) (freshInCtx_nil _))
      refine exE 720 hFr720 (sumSize_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hEx ?_
      let Δ1 := Form.and (.eq (.var 710) (consT .zero (.var 720))) (RepZero (.var 700) (.var 720)) :: Δ0
      have hIH : Prov Δ1 _ := inst_all_fn1 (fun w' => F (.var 700) w') (fun _ => hB _ _)
        (fun _ v hv s => by simp only [hSub _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (700 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 720) (weakHead (weakHead assumeHead))
      have hS720 : Prov Δ1 (SumSize (.var 720) .zero (.var 700)) := impE hIH (andER assumeHead)
      have hSc : Prov Δ1 (SumSize (consT .zero (.var 720)) (.add .zero .zero) (.add (.succ .zero) (.var 700))) :=
        sumSize_cons tb0 (tbv 720) tb0 (tbv 700) hS720
      exact sumSize_congr (to900 (termBelow_consT tb0 (tbv 720))) (to900 (termBelow_add tb0 tb0))
        (to900 (termBelow_add (termBelow_succ tb0) (tbv 700)))
        (to900v 710) (to900 tb0) (to900 (termBelow_succ (tbv 700)))
        (eqSymm (andEL assumeHead)) (addZero .zero)
        (eqTrans (succAdd .zero (.var 700)) (congrSucc (zeroAdd (.var 700)))) hSc))
    hn hw
  exact impE hAll h

theorem sumSize_pos_of_ne_nil {Γ : List Form} {w s sz : Term}
    (hw : TermBelow 800 w) (hs : TermBelow 800 s) (hsz : TermBelow 800 sz)
    (hW : Prov Γ (IsWord w)) (hne : Prov Γ (.neg (.eq w .zero))) (hS : Prov Γ (SumSize w s sz)) :
    Prov Γ (.lt .zero sz) := by
  let F (w' s' sz' : Term) : Form := .imp (IsWord w') (.imp (.neg (.eq w' .zero)) (.imp (SumSize w' s' sz') (.lt .zero sz')))
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (F (.var 700) (.var 710) (.var 711))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI (impI ?_)))))
    let Δ0 := [SumSize (.var 700) (.var 710) (.var 711), .neg (.eq (.var 700) .zero), IsWord (.var 700)]
    have hFr0 : ∀ u, 720 ≤ u → u ≤ 723 → FreshInCtx u Δ0 := fun u hlo hhi =>
      freshInCtx_cons (sumSize_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
        (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hGNF : ∀ u, 720 ≤ u → u ≤ 723 → u ∉ (Form.lt .zero (.var 711)).freeVars := fun u hlo hhi hm => by
      simp [Form.freeVars, Term.vars] at hm; omega
    refine isWord_cases 720 721 (by decide) (by decide) (by decide) (tbv 700)
      (by simp [Term.vars]) (by simp [Term.vars])
      (hFr0 720 (by omega) (by omega)) (hFr0 721 (by omega) (by omega))
      (hGNF 720 (by omega) (by omega)) (hGNF 721 (by omega) (by omega))
      (weakHead (weakHead assumeHead))
      (botE (negE (weakHead (weakHead assumeHead)) assumeHead)) ?_
    let bC := Form.and (.eq (.var 700) (consT (.var 720) (.var 721))) (IsWord (.var 721))
    let Δ1 := bC :: Δ0
    have hSc : Prov Δ1 (SumSize (consT (.var 720) (.var 721)) (.var 710) (.var 711)) :=
      sumSize_congr (to900v 700) (to900v 710) (to900v 711)
        (to900 (termBelow_consT (tbv 720) (tbv 721))) (to900v 710) (to900v 711)
        (andEL assumeHead) (eqRefl _) (eqRefl _) (weakHead assumeHead)
    have hExS : Prov Δ1 _ := sumSize_elim_cons 722 723 (by decide) (by decide) (by decide)
      (tbv 720) (tbv 721) (tbv 710) (tbv 711)
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])
      (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) hSc
    have hbCNF : ∀ u, 722 ≤ u → u ≤ 723 → u ∉ bC.freeVars := fun u hlo hhi =>
      not_mem_freeVars_and (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
        (isWord_not_free (by simp [Term.vars]; omega))
    refine exE 722 (freshInCtx_cons (hbCNF 722 (by omega) (by omega)) (hFr0 722 (by omega) (by omega)))
      (hGNF 722 (by omega) (by omega)) hExS ?_
    refine exE 723 (freshInCtx_cons (not_mem_freeVars_ex_self 723 _)
        (freshInCtx_cons (hbCNF 723 (by omega) (by omega)) (hFr0 723 (by omega) (by omega))))
      (hGNF 723 (by omega) (by omega)) assumeHead ?_
    let bS := Form.and (.and (.eq (.var 710) (.add (.var 720) (.var 722))) (.eq (.var 711) (.add (.succ (.var 720)) (.var 723))))
      (SumSize (.var 721) (.var 722) (.var 723))
    let Δ2 := bS :: .ex 723 bS :: Δ1
    have hPos : Prov Δ2 (.lt .zero (.succ (.add (.var 720) (.var 723)))) := zeroLtSucc _
    have hEq : Prov Δ2 (.eq (.succ (.add (.var 720) (.var 723))) (.var 711)) :=
      eqTrans (eqSymm (succAdd (.var 720) (.var 723))) (eqSymm (andER (andEL assumeHead)))
    exact ltRwR .zero hEq hPos
  have hInst := inst_closed_fn3 (Γ := Γ) F
    (fun _ _ _ => allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (allBoundIn_neg (allBoundIn_eq _ _ _ _))
      (allBoundIn_imp (sumSize_boundIn _ _ _) (allBoundIn_lt _ _ _ _))))
    (fun _ _ _ v hv _ => by
      simp only [F, Form.subst, Term.subst, isWord_subst _ v (hv.imp (by omega) id), sumSize_subst _ _ _ v (hv.imp (by omega) id)])
    hw hs hsz hClosed
  exact impE (impE (impE hInst hW) hne) hS

theorem sumSize_zero_imp_nil {Γ : List Form} {w s : Term}
    (hw : TermBelow 800 w) (hs : TermBelow 800 s)
    (hW : Prov Γ (IsWord w)) (hS : Prov Γ (SumSize w s .zero)) : Prov Γ (.eq w .zero) :=
  byContra (negE (ltZeroCtx .zero) (sumSize_pos_of_ne_nil hw hs tb0 (weakHead hW) assumeHead (weakHead hS)))

/-! ## 2. `AllGt(c, xs)`: Every Element of `xs` Is Strictly Greater Than `c` -/

def allGtBody : HornBody :=
  .or
    (.ex hv0 (.pure (.eq (.var hornV) (pairT (.var hv0) .zero))))
    (.ex hv0 (.ex hv1 (.ex hv2
      (.and (.pure (.and (.eq (.var hornV) (pairT (.var hv0) (consT (.var hv1) (.var hv2))))
                         (.lt (.var hv0) (.var hv1))))
            (.req (pairT (.var hv0) (.var hv2)))))))

theorem allGtBody_valid : allGtBody.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide,
   valid_pure_qf rfl (by decide), valid_req (by decide)⟩

def AllGt (c xs : Term) : Form := hornDerivable allGtBody (pairT c xs)

theorem allGt_boundIn (c xs : Term) : AllBoundIn 800 906 (AllGt c xs) :=
  hornDerivable_boundIn allGtBody_valid (pairT c xs)

theorem allGt_freeVars (c xs : Term) : ∀ z ∈ (AllGt c xs).freeVars, z ∈ c.vars ∨ z ∈ xs.vars := fun z hz =>
  (pairT_vars c xs z).mp (hornDerivable_freeVars allGtBody_valid (pairT c xs) z hz)

theorem allGt_not_free {c xs : Term} {z : Nat} (h1 : z ∉ c.vars) (h2 : z ∉ xs.vars) :
    z ∉ (AllGt c xs).freeVars := fun hm => (allGt_freeVars c xs z hm).elim h1 h2

theorem allGt_subst (c xs : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (AllGt c xs).subst x s = AllGt (c.subst x s) (xs.subst x s) := by
  simpa only [AllGt, pairT_subst] using hornDerivable_subst allGtBody_valid (pairT c xs) hx s

theorem allGt_eval_subst (t : Term) :
    (allGtBody.eval (hornDerivable allGtBody)).subst hornV t =
    .or (.ex hv0 (.eq t (pairT (.var hv0) .zero)))
        (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.and (.eq t (pairT (.var hv0) (consT (.var hv1) (.var hv2)))) (.lt (.var hv0) (.var hv1)))
                (AllGt (.var hv0) (.var hv2)))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (pairT (.var hv0) .zero)))
    (.ex hv0 (.ex hv1 (.ex hv2
      (.and (.and (.eq (.var hornV) (pairT (.var hv0) (consT (.var hv1) (.var hv2)))) (.lt (.var hv0) (.var hv1)))
            (AllGt (.var hv0) (.var hv2))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, ↓reduceIte,
    pairT_subst, consT_subst, allGt_subst _ _ hornV (Or.inl (by decide)), Term.subst]

theorem allGt_congr {Γ : List Form} {c1 x1 c2 x2 : Term}
    (hc1 : TermOutside 900 906 c1) (hx1 : TermOutside 900 906 x1)
    (hc2 : TermOutside 900 906 c2) (hx2 : TermOutside 900 906 x2)
    (ec : Prov Γ (.eq c1 c2)) (ex : Prov Γ (.eq x1 x2))
    (h : Prov Γ (AllGt c1 x1)) : Prov Γ (AllGt c2 x2) :=
  hornDerivable_congr_any allGtBody_valid (termOutside_pairT hc1 hx1) (termOutside_pairT hc2 hx2)
    (pair_congr ec ex) h

theorem allGt_nil {Γ : List Form} {c : Term} (hc : TermBelow 800 c) : Prov Γ (AllGt c .zero) := by
  refine horn_intro allGtBody_valid (termBelow_pairT hc tb0) ?_
  rw [allGt_eval_subst]
  refine orIL (exI_below hv0 c _ (allBoundIn_eq _ _ _ _) hc ?_)
  simp only [Form.subst, pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free c hv0 c (termBelow_not_mem hc (by omega))]
  exact eqRefl _

theorem allGt_cons {Γ : List Form} {c a xs : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 a) (hxs : TermBelow 800 xs)
    (hlt : Prov Γ (.lt c a)) (h : Prov Γ (AllGt c xs)) :
    Prov Γ (AllGt c (consT a xs)) := by
  refine horn_intro allGtBody_valid (termBelow_pairT hc (termBelow_consT ha hxs)) ?_
  rw [allGt_eval_subst]
  refine orIR (exI_below hv0 c _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _)) (allGt_boundIn _ _)))) hc ?_)
  rw [show (Form.ex hv1 (.ex hv2 (.and (.and (.eq (pairT c (consT a xs)) (pairT (.var hv0) (consT (.var hv1) (.var hv2))))
        (.lt (.var hv0) (.var hv1))) (AllGt (.var hv0) (.var hv2))))).subst hv0 c =
      .ex hv1 (.ex hv2 (.and (.and (.eq (pairT c (consT a xs)) (pairT c (consT (.var hv1) (.var hv2))))
        (.lt c (.var hv1))) (AllGt c (.var hv2)))) by
    simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
      pairT_subst, consT_subst, allGt_subst _ _ hv0 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free c hv0 c (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free a hv0 c (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free xs hv0 c (termBelow_not_mem hxs (by omega))]]
  refine exI_below hv1 a _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _)) (allGt_boundIn _ _))) ha ?_
  rw [show (Form.ex hv2 (.and (.and (.eq (pairT c (consT a xs)) (pairT c (consT (.var hv1) (.var hv2))))
        (.lt c (.var hv1))) (AllGt c (.var hv2)))).subst hv1 a =
      .ex hv2 (.and (.and (.eq (pairT c (consT a xs)) (pairT c (consT a (.var hv2))))
        (.lt c a)) (AllGt c (.var hv2))) by
    simp only [Form.ex, Form.and, Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte,
      pairT_subst, consT_subst, allGt_subst _ _ hv1 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free c hv1 a (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free a hv1 a (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free xs hv1 a (termBelow_not_mem hxs (by omega))]]
  refine exI_below hv2 xs _ (allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _)) (allGt_boundIn _ _)) hxs ?_
  rw [show (Form.and (.and (.eq (pairT c (consT a xs)) (pairT c (consT a (.var hv2))))
        (.lt c a)) (AllGt c (.var hv2))).subst hv2 xs =
      .and (.and (.eq (pairT c (consT a xs)) (pairT c (consT a xs))) (.lt c a)) (AllGt c xs) by
    simp only [Form.and, Form.subst, pairT_subst, consT_subst, allGt_subst _ _ hv2 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free c hv2 xs (termBelow_not_mem hc (by omega)),
      term_subst_of_not_free a hv2 xs (termBelow_not_mem ha (by omega)),
      term_subst_of_not_free xs hv2 xs (termBelow_not_mem hxs (by omega))]]
  exact andI (andI (eqRefl _) hlt) h

theorem allGt_elim_cons {Γ : List Form} {c a xs : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 a) (hxs : TermBelow 800 xs)
    (h : Prov Γ (AllGt c (consT a xs))) : Prov Γ (.and (.lt c a) (AllGt c xs)) := by
  have hClosed : Prov [] (.imp (AllGt c (consT a xs)) (.and (.lt c a) (AllGt c xs))) := by
    refine impI ?_
    have he := horn_elim allGtBody_valid (termBelow_pairT hc (termBelow_consT ha hxs))
      (assumeHead (Γ := []) (p := AllGt c (consT a xs)))
    rw [allGt_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (AllGt c (consT a xs)).freeVars ∧
        z ∉ (Form.and (.lt c a) (AllGt c xs)).freeVars := fun z hz =>
      ⟨allGt_not_free (termBelow_not_mem hc hz) (not_mem_consT (termBelow_not_mem ha hz) (termBelow_not_mem hxs hz)),
       not_mem_freeVars_and (by intro hm; rcases List.mem_append.mp hm with h | h; exact termBelow_not_mem hc hz h; exact termBelow_not_mem ha hz h)
         (allGt_not_free (termBelow_not_mem hc hz) (termBelow_not_mem hxs hz))⟩
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      exact negE (cons_ne_zero a xs) (andER (pair_inj (assumeHead : Prov [_, _, _] _)))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      refine exE hv1 (freshInCtx_cons (not_mem_freeVars_ex_self hv1 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _))))
        (hNF hv1 (by omega)).2 assumeHead ?_
      refine exE hv2 (freshInCtx_cons (not_mem_freeVars_ex_self hv2 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))
              (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))))
        (hNF hv2 (by omega)).2 assumeHead ?_
      let b0 := Form.and (.and (.eq (pairT c (consT a xs)) (pairT (.var hv0) (consT (.var hv1) (.var hv2)))) (.lt (.var hv0) (.var hv1))) (AllGt (.var hv0) (.var hv2))
      let Δ := [b0, .ex hv2 b0, .ex hv1 (.ex hv2 b0), .ex hv0 (.ex hv1 (.ex hv2 b0)), AllGt c (consT a xs)]
      have hB : Prov Δ b0 := assumeHead
      have hp : Prov Δ _ := pair_inj (andEL (andEL hB))
      have hcEq : Prov Δ (.eq (.var hv0) c) := eqSymm (andEL hp)
      have haEq : Prov Δ (.eq (.var hv1) a) := eqSymm (andEL (cons_inj (andER hp)))
      have hxsEq : Prov Δ (.eq (.var hv2) xs) := eqSymm (andER (cons_inj (andER hp)))
      have hlt : Prov Δ (.lt c a) := ltRwR c haEq (ltRwL (.var hv1) hcEq (andER (andEL hB)))
      have hGt : Prov Δ (AllGt c xs) := allGt_congr (to900v hv0) (to900v hv2) (to900 hc) (to900 hxs) hcEq hxsEq (andER hB)
      exact andI hlt hGt
  exact impE (ofDerives hClosed) h

theorem allGt_app {Γ : List Form} {c u v w : Term}
    (hc : TermBelow 800 c) (hu : TermBelow 800 u) (hv : TermBelow 800 v) (hw : TermBelow 800 w)
    (hWu : Prov Γ (IsWord u)) (hA : Prov Γ (App u v w))
    (hGu : Prov Γ (AllGt c u)) (hGv : Prov Γ (AllGt c v)) : Prov Γ (AllGt c w) := by
  let F (u' c' v' w' : Term) : Form := .imp (App u' v' w') (.imp (AllGt c' u') (.imp (AllGt c' v') (AllGt c' w')))
  have hB : ∀ u' c' v' w', AllBoundIn 800 906 (F u' c' v' w') := fun _ _ _ _ =>
    allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (allGt_boundIn _ _) (allBoundIn_imp (allGt_boundIn _ _) (allGt_boundIn _ _)))
  have hFV : ∀ u' c' v' w' z, z ∈ (F u' c' v' w').freeVars →
      z ∈ u'.vars ∨ z ∈ c'.vars ∨ z ∈ v'.vars ∨ z ∈ w'.vars := fun _ _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4
    · rcases app_freeVars _ _ _ z h1 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases allGt_freeVars _ _ z h2 with h | h; exact Or.inr (Or.inl h); exact Or.inl h
    · rcases allGt_freeVars _ _ z h3 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))
    · rcases allGt_freeVars _ _ z h4 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))
  have hSub : ∀ u' c' v' w' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F u' c' v' w').subst v s = F (u'.subst v s) (c'.subst v s) (v'.subst v s) (w'.subst v s) :=
    fun _ _ _ _ v hv _ => by
      simp only [F, Form.subst, app_subst _ _ _ v (hv.imp (by omega) id), allGt_subst _ _ v (hv.imp (by omega) id)]
  have hAll := word_ind_fn3 (Γ := Γ) F hB hFV hSub
    (impI (impI (impI (allGt_congr (to900v 710) (to900v 711) (to900v 710) (to900v 712)
      (eqRefl _) (eqSymm (app_elim_nil (tbv 711) (tbv 712) (weakHead (weakHead assumeHead)))) assumeHead))))
    (impI (impI (impI (by
      let Δ0 := [AllGt (.var 710) (.var 711), AllGt (.var 710) (consT (.var 702) (.var 703)),
                 App (consT (.var 702) (.var 703)) (.var 711) (.var 712),
                 .all 710 (.all 711 (.all 712 (F (.var 703) (.var 710) (.var 711) (.var 712)))),
                 IsWord (.var 703)]
      have hEx : Prov Δ0 _ := app_elim_cons 720 (by decide) (tbv 702) (tbv 703) (tbv 711) (tbv 712)
        (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (weakHead (weakHead assumeHead))
      have hFr720 : FreshInCtx 720 Δ0 :=
        freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (allGt_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
            (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]) (by simp [Term.vars]))
              (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                                   rcases hFV _ _ _ _ 720 hm.1.1.1 with h | h | h | h <;> simp [Term.vars] at h)
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _)))))
      refine exE 720 hFr720 (allGt_not_free (by simp [Term.vars]) (by simp [Term.vars])) hEx ?_
      let Δ1 := Form.and (.eq (.var 712) (consT (.var 702) (.var 720))) (App (.var 703) (.var 711) (.var 720)) :: Δ0
      have hG : Prov Δ1 _ := allGt_elim_cons (tbv 710) (tbv 702) (tbv 703) (weakHead (weakHead assumeHead))
      have hIH : Prov Δ1 _ := inst_all_fn3 (fun c' v' w' => F (.var 703) c' v' w') (fun _ _ _ => hB _ _ _ _)
        (fun z hz => by rcases hFV _ _ _ _ z hz with h | h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ _ v hv s => by simp only [hSub _ _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (tbv 720) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hG720 : Prov Δ1 (AllGt (.var 710) (.var 720)) :=
        impE (impE (impE hIH (andER assumeHead)) (andER hG)) (weakHead assumeHead)
      exact allGt_congr (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 720))) (to900v 710) (to900v 712)
        (eqRefl _) (eqSymm (andEL assumeHead)) (allGt_cons (tbv 710) (tbv 702) (tbv 720) (andEL hG) hG720)))))
    hu hc hv hw hWu
  exact impE (impE (impE hAll hA) hGu) hGv

theorem allGt_rev {Γ : List Form} {c u v : Term}
    (hc : TermBelow 800 c) (hu : TermBelow 800 u) (hv : TermBelow 800 v)
    (hWu : Prov Γ (IsWord u)) (hR : Prov Γ (Rev u v)) (hG : Prov Γ (AllGt c u)) :
    Prov Γ (AllGt c v) := by
  let F (u' c' v' : Term) : Form := .imp (Rev u' v') (.imp (AllGt c' u') (AllGt c' v'))
  have hB : ∀ u' c' v', AllBoundIn 800 906 (F u' c' v') := fun _ _ _ =>
    allBoundIn_imp (rev_boundIn _ _) (allBoundIn_imp (allGt_boundIn _ _) (allGt_boundIn _ _))
  have hFV : ∀ u' c' v' z, z ∈ (F u' c' v').freeVars → z ∈ u'.vars ∨ z ∈ c'.vars ∨ z ∈ v'.vars := fun _ _ _ z hz => by
    simp only [F, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3
    · rcases rev_freeVars _ _ z h1 with h | h; exact Or.inl h; exact Or.inr (Or.inr h)
    · rcases allGt_freeVars _ _ z h2 with h | h; exact Or.inr (Or.inl h); exact Or.inl h
    · rcases allGt_freeVars _ _ z h3 with h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h)
  have hSub : ∀ u' c' v' v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F u' c' v').subst v s = F (u'.subst v s) (c'.subst v s) (v'.subst v s) :=
    fun _ _ _ v hv _ => by
      simp only [F, Form.subst, rev_subst _ _ v (hv.imp (by omega) id), allGt_subst _ _ v (hv.imp (by omega) id)]
  have hAll := word_ind_fn2 (Γ := Γ) F hB hFV hSub
    (impI (impI (allGt_congr (to900v 710) (to900 tb0) (to900v 710) (to900v 711)
      (eqRefl _) (eqSymm (revAcc_elim_nil tb0 (tbv 711) (weakHead assumeHead))) (allGt_nil (tbv 710)))))
    (impI (impI (by
      let Δ0 := [AllGt (.var 710) (consT (.var 702) (.var 703)),
                 Rev (consT (.var 702) (.var 703)) (.var 711),
                 .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))),
                 IsWord (.var 703)]
      have hFr0 : ∀ u, 720 ≤ u → u ≤ 721 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (allGt_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
          (freshInCtx_cons (rev_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)) (by simp [Term.vars]; omega))
            (freshInCtx_cons (by intro hm; simp only [Form.freeVars, List.mem_filter] at hm
                                 rcases hFV _ _ _ u hm.1.1 with h | h | h <;> simp [Term.vars] at h <;> omega)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF : ∀ u, 720 ≤ u → u ≤ 721 → u ∉ (AllGt (.var 710) (.var 711)).freeVars :=
        fun u hlo hhi => allGt_not_free (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)
      have hExR : Prov Δ0 _ := rev_total 720 (by decide) (tbv 703) (by simp [Term.vars]) (weakHead (weakHead (weakHead assumeHead)))
      refine exE 720 (hFr0 720 (by omega) (by omega)) (hGNF 720 (by omega) (by omega)) hExR ?_
      let Δ1 := Rev (.var 703) (.var 720) :: Δ0
      have hWr : Prov Δ1 (IsWord (.var 720)) := rev_isWord (tbv 703) (tbv 720)
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) assumeHead
      have hExA : Prov Δ1 _ := app_total 721 (by decide) (tbv 720) (termBelow_consT (tbv 702) tb0)
        (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWr
      refine exE 721 (freshInCtx_cons (rev_not_free (by simp [Term.vars]) (by simp [Term.vars])) (hFr0 721 (by omega) (by omega)))
        (hGNF 721 (by omega) (by omega)) hExA ?_
      let Δ2 := App (.var 720) (consT (.var 702) .zero) (.var 721) :: Δ1
      have hG : Prov Δ2 _ := allGt_elim_cons (tbv 710) (tbv 702) (tbv 703) (weakHead (weakHead assumeHead))
      have hIH : Prov Δ2 _ := inst_all_fn2 (fun c' v' => F (.var 703) c' v') (fun _ _ => hB _ _ _)
        (fun z hz => by rcases hFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by simp only [hSub _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 720) (weakHead (weakHead (weakHead (weakHead assumeHead))))
      have hGr : Prov Δ2 (AllGt (.var 710) (.var 720)) := impE (impE hIH (weakHead assumeHead)) (andER hG)
      have hG1 : Prov Δ2 (AllGt (.var 710) (consT (.var 702) .zero)) :=
        allGt_cons (tbv 710) (tbv 702) tb0 (andEL hG) (allGt_nil (tbv 710))
      have hGa : Prov Δ2 (AllGt (.var 710) (.var 721)) :=
        allGt_app (tbv 710) (tbv 720) (termBelow_consT (tbv 702) tb0) (tbv 721) (weakHead hWr) assumeHead hGr hG1
      have hEq : Prov Δ2 (.eq (.var 721) (.var 711)) :=
        rev_unique (termBelow_consT (tbv 702) (tbv 703)) (tbv 721) (tbv 711)
          (isWord_cons (tbv 702) (tbv 703) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
          (rev_cons (tbv 702) (tbv 703) (tbv 720) (tbv 721)
            (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) (weakHead assumeHead) assumeHead)
          (weakHead (weakHead (weakHead assumeHead)))
      exact allGt_congr (to900v 710) (to900v 721) (to900v 710) (to900v 711) (eqRefl _) hEq hGa)))
    hu hc hv hWu
  exact impE (impE hAll hR) hG

theorem allGt_mono {Γ : List Form} {c1 c2 xs : Term}
    (hc1 : TermBelow 800 c1) (hc2 : TermBelow 800 c2) (hxs : TermBelow 800 xs)
    (hW : Prov Γ (IsWord xs)) (hle : Prov Γ (.le c1 c2)) (hG : Prov Γ (AllGt c2 xs)) :
    Prov Γ (AllGt c1 xs) := by
  let F (x a b : Term) : Form := .imp (.le a b) (.imp (AllGt b x) (AllGt a x))
  have hB : ∀ x a b, AllBoundIn 800 906 (F x a b) := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_le _ _ _ _) (allBoundIn_imp (allGt_boundIn _ _) (allGt_boundIn _ _))
  have hFV : ∀ x a b z, z ∈ (F x a b).freeVars → z ∈ x.vars ∨ z ∈ a.vars ∨ z ∈ b.vars := fun _ _ _ z hz => by
    simp only [F, Form.le, Form.freeVars, List.mem_append] at hz
    rcases hz with (h | h) | h2 | h3
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simpa [Term.vars] using h))
    · rcases allGt_freeVars _ _ z h2 with h | h; exact Or.inr (Or.inr h); exact Or.inl h
    · rcases allGt_freeVars _ _ z h3 with h | h; exact Or.inr (Or.inl h); exact Or.inl h
  have hSub : ∀ x a b v, (v < 800 ∨ 906 ≤ v) → ∀ s, (F x a b).subst v s = F (x.subst v s) (a.subst v s) (b.subst v s) :=
    fun _ _ _ v hv _ => by simp only [F, Form.le, Form.subst, Term.subst, allGt_subst _ _ v (hv.imp (by omega) id)]
  have hAll := word_ind_fn2 (Γ := Γ) F hB hFV hSub
    (impI (impI (allGt_nil (tbv 710))))
    (impI (impI (by
      let Δ := [AllGt (.var 711) (consT (.var 702) (.var 703)), .le (.var 710) (.var 711),
                .all 710 (.all 711 (F (.var 703) (.var 710) (.var 711))), IsWord (.var 703)]
      have hG : Prov Δ _ := allGt_elim_cons (tbv 711) (tbv 702) (tbv 703) assumeHead
      have hIH : Prov Δ _ := inst_all_fn2 (fun a b => F (.var 703) a b) (fun _ _ => hB _ _ _)
        (fun z hz => by rcases hFV _ _ _ z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (fun _ _ v hv s => by simp only [hSub _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
        (tbv 710) (tbv 711) (weakHead (weakHead assumeHead))
      exact allGt_cons (tbv 710) (tbv 702) (tbv 703)
        (leLtTransCtx (weakHead assumeHead) (andEL hG)) (impE (impE hIH (weakHead assumeHead)) (andER hG)))))
    hxs hc1 hc2 hW
  exact impE (impE hAll hle) hG

/-! ## 3. `Plan(c, accum, ds, B, rem)`: Nearest-Lower-Digit Split -/

def planBody : HornBody :=
  .or
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.pure (.and (.eq (.var hornV) (tup5 (.var hv0) (.var hv1) (consT (.var hv2) (.var hv3)) (.var hv1) (consT (.var hv2) (.var hv3))))
                   (.le (.var hv2) (.var hv0))))))))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.pure (.and (.eq (.var hornV) (tup5 (.var hv0) (.var hv1) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5)))
                         (.lt (.var hv0) (.var hv2))))
            (.req (tup5 (.var hv0) (consT (.var hv2) (.var hv1)) (.var hv3) (.var hv4) (.var hv5))))))))))

theorem planBody_valid : planBody.Valid [] := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide, by decide, ?_, ?_⟩
  · exact valid_pure_and_qf
      (valid_pure_eq (vars_in_bound_var (Or.inl rfl))
        (vars_in_bound_tup5 (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
          (vars_in_bound_var (by decide))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))))
      (valid_pure_le (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact valid_pure_and_qf
      (valid_pure_eq (vars_in_bound_var (Or.inl rfl))
        (vars_in_bound_tup5 (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))
          (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
          (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide))))
      (valid_pure_lt (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
  · exact valid_req (vars_in_bound_tup5 (vars_in_bound_var (by decide))
      (vars_in_bound_consT (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))
      (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)) (vars_in_bound_var (by decide)))

def Plan (c accum ds B rem : Term) : Form := hornDerivable planBody (tup5 c accum ds B rem)

theorem plan_boundIn (c accum ds B rem : Term) : AllBoundIn 800 906 (Plan c accum ds B rem) :=
  hornDerivable_boundIn planBody_valid (tup5 c accum ds B rem)

theorem plan_freeVars (c accum ds B rem : Term) :
    ∀ z ∈ (Plan c accum ds B rem).freeVars,
      z ∈ c.vars ∨ z ∈ accum.vars ∨ z ∈ ds.vars ∨ z ∈ B.vars ∨ z ∈ rem.vars := fun z hz => by
  have hm := hornDerivable_freeVars planBody_valid (tup5 c accum ds B rem) z hz
  rcases (pairT_vars c _ z).mp hm with h1 | h2
  · exact Or.inl h1
  · rcases (pairT_vars accum _ z).mp h2 with h2 | h3
    · exact Or.inr (Or.inl h2)
    · rcases (pairT_vars ds _ z).mp h3 with h3 | h4
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr ((pairT_vars B rem z).mp h4)))

theorem plan_not_free {c accum ds B rem : Term} {z : Nat}
    (h1 : z ∉ c.vars) (h2 : z ∉ accum.vars) (h3 : z ∉ ds.vars) (h4 : z ∉ B.vars) (h5 : z ∉ rem.vars) :
    z ∉ (Plan c accum ds B rem).freeVars := fun hm => by
  rcases plan_freeVars c accum ds B rem z hm with h | h | h | h | h
  · exact h1 h
  · exact h2 h
  · exact h3 h
  · exact h4 h
  · exact h5 h

theorem plan_subst (c accum ds B rem : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (Plan c accum ds B rem).subst x s =
    Plan (c.subst x s) (accum.subst x s) (ds.subst x s) (B.subst x s) (rem.subst x s) := by
  simpa only [Plan, tup5, tup4, tup3, pairT_subst] using hornDerivable_subst planBody_valid (tup5 c accum ds B rem) hx s

theorem plan_eval_subst (t : Term) :
    (planBody.eval (hornDerivable planBody)).subst hornV t =
    .or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
          (.and (.eq t (tup5 (.var hv0) (.var hv1) (consT (.var hv2) (.var hv3)) (.var hv1) (consT (.var hv2) (.var hv3))))
                (.le (.var hv2) (.var hv0)))))))
        (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
          (.and (.and (.eq t (tup5 (.var hv0) (.var hv1) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5)))
                      (.lt (.var hv0) (.var hv2)))
                (Plan (.var hv0) (consT (.var hv2) (.var hv1)) (.var hv3) (.var hv4) (.var hv5))))))))) := by
  change (Form.or (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3
      (.and (.eq (.var hornV) (tup5 (.var hv0) (.var hv1) (consT (.var hv2) (.var hv3)) (.var hv1) (consT (.var hv2) (.var hv3))))
            (.le (.var hv2) (.var hv0)))))))
    (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5
      (.and (.and (.eq (.var hornV) (tup5 (.var hv0) (.var hv1) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5)))
                  (.lt (.var hv0) (.var hv2)))
            (Plan (.var hv0) (consT (.var hv2) (.var hv1)) (.var hv3) (.var hv4) (.var hv5)))))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.le, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide,
    show hv3 ≠ hornV by decide, show hv4 ≠ hornV by decide, show hv5 ≠ hornV by decide, ↓reduceIte,
    tup5, pairT_subst, consT_subst, plan_subst _ _ _ _ _ hornV (Or.inl (by decide)), Term.subst]

theorem plan_congr {Γ : List Form} {c1 a1 d1 b1 r1 c2 a2 d2 b2 r2 : Term}
    (hc1 : TermOutside 900 906 c1) (ha1 : TermOutside 900 906 a1) (hd1 : TermOutside 900 906 d1)
    (hb1 : TermOutside 900 906 b1) (hr1 : TermOutside 900 906 r1)
    (hc2 : TermOutside 900 906 c2) (ha2 : TermOutside 900 906 a2) (hd2 : TermOutside 900 906 d2)
    (hb2 : TermOutside 900 906 b2) (hr2 : TermOutside 900 906 r2)
    (ec : Prov Γ (.eq c1 c2)) (ea : Prov Γ (.eq a1 a2)) (ed : Prov Γ (.eq d1 d2))
    (eb : Prov Γ (.eq b1 b2)) (er : Prov Γ (.eq r1 r2))
    (h : Prov Γ (Plan c1 a1 d1 b1 r1)) : Prov Γ (Plan c2 a2 d2 b2 r2) :=
  hornDerivable_congr_any planBody_valid
    (termOutside_tup5 hc1 ha1 hd1 hb1 hr1) (termOutside_tup5 hc2 ha2 hd2 hb2 hr2)
    (tup5_congr ec ea ed eb er) h

theorem plan_le {Γ : List Form} {c accum d rest : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hd : TermBelow 800 d) (hr : TermBelow 800 rest)
    (hle : Prov Γ (.le d c)) :
    Prov Γ (Plan c accum (consT d rest) accum (consT d rest)) := by
  refine horn_intro planBody_valid
    (termBelow_tup5 hc ha (termBelow_consT hd hr) ha (termBelow_consT hd hr)) ?_
  rw [plan_eval_subst]
  refine orIL ?_
  refine exI_below hv0 c _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _))))) hc ?_
  simp only [Form.ex, Form.and, Form.le, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide,
    show hv3 ≠ hv0 by decide, ↓reduceIte, tup5, pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free c hv0 c (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv0 c (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv0 c (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv0 c (termBelow_not_mem hr (by omega))]
  refine exI_below hv1 accum _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _)))) ha ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, ↓reduceIte,
    pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free c hv1 accum (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv1 accum (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv1 accum (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv1 accum (termBelow_not_mem hr (by omega))]
  refine exI_below hv2 d _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _))) hd ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, ↓reduceIte, pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free c hv2 d (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv2 d (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv2 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv2 d (termBelow_not_mem hr (by omega))]
  refine exI_below hv3 rest _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _)) hr ?_
  simp only [Form.subst, ↓reduceIte, pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free c hv3 rest (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv3 rest (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv3 rest (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv3 rest (termBelow_not_mem hr (by omega))]
  exact andI (eqRefl _) hle

theorem plan_gt {Γ : List Form} {c accum d rest B rem : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hd : TermBelow 800 d) (hr : TermBelow 800 rest)
    (hB : TermBelow 800 B) (hrem : TermBelow 800 rem)
    (hlt : Prov Γ (.lt c d)) (h : Prov Γ (Plan c (consT d accum) rest B rem)) :
    Prov Γ (Plan c accum (consT d rest) B rem) := by
  refine horn_intro planBody_valid (termBelow_tup5 hc ha (termBelow_consT hd hr) hB hrem) ?_
  rw [plan_eval_subst]
  refine orIR ?_
  have hB0 : ∀ a b c' d' e' f', AllBoundIn 800 906
      (.and (.and (.eq (tup5 c accum (consT d rest) B rem) (tup5 a b (consT c' d') e' f')) (.lt a c'))
            (Plan a (consT c' b) d' e' f')) := fun _ _ _ _ _ _ =>
    allBoundIn_and (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_lt _ _ _ _)) (plan_boundIn _ _ _ _ _)
  refine exI_below hv0 c _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)))))) hc ?_
  simp only [Form.ex, Form.and, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide,
    show hv3 ≠ hv0 by decide, show hv4 ≠ hv0 by decide, show hv5 ≠ hv0 by decide, ↓reduceIte,
    tup5, pairT_subst, consT_subst, plan_subst _ _ _ _ _ hv0 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free c hv0 c (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv0 c (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv0 c (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv0 c (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free B hv0 c (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free rem hv0 c (termBelow_not_mem hrem (by omega))]
  refine exI_below hv1 accum _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _))))) ha ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, show hv3 ≠ hv1 by decide, show hv4 ≠ hv1 by decide,
    show hv5 ≠ hv1 by decide, ↓reduceIte, pairT_subst, consT_subst, plan_subst _ _ _ _ _ hv1 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free c hv1 accum (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv1 accum (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv1 accum (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv1 accum (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free B hv1 accum (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free rem hv1 accum (termBelow_not_mem hrem (by omega))]
  refine exI_below hv2 d _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)))) hd ?_
  simp only [Form.subst, show hv3 ≠ hv2 by decide, show hv4 ≠ hv2 by decide, show hv5 ≠ hv2 by decide, ↓reduceIte,
    pairT_subst, consT_subst, plan_subst _ _ _ _ _ hv2 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free c hv2 d (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv2 d (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv2 d (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv2 d (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free B hv2 d (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free rem hv2 d (termBelow_not_mem hrem (by omega))]
  refine exI_below hv3 rest _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _))) hr ?_
  simp only [Form.subst, show hv4 ≠ hv3 by decide, show hv5 ≠ hv3 by decide, ↓reduceIte,
    pairT_subst, consT_subst, plan_subst _ _ _ _ _ hv3 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free c hv3 rest (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv3 rest (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv3 rest (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv3 rest (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free B hv3 rest (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free rem hv3 rest (termBelow_not_mem hrem (by omega))]
  refine exI_below hv4 B _ (allBoundIn_ex (by omega) (by omega) (hB0 _ _ _ _ _ _)) hB ?_
  simp only [Form.subst, show hv5 ≠ hv4 by decide, ↓reduceIte,
    pairT_subst, consT_subst, plan_subst _ _ _ _ _ hv4 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free c hv4 B (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv4 B (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv4 B (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv4 B (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free B hv4 B (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free rem hv4 B (termBelow_not_mem hrem (by omega))]
  refine exI_below hv5 rem _ (hB0 _ _ _ _ _ _) hrem ?_
  simp only [Form.subst, ↓reduceIte,
    pairT_subst, consT_subst, plan_subst _ _ _ _ _ hv5 (Or.inl (by decide)), Term.subst,
    term_subst_of_not_free c hv5 rem (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum hv5 rem (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free d hv5 rem (termBelow_not_mem hd (by omega)),
    term_subst_of_not_free rest hv5 rem (termBelow_not_mem hr (by omega)),
    term_subst_of_not_free B hv5 rem (termBelow_not_mem hB (by omega)),
    term_subst_of_not_free rem hv5 rem (termBelow_not_mem hrem (by omega))]
  exact andI (andI (eqRefl _) hlt) h

theorem plan_elim_nil {Γ : List Form} {c accum B rem : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hB : TermBelow 800 B) (hrem : TermBelow 800 rem)
    (h : Prov Γ (Plan c accum .zero B rem)) : Prov Γ .bot := by
  have hClosed : Prov [] (.imp (Plan c accum .zero B rem) .bot) := by
    refine impI ?_
    have he := horn_elim planBody_valid (termBelow_tup5 hc ha tb0 hB hrem)
      (assumeHead (Γ := []) (p := Plan c accum .zero B rem))
    rw [plan_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (Plan c accum .zero B rem).freeVars := fun z hz =>
      plan_not_free (termBelow_not_mem hc hz) (termBelow_not_mem ha hz) (by simp [Term.vars])
        (termBelow_not_mem hB hz) (termBelow_not_mem hrem hz)
    refine orE he ?_ ?_
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)) (freshInCtx_nil _)))
        (by decide) (by decide) (by decide) (by decide) assumeHead ?_
      exact negE (cons_ne_zero (.var hv2) (.var hv3)) (eqSymm (andEL (andER (andER (tup5_inj (andEL (assumeHead : Prov [_, _, _] _)))))))
    · refine exE5 hv0 hv1 hv2 hv3 hv4
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)) (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))) (freshInCtx_cons (hNF hv4 (by omega)) (freshInCtx_nil _)))
        (by decide) (by decide) (by decide) (by decide) (by decide) assumeHead ?_
      refine exE hv5
        (freshInCtx_cons (not_mem_freeVars_ex_self hv5 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _)))))))))))
            (freshInCtx_cons (hNF hv5 (by omega)) (freshInCtx_nil _))))
        (by decide) assumeHead ?_
      exact negE (cons_ne_zero (.var hv2) (.var hv3)) (eqSymm (andEL (andER (andER (tup5_inj (andEL (andEL (assumeHead : Prov [_, _, _, _] _))))))))
  exact impE (ofDerives hClosed) h

theorem plan_elim_cons {Γ : List Form} {c accum d rest B rem : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hd : TermBelow 800 d) (hr : TermBelow 800 rest)
    (hB : TermBelow 800 B) (hrem : TermBelow 800 rem)
    (h : Prov Γ (Plan c accum (consT d rest) B rem)) :
    Prov Γ (.or (.and (.le d c) (.and (.eq B accum) (.eq rem (consT d rest))))
                (.and (.lt c d) (Plan c (consT d accum) rest B rem))) := by
  let Q := Form.or (.and (.le d c) (.and (.eq B accum) (.eq rem (consT d rest))))
                   (.and (.lt c d) (Plan c (consT d accum) rest B rem))
  have hClosed : Prov [] (.imp (Plan c accum (consT d rest) B rem) Q) := by
    refine impI ?_
    have he := horn_elim planBody_valid (termBelow_tup5 hc ha (termBelow_consT hd hr) hB hrem)
      (assumeHead (Γ := []) (p := Plan c accum (consT d rest) B rem))
    rw [plan_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (Plan c accum (consT d rest) B rem).freeVars ∧ z ∉ Q.freeVars := fun z hz =>
      ⟨plan_not_free (termBelow_not_mem hc hz) (termBelow_not_mem ha hz)
         (not_mem_consT (termBelow_not_mem hd hz) (termBelow_not_mem hr hz))
         (termBelow_not_mem hB hz) (termBelow_not_mem hrem hz),
       not_mem_freeVars_or
         (not_mem_freeVars_and
           (by intro hm; rcases List.mem_append.mp hm with hm | hm; exact termBelow_not_mem hd hz hm; exact termBelow_not_mem hc hz (by simpa [Term.vars] using hm))
           (not_mem_freeVars_and (not_mem_freeVars_eq_pair (termBelow_not_mem hB hz) (termBelow_not_mem ha hz))
             (not_mem_freeVars_eq_pair (termBelow_not_mem hrem hz) (not_mem_consT (termBelow_not_mem hd hz) (termBelow_not_mem hr hz)))))
         (not_mem_freeVars_and
           (by intro hm; rcases List.mem_append.mp hm with hm | hm; exact termBelow_not_mem hc hz hm; exact termBelow_not_mem hd hz hm)
           (plan_not_free (termBelow_not_mem hc hz) (not_mem_consT (termBelow_not_mem hd hz) (termBelow_not_mem ha hz))
             (termBelow_not_mem hr hz) (termBelow_not_mem hB hz) (termBelow_not_mem hrem hz)))⟩
    refine orE he ?_ ?_
    · refine exE4 hv0 hv1 hv2 hv3
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 assumeHead ?_
      let bL := Form.and (.eq (tup5 c accum (consT d rest) B rem) (tup5 (.var hv0) (.var hv1) (consT (.var hv2) (.var hv3)) (.var hv1) (consT (.var hv2) (.var hv3)))) (.le (.var hv2) (.var hv0))
      let Δ := [bL, .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 bL))), Plan c accum (consT d rest) B rem]
      have hB' : Prov Δ bL := assumeHead
      have hi : Prov Δ _ := tup5_inj (andEL hB')
      have hcEq : Prov Δ (.eq c (.var hv0)) := andEL hi
      have haEq : Prov Δ (.eq accum (.var hv1)) := andEL (andER hi)
      have hdsEq : Prov Δ (.eq (consT d rest) (consT (.var hv2) (.var hv3))) := andEL (andER (andER hi))
      have hBEq : Prov Δ (.eq B (.var hv1)) := andEL (andER (andER (andER hi)))
      have hremEq : Prov Δ (.eq rem (consT (.var hv2) (.var hv3))) := andER (andER (andER (andER hi)))
      have hdEq : Prov Δ (.eq d (.var hv2)) := andEL (cons_inj hdsEq)
      have hle : Prov Δ (.le d c) := leRwR d (eqSymm hcEq) (leRwL (.var hv0) (eqSymm hdEq) (andER hB'))
      exact orIL (andI hle (andI (eqTrans hBEq (eqSymm haEq)) (eqTrans hremEq (eqSymm hdsEq))))
    · refine exE5 hv0 hv1 hv2 hv3 hv4
        (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _))))) (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv3 _))))))) (freshInCtx_cons (hNF hv3 (by omega)).1 (freshInCtx_nil _)))
        (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv4 _))))))))) (freshInCtx_cons (hNF hv4 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 (hNF hv1 (by omega)).2 (hNF hv2 (by omega)).2 (hNF hv3 (by omega)).2 (hNF hv4 (by omega)).2 assumeHead ?_
      refine exE hv5
        (freshInCtx_cons (not_mem_freeVars_ex_self hv5 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv5 _)))))))))))
            (freshInCtx_cons (hNF hv5 (by omega)).1 (freshInCtx_nil _))))
        (hNF hv5 (by omega)).2 assumeHead ?_
      let bR := Form.and (.and (.eq (tup5 c accum (consT d rest) B rem) (tup5 (.var hv0) (.var hv1) (consT (.var hv2) (.var hv3)) (.var hv4) (.var hv5))) (.lt (.var hv0) (.var hv2)))
        (Plan (.var hv0) (consT (.var hv2) (.var hv1)) (.var hv3) (.var hv4) (.var hv5))
      let Δ := [bR, .ex hv5 bR, .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4 (.ex hv5 bR))))), Plan c accum (consT d rest) B rem]
      have hB' : Prov Δ bR := assumeHead
      have hi : Prov Δ _ := tup5_inj (andEL (andEL hB'))
      have hcEq : Prov Δ (.eq (.var hv0) c) := eqSymm (andEL hi)
      have haEq : Prov Δ (.eq (.var hv1) accum) := eqSymm (andEL (andER hi))
      have hci : Prov Δ _ := cons_inj (andEL (andER (andER hi)))
      have hdEq : Prov Δ (.eq (.var hv2) d) := eqSymm (andEL hci)
      have hrEq : Prov Δ (.eq (.var hv3) rest) := eqSymm (andER hci)
      have hBEq : Prov Δ (.eq (.var hv4) B) := eqSymm (andEL (andER (andER (andER hi))))
      have hremEq : Prov Δ (.eq (.var hv5) rem) := eqSymm (andER (andER (andER (andER hi))))
      have hlt : Prov Δ (.lt c d) := ltRwR c hdEq (ltRwL (.var hv2) hcEq (andER (andEL hB')))
      have hPl : Prov Δ (Plan c (consT d accum) rest B rem) :=
        plan_congr (to900v hv0) (termOutside_consT (to900v hv2) (to900v hv1)) (to900v hv3) (to900v hv4) (to900v hv5)
          (to900 hc) (to900 (termBelow_consT hd ha)) (to900 hr) (to900 hB) (to900 hrem)
          hcEq (cons_congr hdEq haEq) hrEq hBEq hremEq (andER hB')
      exact orIR (andI hlt hPl)
  exact impE (ofDerives hClosed) h

theorem plan_elim_cons_le {Γ : List Form} {c accum d rest B rem : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hd : TermBelow 800 d) (hr : TermBelow 800 rest)
    (hB : TermBelow 800 B) (hrem : TermBelow 800 rem)
    (hle : Prov Γ (.le d c)) (h : Prov Γ (Plan c accum (consT d rest) B rem)) :
    Prov Γ (.and (.eq B accum) (.eq rem (consT d rest))) :=
  orE (plan_elim_cons hc ha hd hr hB hrem h)
    (andER assumeHead)
    (botE (negE (ltIrrefl c) (ltLeTransCtx (andEL assumeHead) (weakHead hle))))

theorem plan_elim_cons_gt {Γ : List Form} {c accum d rest B rem : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hd : TermBelow 800 d) (hr : TermBelow 800 rest)
    (hB : TermBelow 800 B) (hrem : TermBelow 800 rem)
    (hlt : Prov Γ (.lt c d)) (h : Prov Γ (Plan c accum (consT d rest) B rem)) :
    Prov Γ (Plan c (consT d accum) rest B rem) :=
  orE (plan_elim_cons hc ha hd hr hB hrem h)
    (botE (negE (ltIrrefl c) (ltLeTransCtx (weakHead hlt) (andEL assumeHead))))
    (andER assumeHead)

theorem plan_isWord {Γ : List Form} {c accum ds B rem : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hds : TermBelow 800 ds)
    (hB : TermBelow 800 B) (hrem : TermBelow 800 rem)
    (hWds : Prov Γ (IsWord ds)) (hWa : Prov Γ (IsWord accum)) (hP : Prov Γ (Plan c accum ds B rem)) :
    Prov Γ (.and (IsWord B) (IsWord rem)) := by
  let F (d' c' a' b' r' : Term) : Form :=
    .imp (IsWord a') (.imp (Plan c' a' d' b' r') (.and (IsWord b') (IsWord r')))
  have hBound : ∀ d' c' a' b' r', AllBoundIn 800 906 (F d' c' a' b' r') := fun _ _ _ _ _ =>
    allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (plan_boundIn _ _ _ _ _)
      (allBoundIn_and (isWord_boundIn _) (isWord_boundIn _)))
  have hFV : ∀ d' c' a' b' r' z, z ∈ (F d' c' a' b' r').freeVars →
      z ∈ d'.vars ∨ z ∈ c'.vars ∨ z ∈ a'.vars ∨ z ∈ b'.vars ∨ z ∈ r'.vars := fun _ _ _ _ _ z hz => by
    simp only [F, Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4
    · exact Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h1)))
    · rcases plan_freeVars _ _ _ _ _ z h2 with h | h | h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h3))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (isWord_freeVars _ z h4))))
  have hSub : ∀ d' c' a' b' r' v, (v < 800 ∨ 906 ≤ v) → ∀ s,
      (F d' c' a' b' r').subst v s = F (d'.subst v s) (c'.subst v s) (a'.subst v s) (b'.subst v s) (r'.subst v s) :=
    fun _ _ _ _ _ v hv _ => by
      simp only [F, Form.and, Form.subst, isWord_subst _ v (hv.imp (by omega) id),
        plan_subst _ _ _ _ _ v (hv.imp (by omega) id)]
  have hAll := word_ind_fn4 (Γ := Γ) F hBound hFV hSub
    (impI (impI (botE (plan_elim_nil (tbv 710) (tbv 711) (tbv 712) (tbv 713) assumeHead))))
    (impI (impI (by
      let Δ := [Plan (.var 710) (.var 711) (consT (.var 702) (.var 703)) (.var 712) (.var 713),
                IsWord (.var 711),
                .all 710 (.all 711 (.all 712 (.all 713 (F (.var 703) (.var 710) (.var 711) (.var 712) (.var 713))))),
                IsWord (.var 703)]
      refine orE (plan_elim_cons (tbv 710) (tbv 711) (tbv 702) (tbv 703) (tbv 712) (tbv 713) (assumeHead : Prov Δ _)) ?_ ?_
      · refine andI
          (isWord_congr (to900v 711) (to900v 712) (eqSymm (andEL (andER assumeHead))) (weakHead (weakHead assumeHead)))
          (isWord_congr (to900 (termBelow_consT (tbv 702) (tbv 703))) (to900v 713) (eqSymm (andER (andER assumeHead)))
            (isWord_cons (tbv 702) (tbv 703) (weakHead (weakHead (weakHead (weakHead assumeHead))))))
      · let Δr := Form.and (.lt (.var 710) (.var 702)) (Plan (.var 710) (consT (.var 702) (.var 711)) (.var 703) (.var 712) (.var 713)) :: Δ
        have hIH : Prov Δr _ := inst_all_fn4 (fun c' a' b' r' => F (.var 703) c' a' b' r')
          (fun _ _ _ _ => hBound _ _ _ _ _)
          (fun z hz => by rcases hFV _ _ _ _ _ z hz with h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (fun _ _ _ _ v hv s => by simp only [hSub _ _ _ _ _ v (hv.imp (fun h => h.2) id) s, Term.subst, show (703 : Nat) ≠ v by omega, ↓reduceIte])
          (tbv 710) (termBelow_consT (tbv 702) (tbv 711)) (tbv 712) (tbv 713)
          (weakHead (weakHead (weakHead assumeHead)))
        exact impE (impE hIH (isWord_cons (tbv 702) (tbv 711) (weakHead (weakHead assumeHead)))) (andER assumeHead))))
    hds hc ha hB hrem hWds
  exact impE (impE hAll hWa) hP

theorem plan_unique {Γ : List Form} {c accum ds B1 rem1 B2 rem2 : Term}
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hds : TermBelow 800 ds)
    (hB1 : TermBelow 800 B1) (hr1 : TermBelow 800 rem1) (hB2 : TermBelow 800 B2) (hr2 : TermBelow 800 rem2)
    (hWds : Prov Γ (IsWord ds))
    (h1 : Prov Γ (Plan c accum ds B1 rem1)) (h2 : Prov Γ (Plan c accum ds B2 rem2)) :
    Prov Γ (.and (.eq B1 B2) (.eq rem1 rem2)) := by
  let F (d' a' : Term) : Form :=
    .imp (Plan (.var 600) a' d' (.var 601) (.var 602))
      (.imp (Plan (.var 600) a' d' (.var 603) (.var 604)) (.and (.eq (.var 601) (.var 603)) (.eq (.var 602) (.var 604))))
  let P : Form := .all 710 (F (.var 700) (.var 710))
  have hFB : ∀ d' a', AllBoundIn 800 906 (F d' a') := fun _ _ =>
    allBoundIn_imp (plan_boundIn _ _ _ _ _) (allBoundIn_imp (plan_boundIn _ _ _ _ _)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))
  have hPbound : AllBoundIn 710 906 P := allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hFB _ _))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, F, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨h1' | h2' | h3' | h4', h10⟩
    · rcases plan_freeVars _ _ _ _ _ z h1' with h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    · rcases plan_freeVars _ _ _ _ _ z h2' with h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    · simp [Term.vars] at h3'; rcases h3' with rfl | rfl <;> omega
    · simp [Term.vars] at h4'; rcases h4' with rfl | rfl <;> omega
  have hPsub : ∀ s, P.subst 700 s = .all 710 (F s (.var 710)) := fun s => by
    simp only [P, F, Form.and, Form.subst, show (710 : Nat) ≠ 700 by decide,
      show (600 : Nat) ≠ 700 by decide, show (601 : Nat) ≠ 700 by decide, show (602 : Nat) ≠ 700 by decide,
      show (603 : Nat) ≠ 700 by decide, show (604 : Nat) ≠ 700 by decide, ↓reduceIte,
      plan_subst _ _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      exact allI 710 (freshInCtx_nil _) (impI (impI (botE (plan_elim_nil (tbv 600) (tbv 710) (tbv 601) (tbv 602) (weakHead assumeHead)))))
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : FreshInCtx 710 [.all 710 (F (.var 703) (.var 710)), IsWord (.var 703)] :=
        freshInCtx_cons (not_mem_freeVars_all_self 710 _) (freshInCtx_cons (isWord_not_free (by simp [Term.vars])) (freshInCtx_nil _))
      refine allI 710 hFr (impI (impI ?_))
      let Δ := [Plan (.var 600) (.var 710) (consT (.var 702) (.var 703)) (.var 603) (.var 604),
                Plan (.var 600) (.var 710) (consT (.var 702) (.var 703)) (.var 601) (.var 602),
                .all 710 (F (.var 703) (.var 710)), IsWord (.var 703)]
      refine leOrGt (.var 702) (.var 600) ?_ ?_
      · let Δle := Form.le (.var 702) (.var 600) :: Δ
        have hE1 : Prov Δle _ := plan_elim_cons_le (tbv 600) (tbv 710) (tbv 702) (tbv 703) (tbv 601) (tbv 602)
          assumeHead (weakHead (weakHead assumeHead))
        have hE2 : Prov Δle _ := plan_elim_cons_le (tbv 600) (tbv 710) (tbv 702) (tbv 703) (tbv 603) (tbv 604)
          assumeHead (weakHead assumeHead)
        exact andI (eqTrans (andEL hE1) (eqSymm (andEL hE2))) (eqTrans (andER hE1) (eqSymm (andER hE2)))
      · let Δgt := Form.lt (.var 600) (.var 702) :: Δ
        have hG1 : Prov Δgt _ := plan_elim_cons_gt (tbv 600) (tbv 710) (tbv 702) (tbv 703) (tbv 601) (tbv 602)
          assumeHead (weakHead (weakHead assumeHead))
        have hG2 : Prov Δgt _ := plan_elim_cons_gt (tbv 600) (tbv 710) (tbv 702) (tbv 703) (tbv 603) (tbv 604)
          assumeHead (weakHead assumeHead)
        have hIH : Prov Δgt _ := inst_all_fn1 (fun a' => F (.var 703) a') (fun _ => hFB _ _)
          (fun _ v hv _ => by
            simp only [F, Form.and, Form.subst, plan_subst _ _ _ _ _ v (hv.imp (fun h => by omega) id), Term.subst,
              show (703 : Nat) ≠ v by omega, show (600 : Nat) ≠ v by omega, show (601 : Nat) ≠ v by omega,
              show (602 : Nat) ≠ v by omega, show (603 : Nat) ≠ v by omega, show (604 : Nat) ≠ v by omega, ↓reduceIte])
          (termBelow_consT (tbv 702) (tbv 710)) (weakHead (weakHead (weakHead assumeHead)))
        exact impE (impE hIH hG1) hG2
  -- Instantiate closed 7-var sentence: bounce 603, 604 to 915, 916, then `inst_closed5` on 700, 600, 710, 601, 602!
  have hC : Prov [] (.all 603 (.all 604 (.all 700 (.all 600 (.all 710 (.all 601 (.all 602
      (.imp (IsWord (.var 700)) (F (.var 700) (.var 710)))))))))) := by
    refine allI 603 (freshInCtx_nil _) (allI 604 (freshInCtx_nil _) (allI 700 (freshInCtx_nil _)
      (allI 600 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 601 (freshInCtx_nil _) (allI 602 (freshInCtx_nil _) (impI ?_)))))))
    exact allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW')) assumeHead)
  have hB7 : AllBoundIn 800 906 (.imp (IsWord (.var 700)) (F (.var 700) (.var 710))) :=
    allBoundIn_imp (isWord_boundIn _) (hFB _ _)
  have e603 := allE_ge906 (lo := 0) 603 915 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) hB7))))))) (by omega) hC
  simp only [F, Form.and, Form.subst, show (604 : Nat) ≠ 603 by decide, show (700 : Nat) ≠ 603 by decide,
    show (600 : Nat) ≠ 603 by decide, show (710 : Nat) ≠ 603 by decide, show (601 : Nat) ≠ 603 by decide,
    show (602 : Nat) ≠ 603 by decide, ↓reduceIte, isWord_subst _ 603 (Or.inl (by decide)),
    plan_subst _ _ _ _ _ 603 (Or.inl (by decide)), Term.subst] at e603
  have e604 := allE_ge906 (lo := 0) 604 916 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (allBoundIn_imp (isWord_boundIn _)
          (allBoundIn_imp (plan_boundIn _ _ _ _ _) (allBoundIn_imp (plan_boundIn _ _ _ _ _)
            (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _))))))))))) (by omega) e603
  simp only [Form.subst, show (700 : Nat) ≠ 604 by decide, show (600 : Nat) ≠ 604 by decide,
    show (710 : Nat) ≠ 604 by decide, show (601 : Nat) ≠ 604 by decide, show (602 : Nat) ≠ 604 by decide,
    show (915 : Nat) ≠ 604 by decide, ↓reduceIte, isWord_subst _ 604 (Or.inl (by decide)),
    plan_subst _ _ _ _ _ 604 (Or.inl (by decide)), Term.subst] at e604
  have h5 := inst_closed5 (Γ := []) 700 600 710 601 602
    (.imp (IsWord (.var 700)) (.imp (Plan (.var 600) (.var 710) (.var 700) (.var 601) (.var 602))
      (.imp (Plan (.var 600) (.var 710) (.var 700) (.var 915) (.var 916))
        (.and (.eq (.var 601) (.var 915)) (.eq (.var 602) (.var 916))))))
    ds c accum B1 rem1
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (plan_boundIn _ _ _ _ _)
      (allBoundIn_imp (plan_boundIn _ _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))
    hds hc ha hB1 hr1 e604
  have hS5 : ∀ d' c' a' b1' r1' x, (x < 900 ∨ 906 ≤ x) → x ≠ 915 → x ≠ 916 → ∀ s,
      (Form.imp (IsWord d') (.imp (Plan c' a' d' b1' r1') (.imp (Plan c' a' d' (.var 915) (.var 916))
        (.and (.eq b1' (.var 915)) (.eq r1' (.var 916)))))).subst x s =
      .imp (IsWord (d'.subst x s)) (.imp (Plan (c'.subst x s) (a'.subst x s) (d'.subst x s) (b1'.subst x s) (r1'.subst x s))
        (.imp (Plan (c'.subst x s) (a'.subst x s) (d'.subst x s) (.var 915) (.var 916))
          (.and (.eq (b1'.subst x s) (.var 915)) (.eq (r1'.subst x s) (.var 916))))) :=
    fun _ _ _ _ _ x hx h15 h16 _ => by
      simp only [Form.and, Form.subst, Term.subst, isWord_subst _ x hx, plan_subst _ _ _ _ _ x hx,
        Ne.symm h15, Ne.symm h16, ↓reduceIte]
  rw [hS5 _ _ _ _ _ 700 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 600 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 710 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 601 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 602 (Or.inl (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 910 (Or.inr (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 911 (Or.inr (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 912 (Or.inr (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 913 (Or.inr (by decide)) (by decide) (by decide),
      hS5 _ _ _ _ _ 914 (Or.inr (by decide)) (by decide) (by decide)] at h5
  simp only [Term.subst, ↓reduceIte,
    show (600 : Nat) ≠ 700 by decide, show (710 : Nat) ≠ 700 by decide, show (601 : Nat) ≠ 700 by decide, show (602 : Nat) ≠ 700 by decide,
    show (710 : Nat) ≠ 600 by decide, show (601 : Nat) ≠ 600 by decide, show (602 : Nat) ≠ 600 by decide,
    show (601 : Nat) ≠ 710 by decide, show (602 : Nat) ≠ 710 by decide, show (602 : Nat) ≠ 601 by decide,
    show (910 : Nat) ≠ 600 by decide, show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 601 by decide, show (910 : Nat) ≠ 602 by decide,
    show (911 : Nat) ≠ 710 by decide, show (911 : Nat) ≠ 601 by decide, show (911 : Nat) ≠ 602 by decide,
    show (912 : Nat) ≠ 601 by decide, show (912 : Nat) ≠ 602 by decide, show (913 : Nat) ≠ 602 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide,
    show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 913 by decide,
    term_subst_of_not_free ds 911 c (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free ds 912 accum (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free ds 913 B1 (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free ds 914 rem1 (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free c 912 accum (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free c 913 B1 (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free c 914 rem1 (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum 913 B1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free accum 914 rem1 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free B1 914 rem1 (termBelow_not_mem hB1 (by omega))] at h5
  have h5all : Prov Γ (.all 915 (.all 916
      (.imp (IsWord ds) (.imp (Plan c accum ds B1 rem1) (.imp (Plan c accum ds (.var 915) (.var 916))
        (.and (.eq B1 (.var 915)) (.eq rem1 (.var 916)))))))) :=
    ofDerives (allI 915 (freshInCtx_nil _) (allI 916 (freshInCtx_nil _) h5))
  have i15 := allE_below (lo := 800) (hi := 920) 915 B2 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega)
      (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (plan_boundIn _ _ _ _ _)
        (allBoundIn_imp (plan_boundIn _ _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))))
    hB2 h5all
  simp only [Form.and, Form.subst, Term.subst, show (916 : Nat) ≠ 915 by decide, ↓reduceIte,
    isWord_subst _ 915 (Or.inr (by decide)), plan_subst _ _ _ _ _ 915 (Or.inr (by decide)),
    term_subst_of_not_free ds 915 B2 (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free c 915 B2 (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum 915 B2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free B1 915 B2 (termBelow_not_mem hB1 (by omega)),
    term_subst_of_not_free rem1 915 B2 (termBelow_not_mem hr1 (by omega))] at i15
  have i16 := allE_below (lo := 800) (hi := 906) 916 rem2 _
    (allBoundIn_imp (isWord_boundIn _) (allBoundIn_imp (plan_boundIn _ _ _ _ _)
      (allBoundIn_imp (plan_boundIn _ _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_eq _ _ _ _)))))
    hr2 i15
  simp only [Form.and, Form.subst, Term.subst, ↓reduceIte,
    isWord_subst _ 916 (Or.inr (by decide)), plan_subst _ _ _ _ _ 916 (Or.inr (by decide)),
    term_subst_of_not_free ds 916 rem2 (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free c 916 rem2 (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free accum 916 rem2 (termBelow_not_mem ha (by omega)),
    term_subst_of_not_free B1 916 rem2 (termBelow_not_mem hB1 (by omega)),
    term_subst_of_not_free rem1 916 rem2 (termBelow_not_mem hr1 (by omega)),
    term_subst_of_not_free B2 916 rem2 (termBelow_not_mem hB2 (by omega))] at i16
  exact impE (impE (impE i16 hWds) h1) h2

/-- Reverse associativity for `App`: from `App xs ys xy`, `App ys zs yz`, `App xs yz xyz`,
    conclude `App xy zs xyz`. -/
theorem app_assoc_rev {Γ : List Form} {xs ys zs xy yz xyz : Term}
    (hxs : TermBelow 800 xs) (hys : TermBelow 800 ys) (hzs : TermBelow 800 zs)
    (hxy : TermBelow 800 xy) (hyz : TermBelow 800 yz) (hxyz : TermBelow 800 xyz)
    (h1 : Prov Γ (App xs ys xy)) (h2 : Prov Γ (App ys zs yz)) (h3 : Prov Γ (App xs yz xyz)) :
    Prov Γ (App xy zs xyz) := by
  let F (a b c ab bc abc : Term) : Form :=
    .imp (App a b ab) (.imp (App b c bc) (.imp (App a bc abc) (App ab c abc)))
  have hClosed : Prov [] (.all 700 (.all 710 (.all 711 (.all 712 (.all 713 (.all 714
      (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714)))))))) := by
    refine allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _)
      (allI 712 (freshInCtx_nil _) (allI 713 (freshInCtx_nil _) (allI 714 (freshInCtx_nil _) (impI (impI (impI ?_))))))))
    let Δ0 := [App (.var 700) (.var 713) (.var 714), App (.var 710) (.var 711) (.var 713), App (.var 700) (.var 710) (.var 712)]
    have hWa : Prov Δ0 (IsWord (.var 700)) := app_left_isWord (tbv 700) (tbv 710) (tbv 712) (weakHead (weakHead assumeHead))
    have hWb : Prov Δ0 (IsWord (.var 710)) := app_left_isWord (tbv 710) (tbv 711) (tbv 713) (weakHead assumeHead)
    have hWab : Prov Δ0 (IsWord (.var 712)) := app_isWord (tbv 700) (tbv 710) (tbv 712) hWa hWb (weakHead (weakHead assumeHead))
    have hEx : Prov Δ0 _ := app_total 720 (by decide) (tbv 712) (tbv 711) (by simp [Term.vars]) (by simp [Term.vars]) hWab
    have hFr720 : FreshInCtx 720 Δ0 :=
      freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
        (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]))
          (freshInCtx_cons (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) (freshInCtx_nil _)))
    refine exE 720 hFr720 (app_not_free (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])) hEx ?_
    let Δ1 := App (.var 712) (.var 711) (.var 720) :: Δ0
    have hA720 : Prov Δ1 (App (.var 700) (.var 713) (.var 720)) :=
      app_assoc_800 (tbv 700) (tbv 710) (tbv 711) (tbv 712) (tbv 713) (tbv 720)
        (weakHead (weakHead (weakHead assumeHead))) assumeHead (weakHead (weakHead assumeHead))
    have hEq : Prov Δ1 (.eq (.var 720) (.var 714)) :=
      app_unique' (tbv 700) (tbv 713) (tbv 720) (tbv 714) hA720 (weakHead assumeHead)
    exact app_congr (to900v 712) (to900v 711) (to900v 720) (to900v 712) (to900v 711) (to900v 714)
      (eqRefl _) (eqRefl _) hEq assumeHead
  have hInst := inst_closed6 (Γ := Γ) 700 710 711 712 713 714
    (F (.var 700) (.var 710) (.var 711) (.var 712) (.var 713) (.var 714))
    xs ys zs xy yz xyz
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (allBoundIn_imp (app_boundIn _ _ _) (app_boundIn _ _ _))))
    hxs hys hzs hxy hyz hxyz hClosed
  have hS : ∀ a b c ab bc abc x, (x < 900 ∨ 906 ≤ x) → ∀ s,
      (F a b c ab bc abc).subst x s =
      F (a.subst x s) (b.subst x s) (c.subst x s) (ab.subst x s) (bc.subst x s) (abc.subst x s) :=
    fun _ _ _ _ _ _ x hx _ => by simp only [F, Form.subst, app_subst _ _ _ x hx]
  rw [hS _ _ _ _ _ _ 700 (Or.inl (by decide)), hS _ _ _ _ _ _ 710 (Or.inl (by decide)),
      hS _ _ _ _ _ _ 711 (Or.inl (by decide)), hS _ _ _ _ _ _ 712 (Or.inl (by decide)),
      hS _ _ _ _ _ _ 713 (Or.inl (by decide)), hS _ _ _ _ _ _ 714 (Or.inl (by decide)),
      hS _ _ _ _ _ _ 910 (Or.inr (by decide)), hS _ _ _ _ _ _ 911 (Or.inr (by decide)),
      hS _ _ _ _ _ _ 912 (Or.inr (by decide)), hS _ _ _ _ _ _ 913 (Or.inr (by decide)),
      hS _ _ _ _ _ _ 914 (Or.inr (by decide)), hS _ _ _ _ _ _ 915 (Or.inr (by decide))] at hInst
  simp only [Term.subst, ↓reduceIte,
    show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide, show (712 : Nat) ≠ 700 by decide, show (713 : Nat) ≠ 700 by decide, show (714 : Nat) ≠ 700 by decide,
    show (711 : Nat) ≠ 710 by decide, show (712 : Nat) ≠ 710 by decide, show (713 : Nat) ≠ 710 by decide, show (714 : Nat) ≠ 710 by decide,
    show (712 : Nat) ≠ 711 by decide, show (713 : Nat) ≠ 711 by decide, show (714 : Nat) ≠ 711 by decide,
    show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 713 by decide,
    show (910 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 711 by decide, show (910 : Nat) ≠ 712 by decide, show (910 : Nat) ≠ 713 by decide, show (910 : Nat) ≠ 714 by decide,
    show (911 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 712 by decide, show (911 : Nat) ≠ 713 by decide, show (911 : Nat) ≠ 714 by decide,
    show (912 : Nat) ≠ 712 by decide, show (912 : Nat) ≠ 713 by decide, show (912 : Nat) ≠ 714 by decide,
    show (913 : Nat) ≠ 713 by decide, show (913 : Nat) ≠ 714 by decide, show (914 : Nat) ≠ 714 by decide,
    show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide, show (913 : Nat) ≠ 910 by decide, show (914 : Nat) ≠ 910 by decide, show (915 : Nat) ≠ 910 by decide,
    show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, show (914 : Nat) ≠ 911 by decide, show (915 : Nat) ≠ 911 by decide,
    show (913 : Nat) ≠ 912 by decide, show (914 : Nat) ≠ 912 by decide, show (915 : Nat) ≠ 912 by decide,
    show (914 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 913 by decide, show (915 : Nat) ≠ 914 by decide,
    term_subst_of_not_free xs 911 ys (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 912 zs (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 913 xy (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 914 yz (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free xs 915 xyz (termBelow_not_mem hxs (by omega)),
    term_subst_of_not_free ys 912 zs (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ys 913 xy (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ys 914 yz (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free ys 915 xyz (termBelow_not_mem hys (by omega)),
    term_subst_of_not_free zs 913 xy (termBelow_not_mem hzs (by omega)),
    term_subst_of_not_free zs 914 yz (termBelow_not_mem hzs (by omega)),
    term_subst_of_not_free zs 915 xyz (termBelow_not_mem hzs (by omega)),
    term_subst_of_not_free xy 914 yz (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free xy 915 xyz (termBelow_not_mem hxy (by omega)),
    term_subst_of_not_free yz 915 xyz (termBelow_not_mem hyz (by omega))] at hInst
  exact impE (impE (impE hInst h1) h2) h3

/-- Head-bound predicate: `older = 0 ∨ ∃ b bs, older = consT b bs ∧ b ≤ c`, encoded as a clean Horn predicate
    so `AllBoundIn 800 906` holds automatically! -/
def headLeBody : HornBody :=
  .or
    (.ex hv0 (.pure (.eq (.var hornV) (pairT (.var hv0) .zero))))
    (.ex hv0 (.ex hv1 (.ex hv2
      (.pure (.and (.eq (.var hornV) (pairT (.var hv0) (consT (.var hv1) (.var hv2))))
                   (.le (.var hv1) (.var hv0)))))))

theorem headLeBody_valid : headLeBody.Valid [] :=
  ⟨⟨by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩,
   by decide, by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, valid_pure_qf rfl (by decide)⟩

def HeadLe (c w : Term) : Form := hornDerivable headLeBody (pairT c w)

theorem headLe_boundIn (c w : Term) : AllBoundIn 800 906 (HeadLe c w) :=
  hornDerivable_boundIn headLeBody_valid (pairT c w)

theorem headLe_freeVars (c w : Term) : ∀ z ∈ (HeadLe c w).freeVars, z ∈ c.vars ∨ z ∈ w.vars := fun z hz =>
  (pairT_vars c w z).mp (hornDerivable_freeVars headLeBody_valid (pairT c w) z hz)

theorem headLe_not_free {c w : Term} {z : Nat} (h1 : z ∉ c.vars) (h2 : z ∉ w.vars) :
    z ∉ (HeadLe c w).freeVars := fun hm => (headLe_freeVars c w z hm).elim h1 h2

theorem headLe_subst (c w : Term) (x : Nat) (hx : x < 900 ∨ 906 ≤ x) (s : Term) :
    (HeadLe c w).subst x s = HeadLe (c.subst x s) (w.subst x s) := by
  simpa only [HeadLe, pairT_subst] using hornDerivable_subst headLeBody_valid (pairT c w) hx s

theorem headLe_eval_subst (t : Term) :
    (headLeBody.eval (hornDerivable headLeBody)).subst hornV t =
    .or (.ex hv0 (.eq t (pairT (.var hv0) .zero)))
        (.ex hv0 (.ex hv1 (.ex hv2
          (.and (.eq t (pairT (.var hv0) (consT (.var hv1) (.var hv2)))) (.le (.var hv1) (.var hv0)))))) := by
  change (Form.or (.ex hv0 (.eq (.var hornV) (pairT (.var hv0) .zero)))
    (.ex hv0 (.ex hv1 (.ex hv2
      (.and (.eq (.var hornV) (pairT (.var hv0) (consT (.var hv1) (.var hv2)))) (.le (.var hv1) (.var hv0))))))).subst hornV t = _
  simp only [Form.or, Form.ex, Form.and, Form.le, Form.subst,
    show hv0 ≠ hornV by decide, show hv1 ≠ hornV by decide, show hv2 ≠ hornV by decide, ↓reduceIte,
    pairT_subst, consT_subst, Term.subst]

theorem headLe_congr {Γ : List Form} {c1 w1 c2 w2 : Term}
    (hc1 : TermOutside 900 906 c1) (hw1 : TermOutside 900 906 w1)
    (hc2 : TermOutside 900 906 c2) (hw2 : TermOutside 900 906 w2)
    (ec : Prov Γ (.eq c1 c2)) (ew : Prov Γ (.eq w1 w2))
    (h : Prov Γ (HeadLe c1 w1)) : Prov Γ (HeadLe c2 w2) :=
  hornDerivable_congr_any headLeBody_valid (termOutside_pairT hc1 hw1) (termOutside_pairT hc2 hw2)
    (pair_congr ec ew) h

theorem headLe_nil {Γ : List Form} {c : Term} (hc : TermBelow 800 c) : Prov Γ (HeadLe c .zero) := by
  refine horn_intro headLeBody_valid (termBelow_pairT hc tb0) ?_
  rw [headLe_eval_subst]
  refine orIL (exI_below hv0 c _ (allBoundIn_eq _ _ _ _) hc ?_)
  simp only [Form.subst, pairT_subst, Term.subst, ↓reduceIte,
    term_subst_of_not_free c hv0 c (termBelow_not_mem hc (by omega))]
  exact eqRefl _

theorem headLe_cons {Γ : List Form} {c b bs : Term}
    (hc : TermBelow 800 c) (hb : TermBelow 800 b) (hbs : TermBelow 800 bs)
    (hle : Prov Γ (.le b c)) : Prov Γ (HeadLe c (consT b bs)) := by
  refine horn_intro headLeBody_valid (termBelow_pairT hc (termBelow_consT hb hbs)) ?_
  rw [headLe_eval_subst]
  refine orIR ?_
  refine exI_below hv0 c _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _)))) hc ?_
  simp only [Form.ex, Form.and, Form.le, Form.subst, show hv1 ≠ hv0 by decide, show hv2 ≠ hv0 by decide, ↓reduceIte,
    pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free c hv0 c (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free b hv0 c (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free bs hv0 c (termBelow_not_mem hbs (by omega))]
  refine exI_below hv1 b _ (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _))) hb ?_
  simp only [Form.subst, show hv2 ≠ hv1 by decide, ↓reduceIte, pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free c hv1 b (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free b hv1 b (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free bs hv1 b (termBelow_not_mem hbs (by omega))]
  refine exI_below hv2 bs _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_le _ _ _ _)) hbs ?_
  simp only [Form.subst, ↓reduceIte, pairT_subst, consT_subst, Term.subst,
    term_subst_of_not_free c hv2 bs (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free b hv2 bs (termBelow_not_mem hb (by omega)),
    term_subst_of_not_free bs hv2 bs (termBelow_not_mem hbs (by omega))]
  exact andI (eqRefl _) hle

theorem headLe_elim_cons {Γ : List Form} {c b bs : Term}
    (hc : TermBelow 800 c) (hb : TermBelow 800 b) (hbs : TermBelow 800 bs)
    (h : Prov Γ (HeadLe c (consT b bs))) : Prov Γ (.le b c) := by
  have hClosed : Prov [] (.imp (HeadLe c (consT b bs)) (.le b c)) := by
    refine impI ?_
    have he := horn_elim headLeBody_valid (termBelow_pairT hc (termBelow_consT hb hbs))
      (assumeHead (Γ := []) (p := HeadLe c (consT b bs)))
    rw [headLe_eval_subst] at he
    have hNF : ∀ z, 800 ≤ z → z ∉ (HeadLe c (consT b bs)).freeVars ∧ z ∉ (Form.le b c).freeVars := fun z hz =>
      ⟨headLe_not_free (termBelow_not_mem hc hz) (not_mem_consT (termBelow_not_mem hb hz) (termBelow_not_mem hbs hz)),
       by intro hm; rcases List.mem_append.mp hm with hm | hm; exact termBelow_not_mem hb hz hm; exact termBelow_not_mem hc hz (by simpa [Term.vars] using hm)⟩
    refine orE he ?_ ?_
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      exact negE (cons_ne_zero b bs) (andER (pair_inj (assumeHead : Prov [_, _, _] _)))
    · refine exE hv0 (freshInCtx_cons (not_mem_freeVars_ex_self hv0 _) (freshInCtx_cons (hNF hv0 (by omega)).1 (freshInCtx_nil _)))
        (hNF hv0 (by omega)).2 assumeHead ?_
      refine exE hv1 (freshInCtx_cons (not_mem_freeVars_ex_self hv1 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv1 _))) (freshInCtx_cons (hNF hv1 (by omega)).1 (freshInCtx_nil _))))
        (hNF hv1 (by omega)).2 assumeHead ?_
      refine exE hv2 (freshInCtx_cons (not_mem_freeVars_ex_self hv2 _)
          (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))
            (freshInCtx_cons (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex (Or.inr (not_mem_freeVars_ex_self hv2 _)))))
              (freshInCtx_cons (hNF hv2 (by omega)).1 (freshInCtx_nil _)))))
        (hNF hv2 (by omega)).2 assumeHead ?_
      let bH := Form.and (.eq (pairT c (consT b bs)) (pairT (.var hv0) (consT (.var hv1) (.var hv2)))) (.le (.var hv1) (.var hv0))
      let Δ := [bH, .ex hv2 bH, .ex hv1 (.ex hv2 bH), .ex hv0 (.ex hv1 (.ex hv2 bH)), HeadLe c (consT b bs)]
      have hB : Prov Δ bH := assumeHead
      have hp : Prov Δ _ := pair_inj (andEL hB)
      exact leRwR b (eqSymm (andEL hp)) (leRwL (.var hv0) (eqSymm (andEL (cons_inj (andER hp)))) (andER hB))
  exact impE (ofDerives hClosed) h

/-- Unified guarded-plan structure theorem: simultaneously proves totality, guard preservation,
    and full `plan_core` decomposition (`ds = highs ++ older`, `B = highs.reverse ++ accum`,
    `AllGt c highs`, `HeadLe c older`) in ONE induction on `ds`! -/
theorem plan_guarded_all {Γ : List Form} (bV remV oldV hiV rhiV : Nat) {c accum ds ds0 : Term}
    (hbV : bV < 800) (hrV : remV < 800) (hoV : oldV < 800) (hhV : hiV < 800) (hrhV : rhiV < 800)
    (h12 : bV ≠ remV) (h13 : bV ≠ oldV) (h14 : bV ≠ hiV) (h15 : bV ≠ rhiV)
    (h23 : remV ≠ oldV) (h24 : remV ≠ hiV) (h25 : remV ≠ rhiV)
    (h34 : oldV ≠ hiV) (h35 : oldV ≠ rhiV) (h45 : hiV ≠ rhiV)
    (hc : TermBelow 800 c) (ha : TermBelow 800 accum) (hds : TermBelow 800 ds) (hds0 : TermBelow 800 ds0)
    (hb_nf : bV ∉ c.vars ∧ bV ∉ accum.vars ∧ bV ∉ ds.vars ∧ bV ∉ ds0.vars)
    (hr_nf : remV ∉ c.vars ∧ remV ∉ accum.vars ∧ remV ∉ ds.vars ∧ remV ∉ ds0.vars)
    (ho_nf : oldV ∉ c.vars ∧ oldV ∉ accum.vars ∧ oldV ∉ ds.vars ∧ oldV ∉ ds0.vars)
    (hh_nf : hiV ∉ c.vars ∧ hiV ∉ accum.vars ∧ hiV ∉ ds.vars ∧ hiV ∉ ds0.vars)
    (hrh_nf : rhiV ∉ c.vars ∧ rhiV ∉ accum.vars ∧ rhiV ∉ ds.vars ∧ rhiV ∉ ds0.vars)
    (hWds : Prov Γ (IsWord ds)) (hWa : Prov Γ (IsWord accum))
    (hApp0 : Prov Γ (App ds (consT .zero .zero) ds0)) :
    Prov Γ (.ex bV (.ex remV (.ex oldV (.ex hiV (.ex rhiV
      (.and (IsWord (.var oldV))
        (.and (IsWord (.var hiV))
          (.and (App (.var oldV) (consT .zero .zero) (.var remV))
            (.and (Plan c accum ds0 (.var bV) (.var remV))
              (.and (App (.var hiV) (.var oldV) ds)
                (.and (Rev (.var hiV) (.var rhiV))
                  (.and (App (.var rhiV) accum (.var bV))
                    (.and (AllGt c (.var hiV))
                          (HeadLe c (.var oldV))))))))))))))) := by
  let body (c' a' d' d0' b r o h rh : Term) : Form :=
    .and (IsWord o) (.and (IsWord h) (.and (App o (consT .zero .zero) r)
      (.and (Plan c' a' d0' b r) (.and (App h o d') (.and (Rev h rh)
        (.and (App rh a' b) (.and (AllGt c' h) (HeadLe c' o))))))))
  let exB (v1 v2 v3 v4 v5 : Nat) (c' a' d' d0' : Term) : Form :=
    .ex v1 (.ex v2 (.ex v3 (.ex v4 (.ex v5 (body c' a' d' d0' (.var v1) (.var v2) (.var v3) (.var v4) (.var v5))))))
  have hBodyB : ∀ c' a' d' d0' b r o h rh, AllBoundIn 800 906 (body c' a' d' d0' b r o h rh) := fun _ _ _ _ _ _ _ _ _ =>
    allBoundIn_and (isWord_boundIn _) (allBoundIn_and (isWord_boundIn _) (allBoundIn_and (app_boundIn _ _ _)
      (allBoundIn_and (plan_boundIn _ _ _ _ _) (allBoundIn_and (app_boundIn _ _ _) (allBoundIn_and (rev_boundIn _ _)
        (allBoundIn_and (app_boundIn _ _ _) (allBoundIn_and (allGt_boundIn _ _) (headLe_boundIn _ _))))))))
  have hBodySub : ∀ c' a' d' d0' b r o h rh x, (x < 900 ∨ 906 ≤ x) → ∀ s,
      (body c' a' d' d0' b r o h rh).subst x s =
      body (c'.subst x s) (a'.subst x s) (d'.subst x s) (d0'.subst x s)
           (b.subst x s) (r.subst x s) (o.subst x s) (h.subst x s) (rh.subst x s) :=
    fun _ _ _ _ _ _ _ _ _ x hx _ => by
      simp only [body, Form.and, Form.subst, consT_subst, Term.subst,
        isWord_subst _ x hx, app_subst _ _ _ x hx, plan_subst _ _ _ _ _ x hx,
        rev_subst _ _ x hx, allGt_subst _ _ x hx, headLe_subst _ _ x hx]
  have hBodyFV : ∀ c' a' d' d0' b r o h rh z, z ∈ (body c' a' d' d0' b r o h rh).freeVars →
      z ∈ c'.vars ∨ z ∈ a'.vars ∨ z ∈ d'.vars ∨ z ∈ d0'.vars ∨
      z ∈ b.vars ∨ z ∈ r.vars ∨ z ∈ o.vars ∨ z ∈ h.vars ∨ z ∈ rh.vars := fun _ _ _ _ _ _ _ _ _ z hz => by
    simp only [body, Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h1)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (isWord_freeVars _ z h2))))))))
    · rcases app_freeVars _ _ _ z h3 with h' | h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
      · exact absurd h' (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
    · rcases plan_freeVars _ _ _ _ _ z h4 with h' | h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))
    · rcases app_freeVars _ _ _ z h5 with h' | h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases rev_freeVars _ _ z h6 with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))
    · rcases app_freeVars _ _ _ z h7 with h' | h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h')))))))
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))
    · rcases allGt_freeVars _ _ z h8 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h')))))))
    · rcases headLe_freeVars _ _ z h9 with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h'))))))
  -- Fix `c = .var 600`. Induct on `ds = 700` with `accum = 710, ds0 = 711`, existentials `712..716`!
  let G (d' a' d0' : Term) : Form :=
    .imp (IsWord a') (.imp (App d' (consT .zero .zero) d0') (exB 712 713 714 715 716 (.var 600) a' d' d0'))
  let P : Form := .all 710 (.all 711 (G (.var 700) (.var 710) (.var 711)))
  have hExB_bound : ∀ v1 v2 v3 v4 v5 lo c' a' d' d0',
      lo ≤ v1 → v1 < 906 → lo ≤ v2 → v2 < 906 → lo ≤ v3 → v3 < 906 → lo ≤ v4 → v4 < 906 → lo ≤ v5 → v5 < 906 → lo ≤ 800 →
      AllBoundIn lo 906 (exB v1 v2 v3 v4 v5 c' a' d' d0') := fun _ _ _ _ _ _ _ _ _ _ h1l h1u h2l h2u h3l h3u h4l h4u h5l h5u hlo =>
    allBoundIn_ex h1l h1u (allBoundIn_ex h2l h2u (allBoundIn_ex h3l h3u (allBoundIn_ex h4l h4u (allBoundIn_ex h5l h5u
      (allBoundIn_mono hlo (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))))
  have hPbound : AllBoundIn 710 906 P :=
    allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (hExB_bound 712 713 714 715 716 710 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))
  have hPfree : FormBelow 701 P := fun z hz => by
    simp only [P, G, exB, Form.ex, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨h1 | h2 | ⟨⟨⟨⟨⟨h3, h16⟩, h15⟩, h14⟩, h13⟩, h12⟩, h11⟩, h10⟩
    · have := isWord_freeVars _ z h1; simp [Term.vars] at this; omega
    · rcases app_freeVars _ _ _ z h2 with h | h | h
      · simp [Term.vars] at h; omega
      · exact absurd h (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]))
      · simp [Term.vars] at h; omega
    · rcases hBodyFV _ _ _ _ _ _ _ _ _ z h3 with h | h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
  have hExB_sub : ∀ c' a' d' d0' x, x < 712 ∨ 906 ≤ x → ∀ s,
      (exB 712 713 714 715 716 c' a' d' d0').subst x s =
      exB 712 713 714 715 716 (c'.subst x s) (a'.subst x s) (d'.subst x s) (d0'.subst x s) := fun _ _ _ _ x hx _ => by
    have h12' : (712 : Nat) ≠ x := by omega
    have h13' : (713 : Nat) ≠ x := by omega
    have h14' : (714 : Nat) ≠ x := by omega
    have h15' : (715 : Nat) ≠ x := by omega
    have h16' : (716 : Nat) ≠ x := by omega
    simp only [exB, Form.ex, Form.subst, h12', h13', h14', h15', h16', ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ x (hx.imp (by omega) id), Term.subst]
  have hPsub : ∀ s, P.subst 700 s = .all 710 (.all 711 (G s (.var 710) (.var 711))) := fun s => by
    simp only [P, G, Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
      show (600 : Nat) ≠ 700 by decide, ↓reduceIte, isWord_subst _ 700 (Or.inl (by decide)),
      app_subst _ _ _ 700 (Or.inl (by decide)), consT_subst, hExB_sub _ _ _ _ 700 (Or.inl (by decide)), Term.subst]
  -- Helper to introduce `exB 712 713 714 715 716` at any 5 terms `t1..t5` with vars `< 712`!
  have mkEx : ∀ {Δ : List Form} {c' a' d' d0' t1 t2 t3 t4 t5 : Term},
      TermBelow 712 c' → TermBelow 712 a' → TermBelow 712 d' → TermBelow 712 d0' →
      TermBelow 712 t1 → TermBelow 712 t2 → TermBelow 712 t3 → TermBelow 712 t4 → TermBelow 712 t5 →
      Prov Δ (body c' a' d' d0' t1 t2 t3 t4 t5) →
      Prov Δ (exB 712 713 714 715 716 c' a' d' d0') := by
    intro Δ c' a' d' d0' t1 t2 t3 t4 t5 hc' ha' hd' hd0' ht1 ht2 ht3 ht4 ht5 hB
    refine exI 712 t1 _ (safe_of_boundIn_below (lo := 713) (hi := 906)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
          (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))))) (termBelow_mono (by omega) ht1)) ?_
    simp only [Form.ex, Form.subst, show (713 : Nat) ≠ 712 by decide, show (714 : Nat) ≠ 712 by decide,
      show (715 : Nat) ≠ 712 by decide, show (716 : Nat) ≠ 712 by decide, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ 712 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free c' 712 t1 (termBelow_not_mem hc' (by omega)),
      term_subst_of_not_free a' 712 t1 (termBelow_not_mem ha' (by omega)),
      term_subst_of_not_free d' 712 t1 (termBelow_not_mem hd' (by omega)),
      term_subst_of_not_free d0' 712 t1 (termBelow_not_mem hd0' (by omega))]
    refine exI 713 t2 _ (safe_of_boundIn_below (lo := 714) (hi := 906)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))))
      (termBelow_mono (by omega) ht2)) ?_
    simp only [Form.subst, show (714 : Nat) ≠ 713 by decide, show (715 : Nat) ≠ 713 by decide,
      show (716 : Nat) ≠ 713 by decide, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ 713 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free c' 713 t2 (termBelow_not_mem hc' (by omega)),
      term_subst_of_not_free a' 713 t2 (termBelow_not_mem ha' (by omega)),
      term_subst_of_not_free d' 713 t2 (termBelow_not_mem hd' (by omega)),
      term_subst_of_not_free d0' 713 t2 (termBelow_not_mem hd0' (by omega)),
      term_subst_of_not_free t1 713 t2 (termBelow_not_mem ht1 (by omega))]
    refine exI 714 t3 _ (safe_of_boundIn_below (lo := 715) (hi := 906)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))
      (termBelow_mono (by omega) ht3)) ?_
    simp only [Form.subst, show (715 : Nat) ≠ 714 by decide, show (716 : Nat) ≠ 714 by decide, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ 714 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free c' 714 t3 (termBelow_not_mem hc' (by omega)),
      term_subst_of_not_free a' 714 t3 (termBelow_not_mem ha' (by omega)),
      term_subst_of_not_free d' 714 t3 (termBelow_not_mem hd' (by omega)),
      term_subst_of_not_free d0' 714 t3 (termBelow_not_mem hd0' (by omega)),
      term_subst_of_not_free t1 714 t3 (termBelow_not_mem ht1 (by omega)),
      term_subst_of_not_free t2 714 t3 (termBelow_not_mem ht2 (by omega))]
    refine exI 715 t4 _ (safe_of_boundIn_below (lo := 716) (hi := 906)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))
      (termBelow_mono (by omega) ht4)) ?_
    simp only [Form.subst, show (716 : Nat) ≠ 715 by decide, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ 715 (Or.inl (by decide)), Term.subst,
      term_subst_of_not_free c' 715 t4 (termBelow_not_mem hc' (by omega)),
      term_subst_of_not_free a' 715 t4 (termBelow_not_mem ha' (by omega)),
      term_subst_of_not_free d' 715 t4 (termBelow_not_mem hd' (by omega)),
      term_subst_of_not_free d0' 715 t4 (termBelow_not_mem hd0' (by omega)),
      term_subst_of_not_free t1 715 t4 (termBelow_not_mem ht1 (by omega)),
      term_subst_of_not_free t2 715 t4 (termBelow_not_mem ht2 (by omega)),
      term_subst_of_not_free t3 715 t4 (termBelow_not_mem ht3 (by omega))]
    refine exI_below 716 t5 _ (hBodyB _ _ _ _ _ _ _ _ _) (termBelow_mono (by omega) ht5) ?_
    simp only [hBodySub _ _ _ _ _ _ _ _ _ 716 (Or.inl (by decide)), Term.subst, ↓reduceIte,
      term_subst_of_not_free c' 716 t5 (termBelow_not_mem hc' (by omega)),
      term_subst_of_not_free a' 716 t5 (termBelow_not_mem ha' (by omega)),
      term_subst_of_not_free d' 716 t5 (termBelow_not_mem hd' (by omega)),
      term_subst_of_not_free d0' 716 t5 (termBelow_not_mem hd0' (by omega)),
      term_subst_of_not_free t1 716 t5 (termBelow_not_mem ht1 (by omega)),
      term_subst_of_not_free t2 716 t5 (termBelow_not_mem ht2 (by omega)),
      term_subst_of_not_free t3 716 t5 (termBelow_not_mem ht3 (by omega)),
      term_subst_of_not_free t4 716 t5 (termBelow_not_mem ht4 (by omega))]
    exact hB
  -- Note: for step subcase `c < d`, we use witness vars `610..616` (< 700, < 712!) so `mkEx` works DIRECTLY!
  have hW' : Prov [] (.all 700 (.imp (IsWord (.var 700)) P)) := by
    refine word_ind P (ctxBelow_nil 700) hPbound hPfree ?_ ?_
    · rw [hPsub]
      refine allI 710 (freshInCtx_nil _) (allI 711 (freshInCtx_nil _) (impI (impI ?_)))
      let Δb := [App .zero (consT .zero .zero) (.var 711), IsWord (.var 710)]
      have hEq0 : Prov Δb (.eq (.var 711) (consT .zero .zero)) :=
        app_elim_nil (termBelow_consT tb0 tb0) (tbv 711) assumeHead
      have hPl0 : Prov Δb (Plan (.var 600) (.var 710) (consT .zero .zero) (.var 710) (consT .zero .zero)) :=
        plan_le (tbv 600) (tbv 710) tb0 tb0 (zeroLe (.var 600))
      have hPl : Prov Δb (Plan (.var 600) (.var 710) (.var 711) (.var 710) (consT .zero .zero)) :=
        plan_congr (to900v 600) (to900v 710) (to900 (termBelow_consT tb0 tb0)) (to900v 710) (to900 (termBelow_consT tb0 tb0))
          (to900v 600) (to900v 710) (to900v 711) (to900v 710) (to900 (termBelow_consT tb0 tb0))
          (eqRefl _) (eqRefl _) (eqSymm hEq0) (eqRefl _) (eqRefl _) hPl0
      exact mkEx (termBelow_var (by decide)) (termBelow_var (by decide)) (termBelow_zero 712) (termBelow_var (by decide))
        (termBelow_var (by decide)) (termBelow_consT (termBelow_zero 712) (termBelow_zero 712))
        (termBelow_zero 712) (termBelow_zero 712) (termBelow_zero 712)
        (andI isWord_nil (andI isWord_nil (andI (app_nil (termBelow_consT tb0 tb0))
          (andI hPl (andI (app_nil tb0) (andI rev_nil (andI (app_nil (tbv 710))
            (andI (allGt_nil (tbv 600)) (headLe_nil (tbv 600))))))))))
    · rw [hPsub (consT (.var 702) (.var 703)), hPsub (.var 703)]
      have hFr : ∀ u, 710 ≤ u → FreshInCtx u [.all 710 (.all 711 (G (.var 703) (.var 710) (.var 711))), IsWord (.var 703)] := fun u hu =>
        freshInCtx_cons (by
          intro hm; simp only [G, exB, Form.ex, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
          rcases hm with ⟨⟨h1 | h2 | ⟨⟨⟨⟨⟨h3, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
          · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
          · rcases app_freeVars _ _ _ u h2 with h | h | h
            · simp [Term.vars] at h; omega
            · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
            · simp [Term.vars] at h; omega
          · rcases hBodyFV _ _ _ _ _ _ _ _ _ u h3 with h | h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))
      refine allI 710 (hFr 710 (by omega)) (allI 711 (hFr 711 (by omega)) (impI (impI ?_)))
      let Δ0 := [App (consT (.var 702) (.var 703)) (consT .zero .zero) (.var 711),
                 IsWord (.var 710),
                 .all 710 (.all 711 (G (.var 703) (.var 710) (.var 711))),
                 IsWord (.var 703)]
      have hEx610 : Prov Δ0 _ := app_elim_cons 610 (by decide) (tbv 702) (tbv 703) (termBelow_consT tb0 tb0) (tbv 711)
        (by simp [Term.vars]) (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])
        assumeHead
      have hFr6 : ∀ u, 610 ≤ u → u ≤ 616 → FreshInCtx u Δ0 := fun u hlo hhi =>
        freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
            (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
            (freshInCtx_cons (by
              intro hm; simp only [G, exB, Form.ex, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
              rcases hm with ⟨⟨h1 | h2 | ⟨⟨⟨⟨⟨h3, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩
              · have := isWord_freeVars _ u h1; simp [Term.vars] at this; omega
              · rcases app_freeVars _ _ _ u h2 with h | h | h
                · simp [Term.vars] at h; omega
                · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
                · simp [Term.vars] at h; omega
              · rcases hBodyFV _ _ _ _ _ _ _ _ _ u h3 with h | h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega)
              (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _))))
      have hGNF6 : ∀ u, 610 ≤ u → u ≤ 616 → u ∉ (exB 712 713 714 715 716 (.var 600) (.var 710) (consT (.var 702) (.var 703)) (.var 711)).freeVars := fun u hlo hhi hm => by
        simp only [exB, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
        rcases hBodyFV _ _ _ _ _ _ _ _ _ u hm.1.1.1.1.1 with h | h | h | h | h | h | h | h | h
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
      refine exE 610 (hFr6 610 (by omega) (by omega)) (hGNF6 610 (by omega) (by omega)) hEx610 ?_
      let b610 := Form.and (.eq (.var 711) (consT (.var 702) (.var 610))) (App (.var 703) (consT .zero .zero) (.var 610))
      let Δ1 := b610 :: Δ0
      refine leOrGt (.var 702) (.var 600) ?_ ?_
      · -- Subcase `702 ≤ 600`: witness `(B=710, rem=711, older=consT 702 703, highs=0, rhighs=0)`
        let Δle := Form.le (.var 702) (.var 600) :: Δ1
        have hPl0 : Prov Δle (Plan (.var 600) (.var 710) (consT (.var 702) (.var 610)) (.var 710) (consT (.var 702) (.var 610))) :=
          plan_le (tbv 600) (tbv 710) (tbv 702) (tbv 610) assumeHead
        have hEq11 : Prov Δle (.eq (consT (.var 702) (.var 610)) (.var 711)) := eqSymm (andEL (weakHead assumeHead))
        have hPl : Prov Δle (Plan (.var 600) (.var 710) (.var 711) (.var 710) (.var 711)) :=
          plan_congr (to900v 600) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 610))) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 610)))
            (to900v 600) (to900v 710) (to900v 711) (to900v 710) (to900v 711)
            (eqRefl _) (eqRefl _) hEq11 (eqRefl _) hEq11 hPl0
        exact mkEx (termBelow_var (by decide)) (termBelow_var (by decide))
          (termBelow_consT (termBelow_var (by decide)) (termBelow_var (by decide))) (termBelow_var (by decide))
          (termBelow_var (by decide)) (termBelow_var (by decide))
          (termBelow_consT (termBelow_var (by decide)) (termBelow_var (by decide)))
          (termBelow_zero 712) (termBelow_zero 712)
          (andI (isWord_cons (tbv 702) (tbv 703) (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))
            (andI isWord_nil
              (andI (weakHead (weakHead assumeHead))
                (andI hPl
                  (andI (app_nil (termBelow_consT (tbv 702) (tbv 703)))
                    (andI rev_nil (andI (app_nil (tbv 710))
                      (andI (allGt_nil (tbv 600)) (headLe_cons (tbv 600) (tbv 702) (tbv 703) assumeHead)))))))))
      · -- Subcase `600 < 702`: apply IH at `(consT 702 710, 610)` directly via `allE`!
        let Δgt := Form.lt (.var 600) (.var 702) :: Δ1
        have hIH0 : Prov Δgt (.all 710 (.all 711 (G (.var 703) (.var 710) (.var 711)))) :=
          weakHead (weakHead (weakHead (weakHead assumeHead)))
        have hIH1 := allE 710 (consT (.var 702) (.var 710)) (.all 711 (G (.var 703) (.var 710) (.var 711)))
          (safe_of_boundIn_below (lo := 711) (hi := 906)
            (allBoundIn_all (by omega) (by omega)
              (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
                (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                  (hExB_bound 712 713 714 715 716 711 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
                    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))
            (termBelow_consT (termBelow_var (by decide)) (termBelow_var (by decide)))) hIH0
        simp only [G, Form.subst, show (711 : Nat) ≠ 710 by decide, show (600 : Nat) ≠ 710 by decide,
          show (703 : Nat) ≠ 710 by decide, ↓reduceIte, isWord_subst _ 710 (Or.inl (by decide)),
          app_subst _ _ _ 710 (Or.inl (by decide)), consT_subst, hExB_sub _ _ _ _ 710 (Or.inl (by decide)), Term.subst] at hIH1
        have hIH2 := allE 711 (.var 610) _
          (safe_of_boundIn_below (lo := 712) (hi := 906)
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
              (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
                (hExB_bound 712 713 714 715 716 712 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))))
            (termBelow_var (by decide))) hIH1
        simp only [Form.subst, show (600 : Nat) ≠ 711 by decide, show (702 : Nat) ≠ 711 by decide,
          show (703 : Nat) ≠ 711 by decide, show (710 : Nat) ≠ 711 by decide, ↓reduceIte,
          isWord_subst _ 711 (Or.inl (by decide)), app_subst _ _ _ 711 (Or.inl (by decide)),
          consT_subst, hExB_sub _ _ _ _ 711 (Or.inl (by decide)), Term.subst] at hIH2
        have hExIH : Prov Δgt (exB 712 713 714 715 716 (.var 600) (consT (.var 702) (.var 710)) (.var 703) (.var 610)) :=
          impE (impE hIH2 (isWord_cons (tbv 702) (tbv 710) (weakHead (weakHead (weakHead assumeHead)))))
            (andER (weakHead assumeHead))
        have hFr7 : ∀ u, 712 ≤ u → u ≤ 716 → FreshInCtx u Δgt := fun u hlo hhi =>
          freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm; omega)
            (freshInCtx_cons (not_mem_freeVars_and
                (not_mem_freeVars_eq_pair (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega)))
                (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega)))
              (freshInCtx_cons (app_not_free (not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega))
                  (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
                (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (hFr u (by omega)))))
        have hGNF7 : ∀ u, 712 ≤ u → u ≤ 716 → u ∉ (exB 712 713 714 715 716 (.var 600) (.var 710) (consT (.var 702) (.var 703)) (.var 711)).freeVars := fun u hlo hhi hm => by
          simp only [exB, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
          rcases hBodyFV _ _ _ _ _ _ _ _ _ u hm.1.1.1.1.1 with h | h | h | h | h | h | h | h | h
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
          · exact not_mem_consT (by simp [Term.vars]; omega) (by simp [Term.vars]; omega) h
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
          · simp [Term.vars] at h; omega
        refine exE5 712 713 714 715 716
          (hFr7 712 (by omega) (by omega)) (hFr7 713 (by omega) (by omega))
          (hFr7 714 (by omega) (by omega)) (hFr7 715 (by omega) (by omega))
          (hFr7 716 (by omega) (by omega))
          (hGNF7 712 (by omega) (by omega)) (hGNF7 713 (by omega) (by omega))
          (hGNF7 714 (by omega) (by omega)) (hGNF7 715 (by omega) (by omega))
          (hGNF7 716 (by omega) (by omega)) hExIH ?_
        let Δ2 := body (.var 600) (consT (.var 702) (.var 710)) (.var 703) (.var 610)
          (.var 712) (.var 713) (.var 714) (.var 715) (.var 716) :: Δgt
        have hWold : Prov Δ2 (IsWord (.var 714)) := andEL assumeHead
        have hWhi : Prov Δ2 (IsWord (.var 715)) := andEL (andER assumeHead)
        have hApRem : Prov Δ2 (App (.var 714) (consT .zero .zero) (.var 713)) := andEL (andER (andER assumeHead))
        have hPlIH : Prov Δ2 (Plan (.var 600) (consT (.var 702) (.var 710)) (.var 610) (.var 712) (.var 713)) :=
          andEL (andER (andER (andER assumeHead)))
        have hApDs : Prov Δ2 (App (.var 715) (.var 714) (.var 703)) := andEL (andER (andER (andER (andER assumeHead))))
        have hRevHi : Prov Δ2 (Rev (.var 715) (.var 716)) := andEL (andER (andER (andER (andER (andER assumeHead)))))
        have hApB : Prov Δ2 (App (.var 716) (consT (.var 702) (.var 710)) (.var 712)) :=
          andEL (andER (andER (andER (andER (andER (andER assumeHead))))))
        have hGtHi : Prov Δ2 (AllGt (.var 600) (.var 715)) :=
          andEL (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))
        have hHLe : Prov Δ2 (HeadLe (.var 600) (.var 714)) :=
          andER (andER (andER (andER (andER (andER (andER (andER assumeHead)))))))
        have hWrhi : Prov Δ2 (IsWord (.var 716)) := rev_isWord (tbv 715) (tbv 716) hWhi hRevHi
        have hEx611 : Prov Δ2 _ := app_total 611 (by decide) (tbv 716) (termBelow_consT (tbv 702) tb0)
          (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) hWrhi
        have hFr611 : FreshInCtx 611 Δ2 :=
          freshInCtx_cons (by
            intro hm; rcases hBodyFV _ _ _ _ _ _ _ _ _ 611 hm with h | h | h | h | h | h | h | h | h
            · simp [Term.vars] at h
            · exact not_mem_consT (by simp [Term.vars]) (by simp [Term.vars]) h
            · simp [Term.vars] at h
            · simp [Term.vars] at h
            · simp [Term.vars] at h
            · simp [Term.vars] at h
            · simp [Term.vars] at h
            · simp [Term.vars] at h
            · simp [Term.vars] at h)
            (freshInCtx_cons (by intro hm; simp [Form.freeVars, Term.vars] at hm)
              (freshInCtx_cons (not_mem_freeVars_and
                  (not_mem_freeVars_eq_pair (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])))
                  (app_not_free (by simp [Term.vars]) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars])))
                (hFr6 611 (by omega) (by omega))))
        refine exE 611 hFr611 (hGNF6 611 (by omega) (by omega)) hEx611 ?_
        let Δ3 := App (.var 716) (consT (.var 702) .zero) (.var 611) :: Δ2
        have hPlGt : Prov Δ3 (Plan (.var 600) (.var 710) (consT (.var 702) (.var 610)) (.var 712) (.var 713)) :=
          plan_gt (tbv 600) (tbv 710) (tbv 702) (tbv 610) (tbv 712) (tbv 713)
            (weakHead (weakHead assumeHead)) (weakHead hPlIH)
        have hPlFin : Prov Δ3 (Plan (.var 600) (.var 710) (.var 711) (.var 712) (.var 713)) :=
          plan_congr (to900v 600) (to900v 710) (to900 (termBelow_consT (tbv 702) (tbv 610))) (to900v 712) (to900v 713)
            (to900v 600) (to900v 710) (to900v 711) (to900v 712) (to900v 713)
            (eqRefl _) (eqRefl _) (eqSymm (andEL (weakHead (weakHead (weakHead assumeHead))))) (eqRefl _) (eqRefl _) hPlGt
        have hRevFin : Prov Δ3 (Rev (consT (.var 702) (.var 715)) (.var 611)) :=
          rev_cons (tbv 702) (tbv 715) (tbv 716) (tbv 611) (weakHead hWhi) (weakHead hRevHi) assumeHead
        have hApBFin : Prov Δ3 (App (.var 611) (.var 710) (.var 712)) :=
          app_assoc_rev (tbv 716) (termBelow_consT (tbv 702) tb0) (tbv 710) (tbv 611)
            (termBelow_consT (tbv 702) (tbv 710)) (tbv 712)
            assumeHead (app_cons (tbv 702) tb0 (tbv 710) (tbv 710) (app_nil (tbv 710))) (weakHead hApB)
        refine exI_self 712 _ (exI_self 713 _ (exI_self 714 _ ?_))
        refine exI 715 (consT (.var 702) (.var 715)) _
          (safe_of_boundIn_below (lo := 716) (hi := 906)
            (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))
            (termBelow_consT (termBelow_var (by decide)) (termBelow_var (by decide)))) ?_
        simp only [Form.ex, Form.subst, show (716 : Nat) ≠ 715 by decide, show (600 : Nat) ≠ 715 by decide,
          show (710 : Nat) ≠ 715 by decide, show (702 : Nat) ≠ 715 by decide, show (703 : Nat) ≠ 715 by decide,
          show (711 : Nat) ≠ 715 by decide, show (712 : Nat) ≠ 715 by decide, show (713 : Nat) ≠ 715 by decide,
          show (714 : Nat) ≠ 715 by decide, ↓reduceIte, consT_subst, hBodySub _ _ _ _ _ _ _ _ _ 715 (Or.inl (by decide)), Term.subst]
        refine exI_below 716 (.var 611) _ (hBodyB _ _ _ _ _ _ _ _ _) (tbv 611) ?_
        simp only [hBodySub _ _ _ _ _ _ _ _ _ 716 (Or.inl (by decide)), consT_subst, Term.subst,
          show (600 : Nat) ≠ 716 by decide, show (710 : Nat) ≠ 716 by decide, show (702 : Nat) ≠ 716 by decide,
          show (703 : Nat) ≠ 716 by decide, show (711 : Nat) ≠ 716 by decide, show (712 : Nat) ≠ 716 by decide,
          show (713 : Nat) ≠ 716 by decide, show (714 : Nat) ≠ 716 by decide, show (715 : Nat) ≠ 716 by decide, ↓reduceIte]
        exact andI (weakHead hWold) (andI (isWord_cons (tbv 702) (tbv 715) (weakHead hWhi))
          (andI (weakHead hApRem) (andI hPlFin
            (andI (app_cons (tbv 702) (tbv 715) (tbv 714) (tbv 703) (weakHead hApDs))
              (andI hRevFin (andI hApBFin
                (andI (allGt_cons (tbv 600) (tbv 702) (tbv 715) (weakHead (weakHead assumeHead)) (weakHead hGtHi))
                      (weakHead hHLe))))))))
  -- Bounce 600 → 910, 700 → 911, 710 → 912, 711 → 913, and 712..716 → 914..918!
  have hC0 : Prov [] (.all 600 (.all 700 (.all 710 (.all 711
      (.imp (IsWord (.var 700)) (G (.var 700) (.var 710) (.var 711))))))) := by
    refine allI 600 (freshInCtx_nil _) (allI 700 (freshInCtx_nil _) (allI 710 (freshInCtx_nil _)
      (allI 711 (freshInCtx_nil _) (impI ?_))))
    exact allE_self 711 _ (allE_self 710 _ (impE (allE_self 700 _ (ofDerives (Γ := [IsWord (.var 700)]) hW')) assumeHead))
  have hBG : ∀ d' a' d0', AllBoundIn 712 906 (G d' a' d0') := fun _ _ _ =>
    allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
        (hExB_bound 712 713 714 715 716 712 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))
  have e1 := allE_ge906 (lo := 0) 600 910 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _)) (allBoundIn_mono (by omega) (by omega) (hBG _ _ _))))))
    (by omega) hC0
  simp only [G, Form.subst, show (700 : Nat) ≠ 600 by decide, show (710 : Nat) ≠ 600 by decide,
    show (711 : Nat) ≠ 600 by decide, ↓reduceIte, isWord_subst _ 600 (Or.inl (by decide)),
    app_subst _ _ _ 600 (Or.inl (by decide)), consT_subst, hExB_sub _ _ _ _ 600 (Or.inl (by decide)), Term.subst] at e1
  have e2 := allE_ge906 (lo := 0) 700 911 _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
            (hExB_bound 712 713 714 715 716 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))))
    (by omega) e1
  simp only [Form.subst, show (710 : Nat) ≠ 700 by decide, show (711 : Nat) ≠ 700 by decide,
    show (910 : Nat) ≠ 700 by decide, ↓reduceIte, isWord_subst _ 700 (Or.inl (by decide)),
    app_subst _ _ _ 700 (Or.inl (by decide)), consT_subst, hExB_sub _ _ _ _ 700 (Or.inl (by decide)), Term.subst] at e2
  have e3 := allE_ge906 (lo := 0) 710 912 _
    (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
            (hExB_bound 712 713 714 715 716 0 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))))))
    (by omega) e2
  simp only [Form.subst, show (711 : Nat) ≠ 710 by decide, show (910 : Nat) ≠ 710 by decide,
    show (911 : Nat) ≠ 710 by decide, ↓reduceIte, isWord_subst _ 710 (Or.inl (by decide)),
    app_subst _ _ _ 710 (Or.inl (by decide)), consT_subst, hExB_sub _ _ _ _ 710 (Or.inl (by decide)), Term.subst] at e3
  have e4 := allE_ge906 (lo := 712) 711 913 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _))
          (hExB_bound 712 713 714 715 716 712 _ _ _ _ (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)))))
    (by omega) e3
  simp only [Form.subst, show (910 : Nat) ≠ 711 by decide, show (911 : Nat) ≠ 711 by decide,
    show (912 : Nat) ≠ 711 by decide, ↓reduceIte, isWord_subst _ 711 (Or.inl (by decide)),
    app_subst _ _ _ 711 (Or.inl (by decide)), consT_subst, hExB_sub _ _ _ _ 711 (Or.inl (by decide)), Term.subst] at e4
  -- Rename existentials 712..716 → 914..918 under 910..913!
  have hHigh : Prov [] (.all 910 (.all 911 (.all 912 (.all 913
      (.imp (IsWord (.var 911)) (.imp (IsWord (.var 912)) (.imp (App (.var 911) (consT .zero .zero) (.var 913))
        (exB 914 915 916 917 918 (.var 910) (.var 912) (.var 911) (.var 913))))))))) := by
    refine allI 910 (freshInCtx_nil _) (allI 911 (freshInCtx_nil _) (allI 912 (freshInCtx_nil _) (allI 913 (freshInCtx_nil _) (impI (impI (impI ?_))))))
    let Δh := [App (.var 911) (consT .zero .zero) (.var 913), IsWord (.var 912), IsWord (.var 911)]
    have hEx7 : Prov Δh (exB 712 713 714 715 716 (.var 910) (.var 912) (.var 911) (.var 913)) :=
      impE (impE (impE (ofDerives (Γ := Δh) e4) (weakHead (weakHead assumeHead))) (weakHead assumeHead)) assumeHead
    have hFr7h : ∀ u, 712 ≤ u → u ≤ 716 → FreshInCtx u Δh := fun u hlo hhi =>
      freshInCtx_cons (app_not_free (by simp [Term.vars]; omega) (not_mem_consT (by simp [Term.vars]) (by simp [Term.vars])) (by simp [Term.vars]; omega))
        (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega))
          (freshInCtx_cons (isWord_not_free (by simp [Term.vars]; omega)) (freshInCtx_nil _)))
    have hNF7h : ∀ u, 712 ≤ u → u ≤ 716 → u ∉ (exB 914 915 916 917 918 (.var 910) (.var 912) (.var 911) (.var 913)).freeVars := fun u hlo hhi hm => by
      simp only [exB, Form.ex, Form.freeVars, List.mem_filter] at hm
      rcases hBodyFV _ _ _ _ _ _ _ _ _ u hm.1.1.1.1.1 with h | h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    refine exE5 712 713 714 715 716
      (hFr7h 712 (by omega) (by omega)) (hFr7h 713 (by omega) (by omega))
      (hFr7h 714 (by omega) (by omega)) (hFr7h 715 (by omega) (by omega))
      (hFr7h 716 (by omega) (by omega))
      (hNF7h 712 (by omega) (by omega)) (hNF7h 713 (by omega) (by omega))
      (hNF7h 714 (by omega) (by omega)) (hNF7h 715 (by omega) (by omega))
      (hNF7h 716 (by omega) (by omega)) hEx7 ?_
    refine exI 914 (.var 712) _ (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))))) (tbv 712)) ?_
    simp only [Form.ex, Form.subst, show (915 : Nat) ≠ 914 by decide, show (916 : Nat) ≠ 914 by decide,
      show (917 : Nat) ≠ 914 by decide, show (918 : Nat) ≠ 914 by decide,
      show (910 : Nat) ≠ 914 by decide, show (911 : Nat) ≠ 914 by decide, show (912 : Nat) ≠ 914 by decide,
      show (913 : Nat) ≠ 914 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 914 (Or.inr (by decide)), Term.subst]
    refine exI 915 (.var 713) _ (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))) (tbv 713)) ?_
    simp only [Form.subst, show (916 : Nat) ≠ 915 by decide, show (917 : Nat) ≠ 915 by decide, show (918 : Nat) ≠ 915 by decide,
      show (910 : Nat) ≠ 915 by decide, show (911 : Nat) ≠ 915 by decide, show (912 : Nat) ≠ 915 by decide,
      show (913 : Nat) ≠ 915 by decide, show (712 : Nat) ≠ 915 by decide, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ 915 (Or.inr (by decide)), Term.subst]
    refine exI 916 (.var 714) _ (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))) (tbv 714)) ?_
    simp only [Form.subst, show (917 : Nat) ≠ 916 by decide, show (918 : Nat) ≠ 916 by decide,
      show (910 : Nat) ≠ 916 by decide, show (911 : Nat) ≠ 916 by decide, show (912 : Nat) ≠ 916 by decide,
      show (913 : Nat) ≠ 916 by decide, show (712 : Nat) ≠ 916 by decide, show (713 : Nat) ≠ 916 by decide, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ 916 (Or.inr (by decide)), Term.subst]
    refine exI 917 (.var 715) _ (safe_of_boundIn_below (lo := 800) (hi := 920)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))) (tbv 715)) ?_
    simp only [Form.subst, show (918 : Nat) ≠ 917 by decide,
      show (910 : Nat) ≠ 917 by decide, show (911 : Nat) ≠ 917 by decide, show (912 : Nat) ≠ 917 by decide,
      show (913 : Nat) ≠ 917 by decide, show (712 : Nat) ≠ 917 by decide, show (713 : Nat) ≠ 917 by decide,
      show (714 : Nat) ≠ 917 by decide, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ 917 (Or.inr (by decide)), Term.subst]
    refine exI_below 918 (.var 716) _ (hBodyB _ _ _ _ _ _ _ _ _) (tbv 716) ?_
    simp only [hBodySub _ _ _ _ _ _ _ _ _ 918 (Or.inr (by decide)), Term.subst,
      show (910 : Nat) ≠ 918 by decide, show (911 : Nat) ≠ 918 by decide, show (912 : Nat) ≠ 918 by decide,
      show (913 : Nat) ≠ 918 by decide, show (712 : Nat) ≠ 918 by decide, show (713 : Nat) ≠ 918 by decide,
      show (714 : Nat) ≠ 918 by decide, show (715 : Nat) ≠ 918 by decide, ↓reduceIte]
    exact assumeHead
  -- Instantiate 910..913 at c, ds, accum, ds0!
  have hExB914_sub : ∀ c' a' d' d0' x, (910 ≤ x ∧ x ≤ 913) → ∀ s,
      (exB 914 915 916 917 918 c' a' d' d0').subst x s =
      exB 914 915 916 917 918 (c'.subst x s) (a'.subst x s) (d'.subst x s) (d0'.subst x s) := fun _ _ _ _ x hx _ => by
    have h14' : (914 : Nat) ≠ x := by omega
    have h15' : (915 : Nat) ≠ x := by omega
    have h16' : (916 : Nat) ≠ x := by omega
    have h17' : (917 : Nat) ≠ x := by omega
    have h18' : (918 : Nat) ≠ x := by omega
    simp only [exB, Form.ex, Form.subst, h14', h15', h16', h17', h18', ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ x (Or.inr (by omega)), Term.subst]
  have hEx914_B : ∀ c' a' d' d0', AllBoundIn 800 920 (exB 914 915 916 917 918 c' a' d' d0') := fun _ _ _ _ =>
    allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))))
  have i1 := allE_below (lo := 800) (hi := 920) 910 c _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (hEx914_B _ _ _ _)))))))
    hc (ofDerives (Γ := Γ) hHigh)
  simp only [Form.subst, show (911 : Nat) ≠ 910 by decide, show (912 : Nat) ≠ 910 by decide,
    show (913 : Nat) ≠ 910 by decide, ↓reduceIte, isWord_subst _ 910 (Or.inr (by decide)),
    app_subst _ _ _ 910 (Or.inr (by decide)), consT_subst, hExB914_sub _ _ _ _ 910 ⟨by decide, by decide⟩, Term.subst] at i1
  have i2 := allE_below (lo := 800) (hi := 920) 911 ds _
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (hEx914_B _ _ _ _))))))
    hds i1
  simp only [Form.subst, show (912 : Nat) ≠ 911 by decide, show (913 : Nat) ≠ 911 by decide, ↓reduceIte,
    isWord_subst _ 911 (Or.inr (by decide)), app_subst _ _ _ 911 (Or.inr (by decide)), consT_subst,
    hExB914_sub _ _ _ _ 911 ⟨by decide, by decide⟩, Term.subst,
    term_subst_of_not_free c 911 ds (termBelow_not_mem hc (by omega))] at i2
  have i3 := allE_below (lo := 800) (hi := 920) 912 accum _
    (allBoundIn_all (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (hEx914_B _ _ _ _)))))
    ha i2
  simp only [Form.subst, show (913 : Nat) ≠ 912 by decide, ↓reduceIte,
    isWord_subst _ 912 (Or.inr (by decide)), app_subst _ _ _ 912 (Or.inr (by decide)), consT_subst,
    hExB914_sub _ _ _ _ 912 ⟨by decide, by decide⟩, Term.subst,
    term_subst_of_not_free c 912 accum (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free ds 912 accum (termBelow_not_mem hds (by omega))] at i3
  have i4 := allE_below (lo := 800) (hi := 920) 913 ds0 _
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (isWord_boundIn _))
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (app_boundIn _ _ _)) (hEx914_B _ _ _ _))))
    hds0 i3
  simp only [Form.subst, ↓reduceIte, isWord_subst _ 913 (Or.inr (by decide)),
    app_subst _ _ _ 913 (Or.inr (by decide)), consT_subst,
    hExB914_sub _ _ _ _ 913 ⟨by decide, by decide⟩, Term.subst,
    term_subst_of_not_free c 913 ds0 (termBelow_not_mem hc (by omega)),
    term_subst_of_not_free ds 913 ds0 (termBelow_not_mem hds (by omega)),
    term_subst_of_not_free accum 913 ds0 (termBelow_not_mem ha (by omega))] at i4
  have hEx914 : Prov Γ (exB 914 915 916 917 918 c accum ds ds0) := impE (impE (impE i4 hWds) hWa) hApp0
  -- Rename 914..918 → bV, remV, oldV, hiV, rhiV!
  have hRenClosed : Prov [] (.imp (exB 914 915 916 917 918 c accum ds ds0) (exB bV remV oldV hiV rhiV c accum ds ds0)) := by
    refine impI ?_
    have hFr9 : ∀ u, 914 ≤ u → u ≤ 918 → FreshInCtx u [exB 914 915 916 917 918 c accum ds ds0] := fun u hlo hhi =>
      freshInCtx_cons (by
        intro hm; simp only [exB, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
        rcases hBodyFV _ _ _ _ _ _ _ _ _ u hm.1.1.1.1.1 with h | h | h | h | h | h | h | h | h
        · exact termBelow_not_mem hc (by omega) h
        · exact termBelow_not_mem ha (by omega) h
        · exact termBelow_not_mem hds (by omega) h
        · exact termBelow_not_mem hds0 (by omega) h
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega
        · simp [Term.vars] at h; omega) (freshInCtx_nil _)
    have hNF9 : ∀ u, 914 ≤ u → u ≤ 918 → u ∉ (exB bV remV oldV hiV rhiV c accum ds ds0).freeVars := fun u hlo hhi hm => by
      simp only [exB, Form.ex, Form.freeVars, List.mem_filter] at hm
      rcases hBodyFV _ _ _ _ _ _ _ _ _ u hm.1.1.1.1.1 with h | h | h | h | h | h | h | h | h
      · exact termBelow_not_mem hc (by omega) h
      · exact termBelow_not_mem ha (by omega) h
      · exact termBelow_not_mem hds (by omega) h
      · exact termBelow_not_mem hds0 (by omega) h
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega
    refine exE5 914 915 916 917 918
      (hFr9 914 (by omega) (by omega)) (hFr9 915 (by omega) (by omega))
      (hFr9 916 (by omega) (by omega)) (hFr9 917 (by omega) (by omega))
      (hFr9 918 (by omega) (by omega))
      (hNF9 914 (by omega) (by omega)) (hNF9 915 (by omega) (by omega))
      (hNF9 916 (by omega) (by omega)) (hNF9 917 (by omega) (by omega))
      (hNF9 918 (by omega) (by omega)) assumeHead ?_
    refine exI bV (.var 914) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))))
      (termOutside_var_ge (by omega))) ?_
    simp only [Form.ex, Form.subst, Ne.symm h12, Ne.symm h13, Ne.symm h14, Ne.symm h15, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ bV (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free c bV (.var 914) hb_nf.1, term_subst_of_not_free accum bV (.var 914) hb_nf.2.1,
      term_subst_of_not_free ds bV (.var 914) hb_nf.2.2.1, term_subst_of_not_free ds0 bV (.var 914) hb_nf.2.2.2]
    refine exI remV (.var 915) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))))
      (termOutside_var_ge (by omega))) ?_
    simp only [Form.subst, Ne.symm h23, Ne.symm h24, Ne.symm h25, show (914 : Nat) ≠ remV by omega, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ remV (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free c remV (.var 915) hr_nf.1, term_subst_of_not_free accum remV (.var 915) hr_nf.2.1,
      term_subst_of_not_free ds remV (.var 915) hr_nf.2.2.1, term_subst_of_not_free ds0 remV (.var 915) hr_nf.2.2.2]
    refine exI oldV (.var 916) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _))))
      (termOutside_var_ge (by omega))) ?_
    simp only [Form.subst, Ne.symm h34, Ne.symm h35, show (914 : Nat) ≠ oldV by omega, show (915 : Nat) ≠ oldV by omega, ↓reduceIte,
      hBodySub _ _ _ _ _ _ _ _ _ oldV (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free c oldV (.var 916) ho_nf.1, term_subst_of_not_free accum oldV (.var 916) ho_nf.2.1,
      term_subst_of_not_free ds oldV (.var 916) ho_nf.2.2.1, term_subst_of_not_free ds0 oldV (.var 916) ho_nf.2.2.2]
    refine exI hiV (.var 917) _ (safe_of_boundIn_outside (lo := 0) (hi := 906)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (hBodyB _ _ _ _ _ _ _ _ _)))
      (termOutside_var_ge (by omega))) ?_
    simp only [Form.subst, Ne.symm h45, show (914 : Nat) ≠ hiV by omega, show (915 : Nat) ≠ hiV by omega,
      show (916 : Nat) ≠ hiV by omega, ↓reduceIte, hBodySub _ _ _ _ _ _ _ _ _ hiV (Or.inl (by omega)), Term.subst,
      term_subst_of_not_free c hiV (.var 917) hh_nf.1, term_subst_of_not_free accum hiV (.var 917) hh_nf.2.1,
      term_subst_of_not_free ds hiV (.var 917) hh_nf.2.2.1, term_subst_of_not_free ds0 hiV (.var 917) hh_nf.2.2.2]
    refine exI rhiV (.var 918) _ (safe_of_boundIn_outside (lo := 800) (hi := 906)
      (hBodyB _ _ _ _ _ _ _ _ _) (termOutside_var_ge (by omega))) ?_
    simp only [hBodySub _ _ _ _ _ _ _ _ _ rhiV (Or.inl (by omega)), Term.subst,
      show (914 : Nat) ≠ rhiV by omega, show (915 : Nat) ≠ rhiV by omega, show (916 : Nat) ≠ rhiV by omega,
      show (917 : Nat) ≠ rhiV by omega, ↓reduceIte,
      term_subst_of_not_free c rhiV (.var 918) hrh_nf.1, term_subst_of_not_free accum rhiV (.var 918) hrh_nf.2.1,
      term_subst_of_not_free ds rhiV (.var 918) hrh_nf.2.2.1, term_subst_of_not_free ds0 rhiV (.var 918) hrh_nf.2.2.2]
    exact assumeHead
  exact impE (ofDerives hRenClosed) hEx914

end Stair28ToHardy.PlanCyclePA

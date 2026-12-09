import PAKit.BuchholzValid

/-!
# Buchholz Proof-Code Evaluator, Part 1 (`BuchholzEval1`)

Builds on `PAKit.BuchholzValid` to establish:
- Small list, step-bound, rank, and `MaxO` helpers (`subL_absorb`, `subL_cons_head`,
  `stepBoundP_le`, `stepBoundP_refl_of_normLeP`, `rankLt_succ_to_le`, `rankLe_negF`,
  `rankLe_and_to_lt`, `rankLe_all_inst_to_lt`, `maxO_normLeP`),
- `StepRes O p Γ α r s` and `BuchholzStepOracle` (extending `BuchholzOracle` with
  `allLeaf_step` and `lazyLeaf_step`),
- `IsGround O p Γ α r s` (the 7-way ground proof-code predicate, its constructors, and
  unpacked 7-branch eliminator `isGround_cases`),
- `applyAll` (instantiating a ground `IsAll h (allF x a)` derivation at any bounded numeral `n`,
  proved by strong induction on proof-code size `h`).
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

private theorem consL_vars (a b : Term) (z : Nat) : z ∈ (consL a b).vars ↔ z ∈ a.vars ∨ z ∈ b.vars := by
  simp [consL, consT, pairT_vars, Term.vars]

/-! ## 0. Small List, Bound, Rank, and `MaxO` Helpers -/

theorem subL_absorb {Δ : List Form} {a G : Term} (ha : TermBelow 800 a) (hG : TermBelow 800 G)
    (hmem : Prov Δ (MemL a G)) : Prov Δ (SubL (consL a G) G) :=
  subL_cons ha hG hG hmem (subL_refl hG)

theorem subL_cons_head {Δ : List Form} {a b G : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hG : TermBelow 800 G)
    (hmem : Prov Δ (MemL a G)) : Prov Δ (SubL (consL a (consL b G)) (consL b G)) :=
  subL_cons ha (termBelow_consL hb hG) (termBelow_consL hb hG) (memL_tail ha hb hG hmem) (subL_refl (termBelow_consL hb hG))

theorem stepBoundP_le {Δ : List Form} {p s t1 t2 : Term}
    (hp : TermBelow 800 p) (hs : TermBelow 800 s) (ht1 : TermBelow 800 t1) (ht2 : TermBelow 800 t2)
    (hle : Prov Δ (.le t1 t2)) (hsb : Prov Δ (StepBoundP p s t2)) : Prov Δ (StepBoundP p s t1) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (.le (.var 2) (.var 3)) (.imp (StepBoundP (.var 0) (.var 1) (.var 3)) (StepBoundP (.var 0) (.var 1) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    refine exE3_low_head fb0 fb1 fb2 10 11 12 (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))
      (ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 3) (by omega))) (ctxFreeBelow_nil 10))
      (fun z hz => by rcases stepBoundP_freeVars (.var 0) (.var 1) (.var 2) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
      (fun z hz => by rcases stepBoundP_freeVars (.var 0) (.var 1) (.var 3) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp (disch := omega) only [form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb0) (Or.inl (by omega)), pow2O_subst (x := fb1) (Or.inl (by omega)), pow2O_subst (x := fb2) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, if_neg]
    refine exI_b fb0 (.var 10) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))))) (tbV8 10) ?_
    simp (disch := omega) only [form_subst_ex_ne (show fb1 ≠ fb0 by omega), form_subst_ex_ne (show fb2 ≠ fb0 by omega),
      form_subst_and, subst_le, Form.subst, Code.pairT_subst, pow2O_subst (x := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    refine exI_b fb1 (.var 11) _ (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _)))) (tbV8 11) ?_
    simp (disch := omega) only [form_subst_ex_ne (show fb2 ≠ fb1 by omega), form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    refine exI_b fb2 (.var 12) _ (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (pow2O_boundIn _ _) (allBoundIn_lt _ _ _ _))) (tbV8 12) ?_
    simp (disch := omega) only [form_subst_and, subst_le, Form.subst, Code.pairT_subst,
      pow2O_subst (x := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    exact andI (andEL assumeHead) (andI (andEL (andER assumeHead)) (leTransCtx (weakHead assumeHead) (andER (andER assumeHead))))
  have hi := inst0123 (Γ := Δ) hClosed (allBoundIn_imp (allBoundIn_lt _ _ _ _) (allBoundIn_imp (stepBoundP_boundIn _ _ _) (stepBoundP_boundIn _ _ _))) hp hs ht1 ht2
  have hSubLo : ∀ {z : Nat} (_ : z < 820) a1 a2 a3 u, (StepBoundP a1 a2 a3).subst z u = StepBoundP (a1.subst z u) (a2.subst z u) (a3.subst z u) :=
    fun hz _ _ _ _ => stepBoundP_subst (by omega) (by omega) (by omega) (Or.inl (by omega)) _ _ _ _
  have hSubHi : ∀ {z : Nat} (_ : 906 ≤ z) a1 a2 a3 u, (StepBoundP a1 a2 a3).subst z u = StepBoundP (a1.subst z u) (a2.subst z u) (a3.subst z u) :=
    fun hz _ _ _ _ => stepBoundP_subst (by omega) (by omega) (by omega) (Or.inr hz) _ _ _ _
  simp (disch := omega) only [Form.subst, subst_le, hSubLo, hSubHi, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 hs, tb_sub_800 ht1] at hi
  exact impE (impE hi hle) hsb

theorem stepBoundP_refl_of_normLeP {Δ : List Form} {p α s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 α) (hs : TermBelow 800 s)
    (hn : Prov Δ (NormLeP p α s)) : Prov Δ (StepBoundP p s s) :=
  stepBoundP_le hp hs hs (termBelow_succ hs) (leOfLt (ltSuccSelf s)) (stepBoundP_succ_of_normLeP hp ha hs hn)

theorem rankLt_succ_to_le {Δ : List Form} {c r : Term} (h : Prov Δ (RankLt c (.succ r))) : Prov Δ (RankLe c r) := h

theorem rankLe_negF {Δ : List Form} {c nc r : Term}
    (hc : TermBelow 800 c) (hnc : TermBelow 800 nc) (hr : TermBelow 800 r)
    (hneg : Prov Δ (NegF c nc)) (hrk : Prov Δ (RankLe c r)) : Prov Δ (RankLe nc r) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (NegF (.var 0) (.var 1)) (.imp (RankLe (.var 0) (.var 2)) (RankLe (.var 1) (.var 2))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _))
      (ctxFreeBelow_cons (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega)))) (ctxFreeBelow_nil 10))
      (fun z hz => by rcases rankLe_freeVars (.var 1) (.var 2) z hz with h | h <;> simp [Term.vars] at h <;> omega)
      (fun z hz => by rcases rankLe_freeVars (.var 0) (.var 2) z hz with h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp (disch := omega) only [form_subst_and, subst_le, rankF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    exact rankLe_intro (tbV8 1) (tbV8 10) (tbV8 2) (rankF_negF (tbV8 0) (tbV8 1) (tbV8 10) (weakHead assumeHead) (andEL assumeHead)) (andER assumeHead)
  have hi := inst012 (Γ := Δ) hClosed (allBoundIn_imp (negF_boundIn _ _) (allBoundIn_imp (rankLe_boundIn _ _) (rankLe_boundIn _ _))) hc hnc hr
  have hSubNLo : ∀ {z : Nat} (_ : z < 900) a b u, (NegF a b).subst z u = NegF (a.subst z u) (b.subst z u) := fun hz _ _ _ => negF_subst (Or.inl hz) _ _ _
  have hSubNHi : ∀ {z : Nat} (_ : 906 ≤ z) a b u, (NegF a b).subst z u = NegF (a.subst z u) (b.subst z u) := fun hz _ _ _ => negF_subst (Or.inr hz) _ _ _
  have hSubRLo : ∀ {z : Nat} (_ : z < 820) a b u, (RankLe a b).subst z u = RankLe (a.subst z u) (b.subst z u) := fun hz _ _ _ => rankLe_subst (by omega) (Or.inl (by omega)) _ _ _
  have hSubRHi : ∀ {z : Nat} (_ : 906 ≤ z) a b u, (RankLe a b).subst z u = RankLe (a.subst z u) (b.subst z u) := fun hz _ _ _ => rankLe_subst (by omega) (Or.inr hz) _ _ _
  simp (disch := omega) only [Form.subst, hSubNLo, hSubNHi, hSubRLo, hSubRHi, Term.subst, ↓reduceIte, if_neg, tb_sub_800 hc, tb_sub_800 hnc] at hi
  exact impE (impE hi hneg) hrk

theorem rankLe_and_to_lt {Δ : List Form} {a b r : Term}
    (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hr : TermBelow 800 r)
    (hok : Prov Δ (FormOk nilL (andF a b))) (hrk : Prov Δ (RankLe (andF a b) r)) :
    Prov Δ (.and (RankLt a r) (RankLt b r)) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.imp (FormOk nilL (andF (.var 0) (.var 1)))
      (.imp (RankLe (andF (.var 0) (.var 1)) (.var 2)) (.and (RankLt (.var 0) (.var 2)) (RankLt (.var 1) (.var 2)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (impI (impI ?_))))
    have hG : AllFreeBelow 10 (.and (RankLt (.var 0) (.var 2)) (RankLt (.var 1) (.var 2))) :=
      allFreeBelow_and (fun z hz => by rcases rankLt_freeVars (.var 0) (.var 2) z hz with h | h <;> simp [Term.vars] at h <;> omega)
        (fun z hz => by rcases rankLt_freeVars (.var 1) (.var 2) z hz with h | h <;> simp [Term.vars] at h <;> omega)
    refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _))
      (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 10) (termBelow_andF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))) (ctxFreeBelow_nil 10))
      hG (fun z hz => by rcases rankLe_freeVars (andF (.var 0) (.var 1)) (.var 2) z hz with h | h; simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> omega; simp [Term.vars] at h; omega) ?_
    simp (disch := omega) only [form_subst_and, subst_le, tagT_subst, Code.pairT_subst, rankF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    have hCtx11 : CtxFreeBelow 11 _ := ctxFreeBelow_cons
      (allFreeBelow_and (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_andF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 10) (by omega))))
        (allFreeBelow_le (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 2) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 11) (termBelow_andF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))) (ctxFreeBelow_nil 11))
    refine exE1_low fb2 11 (rankF_total (termBelow_zero 800) (tbV8 0) (andEL (formOk_nil_bin_inv 6 (Or.inl rfl) (tbV8 0) (tbV8 1) (weakHead assumeHead)))) (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _)
      hCtx11 (allFreeBelow_mono (by omega) hG)
      (allFreeBelow_ex fun z hz => by
        have h := (pairT_vars (.var 0) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx12 => ?_
    simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx12 ⊢
    refine exE1_low fb2 12 (rankF_total (termBelow_zero 800) (tbV8 1) (andER (formOk_nil_bin_inv 6 (Or.inl rfl) (tbV8 0) (tbV8 1) (weakHead (weakHead assumeHead))))) (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _)
      hCtx12 (allFreeBelow_mono (by omega) hG)
      (allFreeBelow_ex fun z hz => by
        have h := (pairT_vars (.var 1) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    refine withHead fun hRk1 => ?_
    have hLts := rankF_bin_lt 6 (Or.inl rfl) (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (tbV8 12)
      (andEL (weakHead (weakHead assumeHead))) (weakHead assumeHead) hRk1
    exact andI (rankLt_intro (tbV8 0) (tbV8 11) (tbV8 2) (weakHead assumeHead) (ltLeTransCtx (andEL hLts) (andER (weakHead (weakHead assumeHead)))))
      (rankLt_intro (tbV8 1) (tbV8 12) (tbV8 2) hRk1 (ltLeTransCtx (andER hLts) (andER (weakHead (weakHead assumeHead)))))
  have hi := inst012 (Γ := Δ) hClosed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (rankLe_boundIn _ _) (allBoundIn_and (rankLt_boundIn _ _) (rankLt_boundIn _ _)))) ha hb hr
  have hSubOkLo : ∀ {z : Nat} (_ : z < 900) a1 a2 u, (FormOk a1 a2).subst z u = FormOk (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => formOk_subst (Or.inl hz) _ _ _
  have hSubOkHi : ∀ {z : Nat} (_ : 906 ≤ z) a1 a2 u, (FormOk a1 a2).subst z u = FormOk (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => formOk_subst (Or.inr hz) _ _ _
  have hSubRLeLo : ∀ {z : Nat} (_ : z < 820) a1 a2 u, (RankLe a1 a2).subst z u = RankLe (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => rankLe_subst (by omega) (Or.inl (by omega)) _ _ _
  have hSubRLeHi : ∀ {z : Nat} (_ : 906 ≤ z) a1 a2 u, (RankLe a1 a2).subst z u = RankLe (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => rankLe_subst (by omega) (Or.inr hz) _ _ _
  have hSubRLtLo : ∀ {z : Nat} (_ : z < 820) a1 a2 u, (RankLt a1 a2).subst z u = RankLt (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => rankLt_subst (by omega) (Or.inl (by omega)) _ _ _
  have hSubRLtHi : ∀ {z : Nat} (_ : 906 ≤ z) a1 a2 u, (RankLt a1 a2).subst z u = RankLt (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => rankLt_subst (by omega) (Or.inr hz) _ _ _
  simp (disch := omega) only [Form.subst, form_subst_and, tagT_subst, Code.pairT_subst,
    hSubOkLo, hSubOkHi, hSubRLeLo, hSubRLeHi, hSubRLtLo, hSubRLtHi, Term.subst, ↓reduceIte, if_neg, tb_sub_800 ha, tb_sub_800 hb] at hi
  exact impE (impE hi hok) hrk

theorem rankLe_all_inst_to_lt {Δ : List Form} {x a n an r : Term}
    (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hn : TermBelow 800 n) (han : TermBelow 800 an) (hr : TermBelow 800 r)
    (hok : Prov Δ (FormOk nilL (allF x a))) (hinst : Prov Δ (InstF x n a an)) (hrk : Prov Δ (RankLe (allF x a) r)) :
    Prov Δ (RankLt an r) := by
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.imp (FormOk nilL (allF (.var 0) (.var 1)))
      (.imp (InstF (.var 0) (.var 2) (.var 1) (.var 3)) (.imp (RankLe (allF (.var 0) (.var 1)) (.var 4)) (RankLt (.var 3) (.var 4)))))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _) (impI (impI (impI ?_)))))))
    have hG : AllFreeBelow 10 (RankLt (.var 3) (.var 4)) := fun z hz => by rcases rankLt_freeVars (.var 3) (.var 4) z hz with h | h <;> simp [Term.vars] at h <;> omega
    refine exE1_low_head fb0 10 (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_lt _ _ _ _))
      (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 10) (termBelow_allF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))) (ctxFreeBelow_nil 10)))
      hG (fun z hz => by rcases rankLe_freeVars (allF (.var 0) (.var 1)) (.var 4) z hz with h | h; simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> omega; simp [Term.vars] at h; omega) ?_
    simp (disch := omega) only [form_subst_and, subst_le, tagT_subst, Code.pairT_subst, rankF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    have hCtx11 : CtxFreeBelow 11 _ := ctxFreeBelow_cons
      (allFreeBelow_and (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_allF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))) (termBelow_var (x := 10) (by omega))))
        (allFreeBelow_le (termBelow_var (x := 10) (by omega)) (termBelow_var (x := 4) (by omega))))
      (ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 2) (by omega)) (termBelow_var (x := 1) (by omega)) (termBelow_var (x := 3) (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 11) (termBelow_allF (termBelow_var (x := 0) (by omega)) (termBelow_var (x := 1) (by omega))))) (ctxFreeBelow_nil 11)))
    refine exE1_low fb2 11 (rankF_total (termBelow_consL (tbV8 0) (termBelow_zero 800)) (tbV8 1) (formOk_nil_q_inv 8 (Or.inl rfl) (tbV8 0) (tbV8 1) (weakHead (weakHead assumeHead)))) (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _)
      hCtx11 (allFreeBelow_mono (by omega) hG)
      (allFreeBelow_ex fun z hz => by
        have h := (pairT_vars (.var 1) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz)
        simp only [Term.vars, List.mem_singleton] at h; rcases h with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun _ => ?_
    simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
    exact rankLt_intro (tbV8 3) (tbV8 11) (tbV8 4)
      (instF_rankF (tbV8 1) (tbV8 11) (tbV8 0) (tbV8 2) (tbV8 3) assumeHead (weakHead (weakHead assumeHead)))
      (ltLeTransCtx (rankF_q_lt 8 (Or.inl rfl) (tbV8 0) (tbV8 1) (tbV8 10) (tbV8 11) (andEL (weakHead assumeHead)) assumeHead) (andER (weakHead assumeHead)))
  have hi := inst01234 (Γ := Δ) hClosed
    (allBoundIn_imp (formOk_boundIn _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_imp (rankLe_boundIn _ _) (rankLt_boundIn _ _)))) hx ha hn han hr
  have hSubOkLo : ∀ {z : Nat} (_ : z < 900) a1 a2 u, (FormOk a1 a2).subst z u = FormOk (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => formOk_subst (Or.inl hz) _ _ _
  have hSubOkHi : ∀ {z : Nat} (_ : 906 ≤ z) a1 a2 u, (FormOk a1 a2).subst z u = FormOk (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => formOk_subst (Or.inr hz) _ _ _
  have hSubILo : ∀ {z : Nat} (_ : z < 900) a1 a2 a3 a4 u, (InstF a1 a2 a3 a4).subst z u = InstF (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) := fun hz _ _ _ _ _ => instF_subst (Or.inl hz) _ _ _ _ _
  have hSubIHi : ∀ {z : Nat} (_ : 906 ≤ z) a1 a2 a3 a4 u, (InstF a1 a2 a3 a4).subst z u = InstF (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) := fun hz _ _ _ _ _ => instF_subst (Or.inr hz) _ _ _ _ _
  have hSubRLeLo : ∀ {z : Nat} (_ : z < 820) a1 a2 u, (RankLe a1 a2).subst z u = RankLe (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => rankLe_subst (by omega) (Or.inl (by omega)) _ _ _
  have hSubRLeHi : ∀ {z : Nat} (_ : 906 ≤ z) a1 a2 u, (RankLe a1 a2).subst z u = RankLe (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => rankLe_subst (by omega) (Or.inr hz) _ _ _
  have hSubRLtLo : ∀ {z : Nat} (_ : z < 820) a1 a2 u, (RankLt a1 a2).subst z u = RankLt (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => rankLt_subst (by omega) (Or.inl (by omega)) _ _ _
  have hSubRLtHi : ∀ {z : Nat} (_ : 906 ≤ z) a1 a2 u, (RankLt a1 a2).subst z u = RankLt (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => rankLt_subst (by omega) (Or.inr hz) _ _ _
  simp (disch := omega) only [Form.subst, tagT_subst, Code.pairT_subst,
    hSubOkLo, hSubOkHi, hSubILo, hSubIHi, hSubRLeLo, hSubRLeHi, hSubRLtLo, hSubRLtHi, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hn, tb_sub_800 han] at hi
  exact impE (impE (impE hi hok) hinst) hrk

theorem maxO_normLeP {Δ : List Form} {p a b m s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hmB : TermBelow 800 m) (hs : TermBelow 800 s)
    (hm : Prov Δ (MaxO a b m)) (h1 : Prov Δ (NormLeP p a s)) (h2 : Prov Δ (NormLeP p b s)) :
    Prov Δ (NormLeP p m s) :=
  orE hm
    (normLeP_congr hp hb hs hp hmB hs (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _) (weakHead h2))
    (normLeP_congr hp ha hs hp hmB hs (eqRefl _) (eqSymm (andER assumeHead)) (eqRefl _) (weakHead h1))

/-! ## 1. `StepRes` and `BuchholzStepOracle` -/

/-- One evaluation step result: a new valid proof code at a strictly smaller ordinal `α' < α`
    and monotone scale `s ≤ s'` satisfying `StepBoundP p s s'`. -/
def StepRes (O : BuchholzOracle) (p Γ α r s : Term) : Form :=
  .ex hv0 (.ex hv1 (.ex hv2
    (.and (Valid O p (.var hv0) Γ (.var hv1) r (.var hv2))
    (.and (LtO (.var hv1) α)
    (.and (.le s (.var hv2)) (StepBoundP p s (.var hv2)))))))

theorem stepRes_boundIn (O : BuchholzOracle) (p Γ α r s : Term) : AllBoundIn 800 906 (StepRes O p Γ α r s) :=
  allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
    (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (cmpO_boundIn _ _ _)
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (stepBoundP_boundIn _ _ _))))))

theorem stepRes_subst (O : BuchholzOracle) {z : Nat} (hz0 : z ≠ hv0) (hz1 : z ≠ hv1) (hz2 : z ≠ hv2)
    (hz : z < 820 ∨ 906 ≤ z) (p Γ α r s u : Term) :
    (StepRes O p Γ α r s).subst z u = StepRes O (p.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u) := by
  have hz900 : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
  simp only [StepRes, form_subst_ex_ne (Ne.symm hz0), form_subst_ex_ne (Ne.symm hz1), form_subst_ex_ne (Ne.symm hz2),
    form_subst_and, subst_le, valid_subst O hz900, cmpO_subst hz900,
    stepBoundP_subst (by omega) (by omega) (by omega) hz900, Term.subst, Ne.symm hz0, Ne.symm hz1, Ne.symm hz2, ↓reduceIte]

theorem stepRes_freeVars (O : BuchholzOracle) (p Γ α r s : Term) (z : Nat) (hz : z ∈ (StepRes O p Γ α r s).freeVars) :
    z ∈ p.vars ∨ z ∈ Γ.vars ∨ z ∈ α.vars ∨ z ∈ r.vars ∨ z ∈ s.vars := by
  simp only [StepRes, Form.ex, Form.and, Form.le, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
  rcases hz with ⟨⟨⟨hb, h802⟩, h801⟩, h800⟩
  rcases hb with hv | (hlt | (hle | hsb))
  · rcases (validTuple_vars p (.var hv0) Γ (.var hv1) r (.var hv2) z).mp (hornDerivable_freeVars (validBody_valid O) _ z hv) with h | h | h | h | h | h
    · exact Or.inl h
    · simp [Term.vars] at h; exact absurd h h800
    · exact Or.inr (Or.inl h)
    · simp [Term.vars] at h; exact absurd h h801
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · simp [Term.vars] at h; exact absurd h h802
  · rcases (pair3T_vars (.var hv1) α .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z hlt) with h | h | h
    · simp [Term.vars] at h; exact absurd h h801
    · exact Or.inr (Or.inr (Or.inl h))
    · simp [Term.vars] at h
  · simp only [Term.vars, List.mem_singleton] at hle
    rcases hle with h | h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · exact absurd h h802
  · rcases stepBoundP_freeVars p s (.var hv2) z hsb with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · simp [Term.vars] at h; exact absurd h h802

theorem allFreeBelow_stepRes (O : BuchholzOracle) {N : Nat} {p Γ α r s : Term}
    (hp : TermBelow N p) (hG : TermBelow N Γ) (ha : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s) :
    AllFreeBelow N (StepRes O p Γ α r s) := fun z hz => by
  rcases stepRes_freeVars O p Γ α r s z hz with h | h | h | h | h
  · exact hp z h
  · exact hG z h
  · exact ha z h
  · exact hr z h
  · exact hs z h

theorem stepRes_intro (O : BuchholzOracle) {Δ : List Form} {p h' Γ α α' r s s' : Term}
    (hp : TermBelow 800 p) (hh' : TermBelow 800 h') (hG : TermBelow 800 Γ) (ha : TermBelow 800 α)
    (ha' : TermBelow 800 α') (hr : TermBelow 800 r) (hs : TermBelow 800 s) (hs' : TermBelow 800 s')
    (hv : Prov Δ (Valid O p h' Γ α' r s')) (hlt : Prov Δ (LtO α' α))
    (hle : Prov Δ (.le s s')) (hsb : Prov Δ (StepBoundP p s s')) :
    Prov Δ (StepRes O p Γ α r s) := by
  dsimp only [StepRes]
  refine exI_list_b [hv0, hv1, hv2] [h', α', s']
    (.and (Valid O p (.var hv0) Γ (.var hv1) r (.var hv2)) (.and (LtO (.var hv1) α) (.and (.le s (.var hv2)) (StepBoundP p s (.var hv2)))))
    rfl (by decide) (by decide) (by simp [hh', ha', hs'])
    (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (stepBoundP_boundIn _ _ _)))) ?_
  have hSubSB : ∀ {z : Nat} (_ : z < 820) a1 a2 a3 u, (StepBoundP a1 a2 a3).subst z u = StepBoundP (a1.subst z u) (a2.subst z u) (a3.subst z u) :=
    fun hz _ _ _ _ => stepBoundP_subst (by omega) (by omega) (by omega) (Or.inl (by omega)) _ _ _ _
  simp (disch := omega) only [substTerms, form_subst_and, subst_le, vsub_lo O, cmpsub_lo, hSubSB, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 hh', tb_sub_800 hG, tb_sub_800 ha, tb_sub_800 ha', tb_sub_800 hr, tb_sub_800 hs]
  exact andI hv (andI hlt (andI hle hsb))

theorem stepRes_elim (O : BuchholzOracle) {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 3 ≤ 700) {p Γ α r s : Term} {q : Form}
    (hp : TermBelow N p) (hG : TermBelow N Γ) (ha : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q) (hsr : Prov Δ (StepRes O p Γ α r s))
    (k : ∀ {Δ' : List Form}, CtxFreeBelow (b + 3) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (Valid O p (.var b) Γ (.var (b + 1)) r (.var (b + 2))) →
      Prov Δ' (LtO (.var (b + 1)) α) → Prov Δ' (.le s (.var (b + 2))) →
      Prov Δ' (StepBoundP p s (.var (b + 2))) → Prov Δ' q) :
    Prov Δ q := by
  have hp8 : TermBelow 800 p := termBelow_mono (by omega) hp
  have hG8 : TermBelow 800 Γ := termBelow_mono (by omega) hG
  have ha8 : TermBelow 800 α := termBelow_mono (by omega) ha
  have hr8 : TermBelow 800 r := termBelow_mono (by omega) hr
  have hs8 : TermBelow 800 s := termBelow_mono (by omega) hs
  have hSubSB : ∀ {z : Nat} (_ : z < 820) a1 a2 a3 u, (StepBoundP a1 a2 a3).subst z u = StepBoundP (a1.subst z u) (a2.subst z u) (a3.subst z u) :=
    fun hz _ _ _ _ => stepBoundP_subst (by omega) (by omega) (by omega) (Or.inl (by omega)) _ _ _ _
  have hsr' : Prov Δ (exList [hv0, hv1, hv2]
      (.and (Valid O p (.var hv0) Γ (.var hv1) r (.var hv2)) (.and (LtO (.var hv1) α) (.and (.le s (.var hv2)) (StepBoundP p s (.var hv2)))))) := hsr
  have hfb : AllFreeBelow N (exList [hv0, hv1, hv2]
      (.and (Valid O p (.var hv0) Γ (.var hv1) r (.var hv2)) (.and (LtO (.var hv1) α) (.and (.le s (.var hv2)) (StepBoundP p s (.var hv2)))))) :=
    allFreeBelow_stepRes O hp hG ha hr hs
  refine cut hsr' (exE_list_700_head [hv0, hv1, hv2] [b, b + 1, b + 2] rfl (by decide) (by decide) (by simp; omega) (by simp)
    (allBoundIn_and (hBM700 (valid_boundIn O _ _ _ _ _ _)) (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _))
      (allBoundIn_and (allBoundIn_lt _ _ _ _) (hBM700 (stepBoundP_boundIn _ _ _)))))
    hΔ hq hfb fun hCtx => ?_)
  simp (disch := omega) only [substVars, form_subst_and, subst_le, vsub_lo O, cmpsub_lo, hSubSB, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
  have hC : CtxFreeBelow (b + 3) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
  refine withHead fun hHead => ?_
  exact k hC (fun hx => weakHead hx) (andEL hHead) (andEL (andER hHead)) (andEL (andER (andER hHead))) (andER (andER (andER hHead)))

/-- Oracle equipped with single-step leaf-reduction rules for `AllLeaf` and `LazyLeaf`. -/
structure BuchholzStepOracle extends BuchholzOracle where
  allLeaf_step : ∀ {Δ p tag x a Γ α r s n an},
    TermBelow 800 p → TermBelow 800 tag → TermBelow 800 x → TermBelow 800 a →
    TermBelow 800 Γ → TermBelow 800 α → TermBelow 800 r → TermBelow 800 s →
    TermBelow 800 n → TermBelow 800 an →
    Prov Δ (IsCNF α) → Prov Δ (NormLeP p α s) →
    Prov Δ (MemL (allF x a) Γ) → Prov Δ (FormOk nilL (allF x a)) →
    Prov Δ (AllLeaf p tag x a Γ α r s) →
    Prov Δ (WithinBoundP p s n) → Prov Δ (InstF x n a an) →
    Prov Δ (StepRes toBuchholzOracle p (consL an Γ) α r s)
  lazyLeaf_step : ∀ {Δ p tag Γ α r s},
    TermBelow 800 p → TermBelow 800 tag →
    TermBelow 800 Γ → TermBelow 800 α → TermBelow 800 r → TermBelow 800 s →
    Prov Δ (IsCNF α) → Prov Δ (NormLeP p α s) →
    Prov Δ (LazyLeaf p tag Γ α r s) →
    Prov Δ (StepRes toBuchholzOracle p Γ α r s)

/-! ## 2. `IsGround` (7-Way Ground Proof-Code Predicate) -/

/-- Ground outcome of `eval_step`: one of the 7 ground rule shapes (`pTrue`, `pOr1`, `pOr2`,
    `pAnd`, `pEx`, `pCut`, or a ground `IsAll` proof code) for sequent `(p, Γ, α, r, s)`. -/
def IsGround (O : BuchholzOracle) (p Γ α r s : Term) : Form :=
  -- 0. GTrue
  .or (.and (IsCNF α) (.and (NormLeP p α s) (MemL trueF Γ)))
  -- 1. GOr1 (hv0=A, hv1=B, hv2=d, hv3=α0)
  (.or (exList [hv0, hv1, hv2, hv3]
    (.and (IsCNF α) (.and (NormLeP p α s) (.and (MemL (orF (.var hv0) (.var hv1)) Γ)
    (.and (FormOk nilL (orF (.var hv0) (.var hv1))) (.and (AddOneLt (.var hv3) α)
          (Valid O p (.var hv2) (consL (.var hv0) Γ) (.var hv3) r s)))))))
  -- 2. GOr2 (hv0=A, hv1=B, hv2=d, hv3=α0)
  (.or (exList [hv0, hv1, hv2, hv3]
    (.and (IsCNF α) (.and (NormLeP p α s) (.and (MemL (orF (.var hv0) (.var hv1)) Γ)
    (.and (FormOk nilL (orF (.var hv0) (.var hv1))) (.and (AddOneLt (.var hv3) α)
          (Valid O p (.var hv2) (consL (.var hv1) Γ) (.var hv3) r s)))))))
  -- 3. GAnd (hv0=A, hv1=B, hv2=d1, hv3=d2, hv4=α1, hv5=α2)
  (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5]
    (.and (IsCNF α) (.and (NormLeP p α s) (.and (MemL (andF (.var hv0) (.var hv1)) Γ)
    (.and (FormOk nilL (andF (.var hv0) (.var hv1))) (.and (LtO (.var hv4) α) (.and (LtO (.var hv5) α)
    (.and (Valid O p (.var hv2) (consL (.var hv0) Γ) (.var hv4) r s)
          (Valid O p (.var hv3) (consL (.var hv1) Γ) (.var hv5) r s)))))))))
  -- 4. GEx (hv0=x, hv1=A, hv2=n, hv3=d, hv4=α0, hv5=An)
  (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5]
    (.and (IsCNF α) (.and (NormLeP p α s) (.and (MemL (exF (.var hv0) (.var hv1)) Γ)
    (.and (FormOk nilL (exF (.var hv0) (.var hv1))) (.and (WithinBoundP p s (.var hv2))
    (.and (InstF (.var hv0) (.var hv2) (.var hv1) (.var hv5)) (.and (AddOneLt (.var hv4) α)
          (Valid O p (.var hv3) (consL (.var hv5) Γ) (.var hv4) r s)))))))))
  -- 5. GCut (hv0=C, hv1=nC, hv2=d1, hv3=d2, hv4=α1, hv5=α2)
  (.or (exList [hv0, hv1, hv2, hv3, hv4, hv5]
    (.and (IsCNF α) (.and (NormLeP p α s) (.and (FormOk nilL (.var hv0)) (.and (NegF (.var hv0) (.var hv1))
    (.and (RankLt (.var hv0) r) (.and (LtO (.var hv4) α) (.and (LtO (.var hv5) α)
    (.and (Valid O p (.var hv2) (consL (.var hv0) Γ) (.var hv4) r s)
          (Valid O p (.var hv3) (consL (.var hv1) Γ) (.var hv5) r s))))))))))
  -- 6. GAll (hv0=h', hv1=y, hv2=B)
       (exList [hv0, hv1, hv2]
    (.and (Valid O p (.var hv0) Γ α r s) (.and (MemL (allF (.var hv1) (.var hv2)) Γ)
          (IsAll (.var hv0) (allF (.var hv1) (.var hv2)))))))))))

theorem isGround_boundIn (O : BuchholzOracle) (p Γ α r s : Term) : AllBoundIn 800 906 (IsGround O p Γ α r s) := by
  refine allBoundIn_or (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (memL_boundIn _ _))) ?_
  refine allBoundIn_or (exList_boundIn [hv0, hv1, hv2, hv3] (by decide)
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _))))))) ?_
  refine allBoundIn_or (exList_boundIn [hv0, hv1, hv2, hv3] (by decide)
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _))))))) ?_
  refine allBoundIn_or (exList_boundIn [hv0, hv1, hv2, hv3, hv4, hv5] (by decide)
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_and (cmpO_boundIn _ _ _)
        (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (valid_boundIn O _ _ _ _ _ _))))))))) ?_
  refine allBoundIn_or (exList_boundIn [hv0, hv1, hv2, hv3, hv4, hv5] (by decide)
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (withinBoundP_boundIn _ _ _)
        (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _))))))))) ?_
  refine allBoundIn_or (exList_boundIn [hv0, hv1, hv2, hv3, hv4, hv5] (by decide)
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (formOk_boundIn _ _)
      (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (rankLt_boundIn _ _) (allBoundIn_and (cmpO_boundIn _ _ _)
        (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (valid_boundIn O _ _ _ _ _ _)))))))))) ?_
  exact exList_boundIn [hv0, hv1, hv2] (by decide)
    (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (isAll_boundIn _ _)))

theorem isGround_subst (O : BuchholzOracle) {z : Nat} (hz : z < 800 ∨ 906 ≤ z) (p Γ α r s u : Term) :
    (IsGround O p Γ α r s).subst z u = IsGround O (p.subst z u) (Γ.subst z u) (α.subst z u) (r.subst z u) (s.subst z u) := by
  have hz900 : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
  have hEx : ∀ ys f, (∀ y ∈ ys, y ≠ z) → (exList ys f).subst z u = exList ys (f.subst z u) :=
    fun ys f hne => exList_subst_of_not_mem ys f (fun hm => hne z hm rfl)
  simp (disch := omega) only [IsGround, form_subst_or,
    hEx [hv0, hv1, hv2, hv3] _ (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl <;> omega),
    hEx [hv0, hv1, hv2, hv3, hv4, hv5] _ (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl | rfl | rfl | rfl <;> omega),
    hEx [hv0, hv1, hv2] _ (by intro y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy; rcases hy with rfl | rfl | rfl <;> omega),
    form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
    isCNF_subst hz900, normLeP_subst (by omega) (by omega) hz900, memL_subst hz900, formOk_subst hz900,
    addOneLt_subst (by omega) hz900, valid_subst O hz900, cmpO_subst hz900,
    withinBoundP_subst (by omega) (by omega) (by omega) hz900, instF_subst hz900, negF_subst hz900,
    rankLt_subst (by omega) hz900, isAll_subst hz900, Term.subst, if_neg]

private theorem exList_freeVars_sub : ∀ (ws : List Nat) {g : Form} (w : Nat),
    w ∈ (exList ws g).freeVars → w ∈ g.freeVars ∧ w ∉ ws
  | [], _, _, hw => ⟨hw, by simp⟩
  | a :: as, _, w, hw => by
    simp only [exList, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hw
    have ⟨h1, h2⟩ := exList_freeVars_sub as w hw.1
    exact ⟨h1, fun hm => by rcases List.mem_cons.mp hm with rfl | has; exact hw.2 rfl; exact h2 has⟩

private theorem allFreeBelow_exList {N : Nat} (ys : List Nat) {f : Form}
    (hf : ∀ z ∈ f.freeVars, z ∈ ys ∨ z < N) : AllFreeBelow N (exList ys f) := fun z hz => by
  have ⟨h1, h2⟩ := exList_freeVars_sub ys z hz
  exact (hf z h1).elim (fun hm => absurd hm h2) id

theorem allFreeBelow_isGround (O : BuchholzOracle) {N : Nat} {p Γ α r s : Term}
    (hp : TermBelow N p) (hG : TermBelow N Γ) (ha : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s) :
    AllFreeBelow N (IsGround O p Γ α r s) := by
  have hC : AllFreeBelow N (IsCNF α) := allFreeBelow_horn isCNFBody_valid ha
  have hN : AllFreeBelow N (NormLeP p α s) := fun z hz => by
    rcases normLeP_freeVars p α s z hz with h | h | h; exact hp z h; exact ha z h; exact hs z h
  refine allFreeBelow_or (allFreeBelow_and hC (allFreeBelow_and hN (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_trueF N) hG)))) ?_
  refine allFreeBelow_or (allFreeBelow_exList [hv0, hv1, hv2, hv3] fun z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with hc | (hn | (hm | (hok | (ha1 | hv))))
    · exact Or.inr (hC z hc)
    · exact Or.inr (hN z hn)
    · rcases (pairT_vars (orF (.var hv0) (.var hv1)) Γ z).mp (hornDerivable_freeVars memLBody_valid _ z hm) with h | h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
      · exact Or.inr (hG z h)
    · rcases (pairT_vars nilL (orF (.var hv0) (.var hv1)) z).mp (hornDerivable_freeVars formOkBody_valid _ z hok) with h | h
      · simp [Term.vars] at h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
    · rcases addOneLt_freeVars (.var hv3) α z ha1 with h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (ha z h)
    · rcases (validTuple_vars p (.var hv2) (consL (.var hv0) Γ) (.var hv3) r s z).mp (hornDerivable_freeVars (validBody_valid O) _ z hv) with h | h | h | h | h | h
      · exact Or.inr (hp z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · rcases (consL_vars (.var hv0) Γ z).mp h with h1 | h1; simp [Term.vars] at h1; subst h1; exact Or.inl (by simp); exact Or.inr (hG z h1)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hr z h)
      · exact Or.inr (hs z h)) ?_
  refine allFreeBelow_or (allFreeBelow_exList [hv0, hv1, hv2, hv3] fun z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with hc | (hn | (hm | (hok | (ha1 | hv))))
    · exact Or.inr (hC z hc)
    · exact Or.inr (hN z hn)
    · rcases (pairT_vars (orF (.var hv0) (.var hv1)) Γ z).mp (hornDerivable_freeVars memLBody_valid _ z hm) with h | h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
      · exact Or.inr (hG z h)
    · rcases (pairT_vars nilL (orF (.var hv0) (.var hv1)) z).mp (hornDerivable_freeVars formOkBody_valid _ z hok) with h | h
      · simp [Term.vars] at h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
    · rcases addOneLt_freeVars (.var hv3) α z ha1 with h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (ha z h)
    · rcases (validTuple_vars p (.var hv2) (consL (.var hv1) Γ) (.var hv3) r s z).mp (hornDerivable_freeVars (validBody_valid O) _ z hv) with h | h | h | h | h | h
      · exact Or.inr (hp z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · rcases (consL_vars (.var hv1) Γ z).mp h with h1 | h1; simp [Term.vars] at h1; subst h1; exact Or.inl (by simp); exact Or.inr (hG z h1)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hr z h)
      · exact Or.inr (hs z h)) ?_
  refine allFreeBelow_or (allFreeBelow_exList [hv0, hv1, hv2, hv3, hv4, hv5] fun z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with hc | (hn | (hm | (hok | (hl1 | (hl2 | (hva | hvb))))))
    · exact Or.inr (hC z hc)
    · exact Or.inr (hN z hn)
    · rcases (pairT_vars (andF (.var hv0) (.var hv1)) Γ z).mp (hornDerivable_freeVars memLBody_valid _ z hm) with h | h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
      · exact Or.inr (hG z h)
    · rcases (pairT_vars nilL (andF (.var hv0) (.var hv1)) z).mp (hornDerivable_freeVars formOkBody_valid _ z hok) with h | h
      · simp [Term.vars] at h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
    · rcases (pair3T_vars (.var hv4) α .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z hl1) with h | h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (ha z h)
      · simp [Term.vars] at h
    · rcases (pair3T_vars (.var hv5) α .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z hl2) with h | h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (ha z h)
      · simp [Term.vars] at h
    · rcases (validTuple_vars p (.var hv2) (consL (.var hv0) Γ) (.var hv4) r s z).mp (hornDerivable_freeVars (validBody_valid O) _ z hva) with h | h | h | h | h | h
      · exact Or.inr (hp z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · rcases (consL_vars (.var hv0) Γ z).mp h with h1 | h1; simp [Term.vars] at h1; subst h1; exact Or.inl (by simp); exact Or.inr (hG z h1)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hr z h)
      · exact Or.inr (hs z h)
    · rcases (validTuple_vars p (.var hv3) (consL (.var hv1) Γ) (.var hv5) r s z).mp (hornDerivable_freeVars (validBody_valid O) _ z hvb) with h | h | h | h | h | h
      · exact Or.inr (hp z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · rcases (consL_vars (.var hv1) Γ z).mp h with h1 | h1; simp [Term.vars] at h1; subst h1; exact Or.inl (by simp); exact Or.inr (hG z h1)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hr z h)
      · exact Or.inr (hs z h)) ?_
  refine allFreeBelow_or (allFreeBelow_exList [hv0, hv1, hv2, hv3, hv4, hv5] fun z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with hc | (hn | (hm | (hok | (hwb | (hi | (ha1 | hv))))))
    · exact Or.inr (hC z hc)
    · exact Or.inr (hN z hn)
    · rcases (pairT_vars (exF (.var hv0) (.var hv1)) Γ z).mp (hornDerivable_freeVars memLBody_valid _ z hm) with h | h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
      · exact Or.inr (hG z h)
    · rcases (pairT_vars nilL (exF (.var hv0) (.var hv1)) z).mp (hornDerivable_freeVars formOkBody_valid _ z hok) with h | h
      · simp [Term.vars] at h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
    · rcases withinBoundP_freeVars p s (.var hv2) z hwb with h | h | h
      · exact Or.inr (hp z h)
      · exact Or.inr (hs z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
    · rcases (pair4T_vars (.var hv0) (.var hv2) (.var hv1) (.var hv5) z).mp (hornDerivable_freeVars instFBody_valid _ z hi) with h | h | h | h <;>
        (simp [Term.vars] at h; subst h; exact Or.inl (by simp))
    · rcases addOneLt_freeVars (.var hv4) α z ha1 with h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (ha z h)
    · rcases (validTuple_vars p (.var hv3) (consL (.var hv5) Γ) (.var hv4) r s z).mp (hornDerivable_freeVars (validBody_valid O) _ z hv) with h | h | h | h | h | h
      · exact Or.inr (hp z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · rcases (consL_vars (.var hv5) Γ z).mp h with h1 | h1; simp [Term.vars] at h1; subst h1; exact Or.inl (by simp); exact Or.inr (hG z h1)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hr z h)
      · exact Or.inr (hs z h)) ?_
  refine allFreeBelow_or (allFreeBelow_exList [hv0, hv1, hv2, hv3, hv4, hv5] fun z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with hc | (hn | (hok | (hng | (hrk | (hl1 | (hl2 | (hva | hvb)))))))
    · exact Or.inr (hC z hc)
    · exact Or.inr (hN z hn)
    · rcases (pairT_vars nilL (.var hv0) z).mp (hornDerivable_freeVars formOkBody_valid _ z hok) with h | h
      · simp [Term.vars] at h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
    · rcases (pairT_vars (.var hv0) (.var hv1) z).mp (hornDerivable_freeVars negFBody_valid _ z hng) with h | h <;>
        (simp [Term.vars] at h; subst h; exact Or.inl (by simp))
    · rcases rankLt_freeVars (.var hv0) r z hrk with h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hr z h)
    · rcases (pair3T_vars (.var hv4) α .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z hl1) with h | h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (ha z h)
      · simp [Term.vars] at h
    · rcases (pair3T_vars (.var hv5) α .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z hl2) with h | h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (ha z h)
      · simp [Term.vars] at h
    · rcases (validTuple_vars p (.var hv2) (consL (.var hv0) Γ) (.var hv4) r s z).mp (hornDerivable_freeVars (validBody_valid O) _ z hva) with h | h | h | h | h | h
      · exact Or.inr (hp z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · rcases (consL_vars (.var hv0) Γ z).mp h with h1 | h1; simp [Term.vars] at h1; subst h1; exact Or.inl (by simp); exact Or.inr (hG z h1)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hr z h)
      · exact Or.inr (hs z h)
    · rcases (validTuple_vars p (.var hv3) (consL (.var hv1) Γ) (.var hv5) r s z).mp (hornDerivable_freeVars (validBody_valid O) _ z hvb) with h | h | h | h | h | h
      · exact Or.inr (hp z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · rcases (consL_vars (.var hv1) Γ z).mp h with h1 | h1; simp [Term.vars] at h1; subst h1; exact Or.inl (by simp); exact Or.inr (hG z h1)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hr z h)
      · exact Or.inr (hs z h)) ?_
  exact allFreeBelow_exList [hv0, hv1, hv2] fun z hz => by
    simp only [Form.and, Form.freeVars, List.mem_append] at hz
    rcases hz with hv | (hm | hia)
    · rcases (validTuple_vars p (.var hv0) Γ α r s z).mp (hornDerivable_freeVars (validBody_valid O) _ z hv) with h | h | h | h | h | h
      · exact Or.inr (hp z h)
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · exact Or.inr (hG z h)
      · exact Or.inr (ha z h)
      · exact Or.inr (hr z h)
      · exact Or.inr (hs z h)
    · rcases (pairT_vars (allF (.var hv1) (.var hv2)) Γ z).mp (hornDerivable_freeVars memLBody_valid _ z hm) with h | h
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)
      · exact Or.inr (hG z h)
    · rcases (pairT_vars (.var hv0) (allF (.var hv1) (.var hv2)) z).mp (hornDerivable_freeVars isAllBody_valid _ z hia) with h | h
      · simp [Term.vars] at h; subst h; exact Or.inl (by simp)
      · simp [tagT_vars, pairT_vars, Term.vars] at h; rcases h with rfl | rfl <;> exact Or.inl (by simp)

/-! ### 7 Constructors and 7-Branch Eliminator for `IsGround` -/

theorem isGround_true (O : BuchholzOracle) {Δ : List Form} {p Γ α r s : Term}
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL trueF Γ)) :
    Prov Δ (IsGround O p Γ α r s) :=
  orIL (andI hcnf (andI hnorm hmem))

theorem isGround_or1 (O : BuchholzOracle) {Δ : List Form} {p a b d Γ α α0 r s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα0 : TermBelow 800 α0) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (orF a b) Γ))
    (hok : Prov Δ (FormOk nilL (orF a b))) (hlt : Prov Δ (AddOneLt α0 α))
    (hprem : Prov Δ (Valid O p d (consL a Γ) α0 r s)) :
    Prov Δ (IsGround O p Γ α r s) := by
  refine orIR (orIL (exI_list_b [hv0, hv1, hv2, hv3] [a, b, d, α0] _ rfl (by decide) (by decide) (by simp [ha, hb, hd, hα0])
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)))))) ?_))
  simp (disch := omega) only [substTerms, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 ha, tb_sub_800 hb, tb_sub_800 hd, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs]
  exact andI hcnf (andI hnorm (andI hmem (andI hok (andI hlt hprem))))

theorem isGround_or2 (O : BuchholzOracle) {Δ : List Form} {p a b d Γ α α0 r s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd : TermBelow 800 d)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα0 : TermBelow 800 α0) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (orF a b) Γ))
    (hok : Prov Δ (FormOk nilL (orF a b))) (hlt : Prov Δ (AddOneLt α0 α))
    (hprem : Prov Δ (Valid O p d (consL b Γ) α0 r s)) :
    Prov Δ (IsGround O p Γ α r s) := by
  refine orIR (orIR (orIL (exI_list_b [hv0, hv1, hv2, hv3] [a, b, d, α0] _ rfl (by decide) (by decide) (by simp [ha, hb, hd, hα0])
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)))))) ?_)))
  simp (disch := omega) only [substTerms, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 ha, tb_sub_800 hb, tb_sub_800 hd, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs]
  exact andI hcnf (andI hnorm (andI hmem (andI hok (andI hlt hprem))))

theorem isGround_and (O : BuchholzOracle) {Δ : List Form} {p a b d1 d2 Γ α α1 α2 r s : Term}
    (hp : TermBelow 800 p) (ha : TermBelow 800 a) (hb : TermBelow 800 b) (hd1 : TermBelow 800 d1) (hd2 : TermBelow 800 d2)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα1 : TermBelow 800 α1) (hα2 : TermBelow 800 α2) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (andF a b) Γ))
    (hok : Prov Δ (FormOk nilL (andF a b))) (hlt1 : Prov Δ (LtO α1 α)) (hlt2 : Prov Δ (LtO α2 α))
    (hp1 : Prov Δ (Valid O p d1 (consL a Γ) α1 r s)) (hp2 : Prov Δ (Valid O p d2 (consL b Γ) α2 r s)) :
    Prov Δ (IsGround O p Γ α r s) := by
  refine orIR (orIR (orIR (orIL (exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5] [a, b, d1, d2, α1, α2] _ rfl (by decide) (by decide)
    (by simp [ha, hb, hd1, hd2, hα1, hα2])
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_and (cmpO_boundIn _ _ _)
        (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (valid_boundIn O _ _ _ _ _ _)))))))) ?_))))
  simp (disch := omega) only [substTerms, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubCmp_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 ha, tb_sub_800 hb, tb_sub_800 hd1, tb_sub_800 hd2, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hα1, tb_sub_800 hr, tb_sub_800 hs]
  exact andI hcnf (andI hnorm (andI hmem (andI hok (andI hlt1 (andI hlt2 (andI hp1 hp2))))))

theorem isGround_ex (O : BuchholzOracle) {Δ : List Form} {p x a n d Γ α α0 an r s : Term}
    (hp : TermBelow 800 p) (hx : TermBelow 800 x) (ha : TermBelow 800 a) (hn : TermBelow 800 n) (hd : TermBelow 800 d)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα0 : TermBelow 800 α0) (han : TermBelow 800 an) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hmem : Prov Δ (MemL (exF x a) Γ))
    (hok : Prov Δ (FormOk nilL (exF x a))) (hwb : Prov Δ (WithinBoundP p s n)) (hinst : Prov Δ (InstF x n a an))
    (hlt : Prov Δ (AddOneLt α0 α)) (hprem : Prov Δ (Valid O p d (consL an Γ) α0 r s)) :
    Prov Δ (IsGround O p Γ α r s) := by
  refine orIR (orIR (orIR (orIR (orIL (exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5] [x, a, n, d, α0, an] _ rfl (by decide) (by decide)
    (by simp [hx, ha, hn, hd, hα0, han])
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (memL_boundIn _ _)
      (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (withinBoundP_boundIn _ _ _)
        (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (addOneLt_boundIn _ _) (valid_boundIn O _ _ _ _ _ _)))))))) ?_)))))
  simp (disch := omega) only [substTerms, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubWb_lo, hSubInst_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hn, tb_sub_800 hd, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hα0, tb_sub_800 hr, tb_sub_800 hs]
  exact andI hcnf (andI hnorm (andI hmem (andI hok (andI hwb (andI hinst (andI hlt hprem))))))

theorem isGround_cut (O : BuchholzOracle) {Δ : List Form} {p c nc d1 d2 Γ α α1 α2 r s : Term}
    (hp : TermBelow 800 p) (hc : TermBelow 800 c) (hnc : TermBelow 800 nc) (hd1 : TermBelow 800 d1) (hd2 : TermBelow 800 d2)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hα1 : TermBelow 800 α1) (hα2 : TermBelow 800 α2) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s)) (hok : Prov Δ (FormOk nilL c))
    (hneg : Prov Δ (NegF c nc)) (hrk : Prov Δ (RankLt c r)) (hlt1 : Prov Δ (LtO α1 α)) (hlt2 : Prov Δ (LtO α2 α))
    (hp1 : Prov Δ (Valid O p d1 (consL c Γ) α1 r s)) (hp2 : Prov Δ (Valid O p d2 (consL nc Γ) α2 r s)) :
    Prov Δ (IsGround O p Γ α r s) := by
  refine orIR (orIR (orIR (orIR (orIR (orIL (exI_list_b [hv0, hv1, hv2, hv3, hv4, hv5] [c, nc, d1, d2, α1, α2] _ rfl (by decide) (by decide)
    (by simp [hc, hnc, hd1, hd2, hα1, hα2])
    (allBoundIn_and (isCNF_boundIn _) (allBoundIn_and (normLeP_boundIn _ _ _) (allBoundIn_and (formOk_boundIn _ _)
      (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (rankLt_boundIn _ _) (allBoundIn_and (cmpO_boundIn _ _ _)
        (allBoundIn_and (cmpO_boundIn _ _ _) (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (valid_boundIn O _ _ _ _ _ _))))))))) ?_))))))
  simp (disch := omega) only [substTerms, form_subst_and, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubOk_lo, hSubNeg_lo, hSubRlt_lo, hSubCmp_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 hc, tb_sub_800 hnc, tb_sub_800 hd1, tb_sub_800 hd2, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hα1, tb_sub_800 hr, tb_sub_800 hs]
  exact andI hcnf (andI hnorm (andI hok (andI hneg (andI hrk (andI hlt1 (andI hlt2 (andI hp1 hp2)))))))

theorem isGround_all (O : BuchholzOracle) {Δ : List Form} {p h' y b Γ α r s : Term}
    (hp : TermBelow 800 p) (hh' : TermBelow 800 h') (hy : TermBelow 800 y) (hb : TermBelow 800 b)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hv : Prov Δ (Valid O p h' Γ α r s)) (hmem : Prov Δ (MemL (allF y b) Γ)) (hia : Prov Δ (IsAll h' (allF y b))) :
    Prov Δ (IsGround O p Γ α r s) := by
  have hSubIA : ∀ {z : Nat} (_ : z < 900) a1 a2 u, (IsAll a1 a2).subst z u = IsAll (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => isAll_subst (Or.inl hz) _ _ _
  refine orIR (orIR (orIR (orIR (orIR (orIR (exI_list_b [hv0, hv1, hv2] [h', y, b] _ rfl (by decide) (by decide) (by simp [hh', hy, hb])
    (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (isAll_boundIn _ _))) ?_))))))
  simp (disch := omega) only [substTerms, form_subst_and, tagT_subst, Code.pairT_subst,
    hSubV_lo O, hSubMem_lo, hSubIA, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 hh', tb_sub_800 hy, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs]
  exact andI hv (andI hmem hia)

/-- Unpacked 7-branch case split on `IsGround O p Γ α r s`, allocating fresh witnesses `b..b+5`. -/
theorem isGround_cases (O : BuchholzOracle) {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 6 ≤ 700) {p Γ α r s : Term} {q : Form}
    (hp : TermBelow N p) (hG : TermBelow N Γ) (ha : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q) (hg : Prov Δ (IsGround O p Γ α r s))
    (hTrue : ∀ {Δ' : List Form}, CtxFreeBelow (b + 6) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL trueF Γ) → Prov Δ' q)
    (hOr1 : ∀ {Δ' : List Form}, CtxFreeBelow (b + 6) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (orF (.var b) (.var (b + 1))) Γ) →
      Prov Δ' (FormOk nilL (orF (.var b) (.var (b + 1)))) → Prov Δ' (AddOneLt (.var (b + 3)) α) →
      Prov Δ' (Valid O p (.var (b + 2)) (consL (.var b) Γ) (.var (b + 3)) r s) → Prov Δ' q)
    (hOr2 : ∀ {Δ' : List Form}, CtxFreeBelow (b + 6) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (orF (.var b) (.var (b + 1))) Γ) →
      Prov Δ' (FormOk nilL (orF (.var b) (.var (b + 1)))) → Prov Δ' (AddOneLt (.var (b + 3)) α) →
      Prov Δ' (Valid O p (.var (b + 2)) (consL (.var (b + 1)) Γ) (.var (b + 3)) r s) → Prov Δ' q)
    (hAnd : ∀ {Δ' : List Form}, CtxFreeBelow (b + 6) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (andF (.var b) (.var (b + 1))) Γ) →
      Prov Δ' (FormOk nilL (andF (.var b) (.var (b + 1)))) →
      Prov Δ' (LtO (.var (b + 4)) α) → Prov Δ' (LtO (.var (b + 5)) α) →
      Prov Δ' (Valid O p (.var (b + 2)) (consL (.var b) Γ) (.var (b + 4)) r s) →
      Prov Δ' (Valid O p (.var (b + 3)) (consL (.var (b + 1)) Γ) (.var (b + 5)) r s) → Prov Δ' q)
    (hEx : ∀ {Δ' : List Form}, CtxFreeBelow (b + 6) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (exF (.var b) (.var (b + 1))) Γ) →
      Prov Δ' (FormOk nilL (exF (.var b) (.var (b + 1)))) → Prov Δ' (WithinBoundP p s (.var (b + 2))) →
      Prov Δ' (InstF (.var b) (.var (b + 2)) (.var (b + 1)) (.var (b + 5))) → Prov Δ' (AddOneLt (.var (b + 4)) α) →
      Prov Δ' (Valid O p (.var (b + 3)) (consL (.var (b + 5)) Γ) (.var (b + 4)) r s) → Prov Δ' q)
    (hCut : ∀ {Δ' : List Form}, CtxFreeBelow (b + 6) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (FormOk nilL (.var b)) →
      Prov Δ' (NegF (.var b) (.var (b + 1))) → Prov Δ' (RankLt (.var b) r) →
      Prov Δ' (LtO (.var (b + 4)) α) → Prov Δ' (LtO (.var (b + 5)) α) →
      Prov Δ' (Valid O p (.var (b + 2)) (consL (.var b) Γ) (.var (b + 4)) r s) →
      Prov Δ' (Valid O p (.var (b + 3)) (consL (.var (b + 1)) Γ) (.var (b + 5)) r s) → Prov Δ' q)
    (hAll : ∀ {Δ' : List Form}, CtxFreeBelow (b + 6) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (Valid O p (.var b) Γ α r s) → Prov Δ' (MemL (allF (.var (b + 1)) (.var (b + 2))) Γ) →
      Prov Δ' (IsAll (.var b) (allF (.var (b + 1)) (.var (b + 2)))) → Prov Δ' q) :
    Prov Δ q := by
  have hp8 : TermBelow 800 p := termBelow_mono (by omega) hp
  have hG8 : TermBelow 800 Γ := termBelow_mono (by omega) hG
  have ha8 : TermBelow 800 α := termBelow_mono (by omega) ha
  have hr8 : TermBelow 800 r := termBelow_mono (by omega) hr
  have hs8 : TermBelow 800 s := termBelow_mono (by omega) hs
  have hGfb := allFreeBelow_isGround O hp hG ha hr hs
  have hSubIA : ∀ {z : Nat} (_ : z < 900) a1 a2 u, (IsAll a1 a2).subst z u = IsAll (a1.subst z u) (a2.subst z u) := fun hz _ _ _ => isAll_subst (Or.inl hz) _ _ _
  have hL : ∀ {f g : Form}, Prov Δ g → Prov (f :: Δ) g := fun hx => weakHead hx
  refine cut hg (orE7_head ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · refine withHead fun hHead => ?_
    exact hTrue (ctxFreeBelow_mono (by omega) (ctxFreeBelow_cons (allFreeBelow_or_left hGfb) hΔ)) hL
      (andEL hHead) (andEL (andER hHead)) (andER (andER hHead))
  · refine exE_list_700_head [hv0, hv1, hv2, hv3] [b, b + 1, b + 2, b + 3] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (allBoundIn_and (hBM700 (memL_boundIn _ _))
        (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _)))))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right hGfb)) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    refine withHead fun hHead => ?_
    exact hOr1 (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL
      (andEL hHead) (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
      (andEL (andER (andER (andER (andER hHead))))) (andER (andER (andER (andER (andER hHead)))))
  · refine exE_list_700_head [hv0, hv1, hv2, hv3] [b, b + 1, b + 2, b + 3] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (allBoundIn_and (hBM700 (memL_boundIn _ _))
        (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _)))))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hGfb))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    refine withHead fun hHead => ?_
    exact hOr2 (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL
      (andEL hHead) (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
      (andEL (andER (andER (andER (andER hHead))))) (andER (andER (andER (andER (andER hHead)))))
  · refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5] [b, b + 1, b + 2, b + 3, b + 4, b + 5] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (allBoundIn_and (hBM700 (memL_boundIn _ _))
        (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _))
          (allBoundIn_and (hBM700 (valid_boundIn O _ _ _ _ _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _)))))))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hGfb)))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubCmp_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    refine withHead fun hHead => ?_
    exact hAnd (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL
      (andEL hHead) (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
      (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
      (andEL (andER (andER (andER (andER (andER (andER hHead))))))) (andER (andER (andER (andER (andER (andER (andER hHead)))))))
  · refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5] [b, b + 1, b + 2, b + 3, b + 4, b + 5] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (allBoundIn_and (hBM700 (memL_boundIn _ _))
        (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (withinBoundP_boundIn _ _ _))
          (allBoundIn_and (hBM700 (instF_boundIn _ _ _ _)) (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _)))))))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hGfb))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, tagT_subst, Code.pairT_subst, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubWb_lo, hSubInst_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    refine withHead fun hHead => ?_
    exact hEx (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL
      (andEL hHead) (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
      (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
      (andEL (andER (andER (andER (andER (andER (andER hHead))))))) (andER (andER (andER (andER (andER (andER (andER hHead)))))))
  · refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5] [b, b + 1, b + 2, b + 3, b + 4, b + 5] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _))
        (allBoundIn_and (hBM700 (negF_boundIn _ _)) (allBoundIn_and (hBM700 (rankLt_boundIn _ _)) (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _))
          (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_and (hBM700 (valid_boundIn O _ _ _ _ _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _))))))))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hGfb)))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubOk_lo, hSubNeg_lo, hSubRlt_lo, hSubCmp_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    refine withHead fun hHead => ?_
    exact hCut (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL
      (andEL hHead) (andEL (andER hHead)) (andEL (andER (andER hHead))) (andEL (andER (andER (andER hHead))))
      (andEL (andER (andER (andER (andER hHead))))) (andEL (andER (andER (andER (andER (andER hHead))))))
      (andEL (andER (andER (andER (andER (andER (andER hHead))))))) (andEL (andER (andER (andER (andER (andER (andER (andER hHead))))))))
      (andER (andER (andER (andER (andER (andER (andER (andER hHead))))))))
  · refine exE_list_700_head [hv0, hv1, hv2] [b, b + 1, b + 2] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (hBM700 (valid_boundIn O _ _ _ _ _ _)) (allBoundIn_and (hBM700 (memL_boundIn _ _)) (hBM700 (isAll_boundIn _ _))))
      hΔ hq (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hGfb)))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, tagT_subst, Code.pairT_subst,
      hSubV_lo O, hSubMem_lo, hSubIA, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    refine withHead fun hHead => ?_
    exact hAll (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL
      (andEL hHead) (andEL (andER hHead)) (andER (andER hHead))

/-! ## 3. `applyAll` (Instantiating Ground `IsAll` Derivations) -/

private def aaBody (O : BuchholzOracle) (h p x a Γ α r s n an : Term) : Form :=
  .imp (Valid O p h Γ α r s)
  (.imp (IsAll h (allF x a))
  (.imp (WithinBoundP p s n)
  (.imp (InstF x n a an)
    (StepRes O p (consL an Γ) α r s))))

private theorem aaBody_boundIn (O : BuchholzOracle) (h p x a Γ α r s n an : Term) :
    AllBoundIn 800 906 (aaBody O h p x a Γ α r s n an) :=
  allBoundIn_imp (valid_boundIn O _ _ _ _ _ _) (allBoundIn_imp (isAll_boundIn _ _)
    (allBoundIn_imp (withinBoundP_boundIn _ _ _) (allBoundIn_imp (instF_boundIn _ _ _ _) (stepRes_boundIn O _ _ _ _ _))))

private theorem aaBody_subst (O : BuchholzOracle) {z : Nat} (hz : z < 800 ∨ 906 ≤ z)
    (h p x a Γ α r s n an u : Term) :
    (aaBody O h p x a Γ α r s n an).subst z u =
      aaBody O (h.subst z u) (p.subst z u) (x.subst z u) (a.subst z u) (Γ.subst z u)
        (α.subst z u) (r.subst z u) (s.subst z u) (n.subst z u) (an.subst z u) := by
  have hz900 : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
  have hz820 : z < 820 ∨ 906 ≤ z := hz.imp (by omega) id
  simp only [aaBody, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    valid_subst O hz900, isAll_subst hz900,
    withinBoundP_subst (by omega) (by omega) (by omega) hz900, instF_subst hz900,
    stepRes_subst O (by omega) (by omega) (by omega) hz820]

private theorem aaBody_freeBelow (O : BuchholzOracle) {N : Nat} {h p x a Γ α r s n an : Term}
    (hh : TermBelow N h) (hp : TermBelow N p) (hx : TermBelow N x) (ha : TermBelow N a)
    (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hn : TermBelow N n) (han : TermBelow N an) :
    AllFreeBelow N (aaBody O h p x a Γ α r s n an) :=
  allFreeBelow_imp (allFreeBelow_horn (validBody_valid O) (termBelow_validTuple hp hh hG hα hr hs))
    (allFreeBelow_imp (allFreeBelow_horn isAllBody_valid (termBelow_pairT hh (termBelow_allF hx ha)))
      (allFreeBelow_imp (fun z hz => by rcases withinBoundP_freeVars p s n z hz with h1 | h1 | h1; exact hp z h1; exact hs z h1; exact hn z h1)
        (allFreeBelow_imp (allFreeBelow_horn instFBody_valid (termBelow_pair4T hx hn ha han))
          (allFreeBelow_stepRes O hp (termBelow_consL han hG) hα hr hs))))

private theorem aa_allLeaf (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 15 Δ)
    (hVal : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 0) (.var 4) (.var 5) (.var 6) (.var 7)))
    (hWB : Prov Δ (WithinBoundP (.var 1) (.var 7) (.var 8)))
    (hInst : Prov Δ (InstF (.var 2) (.var 8) (.var 3) (.var 9)))
    (eh : Prov Δ (.eq (.var 0) (pAllLeaf (.var 10) (.var 11) (.var 12))))
    (ef : Prov Δ (.eq (allF (.var 2) (.var 3)) (allF (.var 10) (.var 11)))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) := by
  have hQ : AllFreeBelow 15 (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  refine valid_cases O.toBuchholzOracle 15 (by omega) (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx hQ hVal
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    ?_
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
  intro Δ' _ l eh2 hcnf hnorm hmem hok hleaf
  have hEqP := tag_inj (eqTrans (eqSymm (l eh)) eh2)
  have ex := eqTrans (pair_injL (tag_inj (l ef))) (pair_injL (pair_injL hEqP))
  have ea := eqTrans (pair_injR (tag_inj (l ef))) (pair_injR (pair_injL hEqP))
  have hInst' := instF_congr (tbV8 2) (tbV8 8) (tbV8 3) (tbV8 9) (tbV8 20) (tbV8 8) (tbV8 21) (tbV8 9) ex (eqRefl _) ea (eqRefl _) (l hInst)
  exact O.allLeaf_step (tbV8 1) (tbV8 22) (tbV8 20) (tbV8 21) (tbV8 4) (tbV8 5) (tbV8 6) (tbV8 7) (tbV8 8) (tbV8 9)
    hcnf hnorm hmem hok hleaf (l hWB) hInst'

private theorem aa_invAndL (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 15 Δ)
    (hIH : ∀ {Δ' : List Form} {h' Γ' α' r' : Term},
      TermBelow 700 h' → TermBelow 700 Γ' → TermBelow 700 α' → TermBelow 700 r' →
      (∀ {f}, Prov Δ f → Prov Δ' f) → Prov Δ' (.lt h' (.var 0)) →
      Prov Δ' (Valid O.toBuchholzOracle (.var 1) h' Γ' α' r' (.var 7)) →
      Prov Δ' (IsAll h' (allF (.var 2) (.var 3))) →
      Prov Δ' (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) Γ') α' r' (.var 7)))
    (hVal : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 0) (.var 4) (.var 5) (.var 6) (.var 7)))
    (eh : Prov Δ (.eq (.var 0) (pInvAndL (.var 10) (.var 11) (.var 12))))
    (hIA : Prov Δ (IsAll (.var 12) (allF (.var 2) (.var 3)))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) := by
  have hQ : AllFreeBelow 15 (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  refine valid_cases O.toBuchholzOracle 15 (by omega) (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx hQ hVal
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    ?_
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
  intro Δ' hC' l eh2 hmem hok hprem
  have ed := pair_injR (tag_inj (eqTrans (eqSymm (l eh)) eh2))
  have hIA' := isAll_congr (tbV8 12) (termBelow_allF (tbV8 2) (tbV8 3)) (tbV8 22) (termBelow_allF (tbV8 2) (tbV8 3)) ed (eqRefl _) (l hIA)
  have hLt := ltRwR (.var 22) (eqSymm eh2) (pInvAndL_lt (.var 20) (.var 21) (.var 22))
  have hRec := hIH (tbV7 22) (termBelow_consL (termBelow_andF (tbV7 20) (tbV7 21)) (tbV7 4)) (tbV7 5) (tbV7 6) l hLt hprem hIA'
  refine stepRes_elim O.toBuchholzOracle 26 (by omega) (by omega) (termBelow_var (by omega))
    (termBelow_consL (termBelow_var (by omega)) (termBelow_consL (termBelow_andF (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hC' (allFreeBelow_mono (by omega) hQ) hRec ?_
  intro Δ'' _ l2 hv' hlt hle hsb
  have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 26)
    (termBelow_consL (tbV8 9) (termBelow_consL (termBelow_andF (tbV8 20) (tbV8 21)) (tbV8 4)))
    (termBelow_consL (termBelow_andF (tbV8 20) (tbV8 21)) (termBelow_consL (tbV8 9) (tbV8 4)))
    (tbV8 27) (tbV8 6) (tbV8 28) (subL_swap (tbV8 9) (termBelow_andF (tbV8 20) (tbV8 21)) (tbV8 4)) hv'
  have hWrap := valid_invAndL O.toBuchholzOracle (tbV8 1) (tbV8 20) (tbV8 21) (tbV8 26)
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 27) (tbV8 6) (tbV8 28)
    (memL_tail (tbV8 20) (tbV8 9) (tbV8 4) (l2 hmem)) (l2 hok) hSw
  exact stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 8 (termBelow_pair3T (tbV8 20) (tbV8 21) (tbV8 26)))
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (tbV8 27) (tbV8 6) (tbV8 7) (tbV8 28) hWrap hlt hle hsb

private theorem aa_invAndR (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 15 Δ)
    (hIH : ∀ {Δ' : List Form} {h' Γ' α' r' : Term},
      TermBelow 700 h' → TermBelow 700 Γ' → TermBelow 700 α' → TermBelow 700 r' →
      (∀ {f}, Prov Δ f → Prov Δ' f) → Prov Δ' (.lt h' (.var 0)) →
      Prov Δ' (Valid O.toBuchholzOracle (.var 1) h' Γ' α' r' (.var 7)) →
      Prov Δ' (IsAll h' (allF (.var 2) (.var 3))) →
      Prov Δ' (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) Γ') α' r' (.var 7)))
    (hVal : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 0) (.var 4) (.var 5) (.var 6) (.var 7)))
    (eh : Prov Δ (.eq (.var 0) (pInvAndR (.var 10) (.var 11) (.var 12))))
    (hIA : Prov Δ (IsAll (.var 12) (allF (.var 2) (.var 3)))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) := by
  have hQ : AllFreeBelow 15 (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  refine valid_cases O.toBuchholzOracle 15 (by omega) (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx hQ hVal
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    ?_
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
  intro Δ' hC' l eh2 hmem hok hprem
  have ed := pair_injR (tag_inj (eqTrans (eqSymm (l eh)) eh2))
  have hIA' := isAll_congr (tbV8 12) (termBelow_allF (tbV8 2) (tbV8 3)) (tbV8 22) (termBelow_allF (tbV8 2) (tbV8 3)) ed (eqRefl _) (l hIA)
  have hLt := ltRwR (.var 22) (eqSymm eh2) (pInvAndR_lt (.var 20) (.var 21) (.var 22))
  have hRec := hIH (tbV7 22) (termBelow_consL (termBelow_andF (tbV7 20) (tbV7 21)) (tbV7 4)) (tbV7 5) (tbV7 6) l hLt hprem hIA'
  refine stepRes_elim O.toBuchholzOracle 26 (by omega) (by omega) (termBelow_var (by omega))
    (termBelow_consL (termBelow_var (by omega)) (termBelow_consL (termBelow_andF (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hC' (allFreeBelow_mono (by omega) hQ) hRec ?_
  intro Δ'' _ l2 hv' hlt hle hsb
  have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 26)
    (termBelow_consL (tbV8 9) (termBelow_consL (termBelow_andF (tbV8 20) (tbV8 21)) (tbV8 4)))
    (termBelow_consL (termBelow_andF (tbV8 20) (tbV8 21)) (termBelow_consL (tbV8 9) (tbV8 4)))
    (tbV8 27) (tbV8 6) (tbV8 28) (subL_swap (tbV8 9) (termBelow_andF (tbV8 20) (tbV8 21)) (tbV8 4)) hv'
  have hWrap := valid_invAndR O.toBuchholzOracle (tbV8 1) (tbV8 20) (tbV8 21) (tbV8 26)
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 27) (tbV8 6) (tbV8 28)
    (memL_tail (tbV8 21) (tbV8 9) (tbV8 4) (l2 hmem)) (l2 hok) hSw
  exact stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 9 (termBelow_pair3T (tbV8 20) (tbV8 21) (tbV8 26)))
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (tbV8 27) (tbV8 6) (tbV8 7) (tbV8 28) hWrap hlt hle hsb

private theorem aa_appAll (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 15 Δ)
    (hIH : ∀ {Δ' : List Form} {h' Γ' α' r' : Term},
      TermBelow 700 h' → TermBelow 700 Γ' → TermBelow 700 α' → TermBelow 700 r' →
      (∀ {f}, Prov Δ f → Prov Δ' f) → Prov Δ' (.lt h' (.var 0)) →
      Prov Δ' (Valid O.toBuchholzOracle (.var 1) h' Γ' α' r' (.var 7)) →
      Prov Δ' (IsAll h' (allF (.var 2) (.var 3))) →
      Prov Δ' (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) Γ') α' r' (.var 7)))
    (hVal : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 0) (.var 4) (.var 5) (.var 6) (.var 7)))
    (eh : Prov Δ (.eq (.var 0) (pAppAll (.var 10) (.var 11) (.var 12) (.var 13))))
    (hIA : Prov Δ (IsAll (.var 13) (allF (.var 2) (.var 3)))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) := by
  have hQ : AllFreeBelow 15 (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  refine valid_cases O.toBuchholzOracle 15 (by omega) (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx hQ hVal
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    ?_
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
  intro Δ' hC' l eh2 hwb hinst hmem hok hprem
  have ed := pair_injR (tag_inj (eqTrans (eqSymm (l eh)) eh2))
  have hIA' := isAll_congr (tbV8 13) (termBelow_allF (tbV8 2) (tbV8 3)) (tbV8 23) (termBelow_allF (tbV8 2) (tbV8 3)) ed (eqRefl _) (l hIA)
  have hLt := ltRwR (.var 23) (eqSymm eh2) (pAppAll_lt (.var 20) (.var 21) (.var 22) (.var 23))
  have hRec := hIH (tbV7 23) (termBelow_consL (termBelow_allF (tbV7 20) (tbV7 21)) (tbV7 4)) (tbV7 5) (tbV7 6) l hLt hprem hIA'
  refine stepRes_elim O.toBuchholzOracle 26 (by omega) (by omega) (termBelow_var (by omega))
    (termBelow_consL (termBelow_var (by omega)) (termBelow_consL (termBelow_allF (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hC' (allFreeBelow_mono (by omega) hQ) hRec ?_
  intro Δ'' _ l2 hv' hlt hle hsb
  have hSw := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 26)
    (termBelow_consL (tbV8 9) (termBelow_consL (termBelow_allF (tbV8 20) (tbV8 21)) (tbV8 4)))
    (termBelow_consL (termBelow_allF (tbV8 20) (tbV8 21)) (termBelow_consL (tbV8 9) (tbV8 4)))
    (tbV8 27) (tbV8 6) (tbV8 28) (subL_swap (tbV8 9) (termBelow_allF (tbV8 20) (tbV8 21)) (tbV8 4)) hv'
  have hWrap := valid_appAll O.toBuchholzOracle (tbV8 1) (tbV8 20) (tbV8 21) (tbV8 22) (tbV8 26) (tbV8 24)
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 27) (tbV8 6) (tbV8 28)
    (withinBoundP_mono_s (tbV8 1) (tbV8 7) (tbV8 28) (tbV8 22) hle (l2 hwb))
    (l2 hinst) (memL_tail (tbV8 24) (tbV8 9) (tbV8 4) (l2 hmem)) (l2 hok) hSw
  exact stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 10 (termBelow_pair4T (tbV8 20) (tbV8 21) (tbV8 22) (tbV8 26)))
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (tbV8 27) (tbV8 6) (tbV8 7) (tbV8 28) hWrap hlt hle hsb

private theorem aa_red (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 15 Δ)
    (hIH : ∀ {Δ' : List Form} {h' Γ' α' r' : Term},
      TermBelow 700 h' → TermBelow 700 Γ' → TermBelow 700 α' → TermBelow 700 r' →
      (∀ {f}, Prov Δ f → Prov Δ' f) → Prov Δ' (.lt h' (.var 0)) →
      Prov Δ' (Valid O.toBuchholzOracle (.var 1) h' Γ' α' r' (.var 7)) →
      Prov Δ' (IsAll h' (allF (.var 2) (.var 3))) →
      Prov Δ' (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) Γ') α' r' (.var 7)))
    (hVal : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 0) (.var 4) (.var 5) (.var 6) (.var 7)))
    (eh : Prov Δ (.eq (.var 0) (pRed (.var 10) (.var 11) (.var 12) (.var 13))))
    (hIA : Prov Δ (IsAll (.var 13) (allF (.var 2) (.var 3)))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) := by
  have hQ : AllFreeBelow 15 (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  refine valid_cases O.toBuchholzOracle 15 (by omega) (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx hQ hVal
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    ?_
    (fun _ l eh2 _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
  intro Δ' hC' l eh2 eα hcnfμ hnormμ hpos hok hneg hrk hle1 hle2 hp1 hp2
  have ed := pair_injR (tag_inj (eqTrans (eqSymm (l eh)) eh2))
  have hIA' := isAll_congr (tbV8 13) (termBelow_allF (tbV8 2) (tbV8 3)) (tbV8 24) (termBelow_allF (tbV8 2) (tbV8 3)) ed (eqRefl _) (l hIA)
  have hLt := ltRwR (.var 24) (eqSymm eh2) (pRed_lt2 (.var 20) (.var 21) (.var 23) (.var 24))
  have hRec := hIH (tbV7 24) (termBelow_consL (tbV7 22) (tbV7 4)) (tbV7 17) (tbV7 6) l hLt hp2 hIA'
  refine stepRes_elim O.toBuchholzOracle 26 (by omega) (by omega) (termBelow_var (by omega))
    (termBelow_consL (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega))))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hC' (allFreeBelow_mono (by omega) hQ) hRec ?_
  intro Δ'' _ l2 hv2' hltβ hle hsb
  have hp1' := valid_mono_s O.toBuchholzOracle (tbV8 1) (tbV8 23) (termBelow_consL (tbV8 21) (termBelow_consL (tbV8 9) (tbV8 4)))
    (tbV8 25) (tbV8 6) (tbV8 7) (tbV8 28) hle
    (valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 23) (termBelow_consL (tbV8 21) (tbV8 4))
      (termBelow_consL (tbV8 21) (termBelow_consL (tbV8 9) (tbV8 4))) (tbV8 25) (tbV8 6) (tbV8 7)
      (subL_cons_mono (tbV8 21) (tbV8 4) (termBelow_consL (tbV8 9) (tbV8 4)) (subL_cons_right (tbV8 9) (tbV8 4) (tbV8 4) (subL_refl (tbV8 4))))
      (l2 hp1))
  have hv2'' := valid_weak O.toBuchholzOracle (tbV8 1) (tbV8 26)
    (termBelow_consL (tbV8 9) (termBelow_consL (tbV8 22) (tbV8 4)))
    (termBelow_consL (tbV8 22) (termBelow_consL (tbV8 9) (tbV8 4))) (tbV8 27) (tbV8 6) (tbV8 28)
    (subL_swap (tbV8 9) (tbV8 22) (tbV8 4)) hv2'
  have hleβ' : Prov Δ'' (LeO (.var 27) (omegaPowO (.var 20))) :=
    orIL (ltO_of_ltO_of_leO (tbV8 27) (tbV8 17) (termBelow_omegaPowO (tbV8 20)) hltβ (l2 hle2))
  have hrμ := isCNF_to_raw (tbV8 20) (l2 hcnfμ)
  have hWrap := valid_red O.toBuchholzOracle (tbV8 1) (tbV8 20) (tbV8 21) (tbV8 22) (tbV8 23) (tbV8 26)
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 25) (tbV8 27) (tbV8 6) (tbV8 28)
    (l2 hcnfμ) (normLeP_mono_s (tbV8 1) (tbV8 20) (tbV8 7) (tbV8 28) hrμ hle (l2 hnormμ))
    (l2 hpos) (l2 hok) (l2 hneg) (l2 hrk) (l2 hle1) hleβ' hp1' hv2''
  have hLtC := ltO_congr (termBelow_consO (tbV8 20) (tbV8 27)) (termBelow_consO (tbV8 20) (tbV8 17))
    (termBelow_consO (tbV8 20) (tbV8 27)) (tbV8 5) (eqRefl _) (eqSymm (l2 eα))
    (ltO_cons_intro_tail (tbV8 20) (tbV8 27) (tbV8 17) hrμ hltβ)
  exact stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 11 (termBelow_pair4T (tbV8 20) (tbV8 21) (tbV8 23) (tbV8 26)))
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (termBelow_consO (tbV8 20) (tbV8 27)) (tbV8 6) (tbV8 7) (tbV8 28) hWrap hLtC hle hsb

private theorem aa_elim (O : BuchholzStepOracle) {Δ : List Form}
    (hCtx : CtxFreeBelow 15 Δ)
    (hIH : ∀ {Δ' : List Form} {h' Γ' α' r' : Term},
      TermBelow 700 h' → TermBelow 700 Γ' → TermBelow 700 α' → TermBelow 700 r' →
      (∀ {f}, Prov Δ f → Prov Δ' f) → Prov Δ' (.lt h' (.var 0)) →
      Prov Δ' (Valid O.toBuchholzOracle (.var 1) h' Γ' α' r' (.var 7)) →
      Prov Δ' (IsAll h' (allF (.var 2) (.var 3))) →
      Prov Δ' (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) Γ') α' r' (.var 7)))
    (hVal : Prov Δ (Valid O.toBuchholzOracle (.var 1) (.var 0) (.var 4) (.var 5) (.var 6) (.var 7)))
    (eh : Prov Δ (.eq (.var 0) (pElim (.var 10))))
    (hIA : Prov Δ (IsAll (.var 10) (allF (.var 2) (.var 3)))) :
    Prov Δ (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) := by
  have hQ : AllFreeBelow 15 (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
    allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
      (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
  refine valid_cases O.toBuchholzOracle 15 (by omega) (by omega) (termBelow_var (by omega)) (termBelow_var (by omega))
    (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) hCtx hQ hVal
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    (fun _ l eh2 _ _ _ _ _ _ _ _ _ _ _ => tag_contra (by omega) (eqTrans (eqSymm (l eh)) eh2))
    ?_
  intro Δ' hC' l eh2 eα hprem
  have ed := tag_inj (eqTrans (eqSymm (l eh)) eh2)
  have hIA' := isAll_congr (tbV8 10) (termBelow_allF (tbV8 2) (tbV8 3)) (tbV8 20) (termBelow_allF (tbV8 2) (tbV8 3)) ed (eqRefl _) (l hIA)
  have hLt := ltRwR (.var 20) (eqSymm eh2) (pElim_lt (.var 20))
  have hRec := hIH (tbV7 20) (tbV7 4) (tbV7 17) (termBelow_succ (tbV7 6)) l hLt hprem hIA'
  refine stepRes_elim O.toBuchholzOracle 26 (by omega) (by omega) (termBelow_var (by omega))
    (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
    (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))
    hC' (allFreeBelow_mono (by omega) hQ) hRec ?_
  intro Δ'' _ l2 hv' hlt0 hle hsb
  have hWrap := valid_elim O.toBuchholzOracle (tbV8 1) (tbV8 26) (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 27) (tbV8 6) (tbV8 28) hv'
  have hLtO := ltO_congr (termBelow_omegaPowO (tbV8 27)) (termBelow_omegaPowO (tbV8 17)) (termBelow_omegaPowO (tbV8 27)) (tbV8 5)
    (eqRefl _) (eqSymm (l2 eα)) (omegaPowO_lt_omegaPowO (tbV8 27) (tbV8 17) hlt0)
  exact stepRes_intro O.toBuchholzOracle (tbV8 1) (termBelow_tagT 12 (tbV8 26))
    (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (termBelow_omegaPowO (tbV8 27)) (tbV8 6) (tbV8 7) (tbV8 28) hWrap hLtO hle hsb

theorem applyAll_closed (O : BuchholzStepOracle) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 (.all 9
      (aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)))))))))))) := by
  let F : Form := .all 700 (.all 701 (.all 702 (.all 703 (.all 704 (.all 705 (.all 706 (.all 707 (.all 708
    (aaBody O.toBuchholzOracle (.var 0) (.var 700) (.var 701) (.var 702) (.var 703) (.var 704) (.var 705) (.var 706) (.var 707) (.var 708))))))))))
  have hBF : ValidIndBound F :=
    validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
    (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩ (validIndBound_all ⟨by omega, by omega⟩
      (validIndBound_of_boundIn (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))))))))
  have hF1 : AllFreeBelow 1 F := by
    intro z hz
    simp only [F, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases hz with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, h708⟩, h707⟩, h706⟩, h705⟩, h704⟩, h703⟩, h702⟩, h701⟩, h700⟩
    simp only [aaBody, Form.freeVars, List.mem_append] at hb
    rcases hb with hv | (hia | (hwb | (hi | hsr)))
    · rcases (validTuple_vars (.var 700) (.var 0) (.var 703) (.var 704) (.var 705) (.var 706) z).mp (hornDerivable_freeVars (validBody_valid O.toBuchholzOracle) _ z hv) with h | h | h | h | h | h <;>
        (simp [Term.vars] at h; omega)
    · rcases (pairT_vars (.var 0) (allF (.var 701) (.var 702)) z).mp (hornDerivable_freeVars isAllBody_valid _ z hia) with h | h
      · simp [Term.vars] at h; omega
      · simp [tagT_vars, pairT_vars, Term.vars] at h; omega
    · rcases withinBoundP_freeVars (.var 700) (.var 706) (.var 707) z hwb with h | h | h <;> (simp [Term.vars] at h; omega)
    · rcases (pair4T_vars (.var 701) (.var 707) (.var 702) (.var 708) z).mp (hornDerivable_freeVars instFBody_valid _ z hi) with h | h | h | h <;> (simp [Term.vars] at h; omega)
    · rcases stepRes_freeVars O.toBuchholzOracle (.var 700) (consL (.var 708) (.var 703)) (.var 704) (.var 705) (.var 706) z hsr with h | h | h | h | h
      · simp [Term.vars] at h; omega
      · simp [consL_vars, Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega
      · simp [Term.vars] at h; omega
  have hMain : Derives (.all 0 F) := by
    refine strongInd1 hBF ?_
    have hIHLow : AllFreeBelow 1 (.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))) := allFreeBelow_IH1 hF1
    have hLow : Prov [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
        (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 (.all 9
          (aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9))))))))))) := by
      have hFr : ∀ v, 1 ≤ v → FreshInCtx v [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))] :=
        fun v hv => freshInCtx_cons (allFreeBelow_not_mem hIHLow hv) (freshInCtx_nil _)
      refine allI 1 (hFr 1 (by omega)) (allI 2 (hFr 2 (by omega)) (allI 3 (hFr 3 (by omega)) (allI 4 (hFr 4 (by omega))
        (allI 5 (hFr 5 (by omega)) (allI 6 (hFr 6 (by omega)) (allI 7 (hFr 7 (by omega)) (allI 8 (hFr 8 (by omega))
          (allI 9 (hFr 9 (by omega)) (impI (impI (impI (impI ?_))))))))))))
      let Δ0 : List Form := [InstF (.var 2) (.var 8) (.var 3) (.var 9), WithinBoundP (.var 1) (.var 7) (.var 8),
        IsAll (.var 0) (allF (.var 2) (.var 3)), Valid O.toBuchholzOracle (.var 1) (.var 0) (.var 4) (.var 5) (.var 6) (.var 7),
        .all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))]
      have hCtx10 : CtxFreeBelow 10 Δ0 :=
        ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (fun z hz => by rcases withinBoundP_freeVars (.var 1) (.var 7) (.var 8) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (ctxFreeBelow_cons (allFreeBelow_horn isAllBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_allF (termBelow_var (by omega)) (termBelow_var (by omega)))))
        (ctxFreeBelow_cons (allFreeBelow_horn (validBody_valid O.toBuchholzOracle) (termBelow_validTuple (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_mono (by omega) hIHLow) (ctxFreeBelow_nil 10)))))
      have hQ10 : AllFreeBelow 10 (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
        allFreeBelow_stepRes O.toBuchholzOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
          (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
      have hUseIH : ∀ {Δ' : List Form} {h' Γ' α' r' : Term},
          TermBelow 700 h' → TermBelow 700 Γ' → TermBelow 700 α' → TermBelow 700 r' →
          (∀ {f}, Prov Δ0 f → Prov Δ' f) → Prov Δ' (.lt h' (.var 0)) →
          Prov Δ' (Valid O.toBuchholzOracle (.var 1) h' Γ' α' r' (.var 7)) →
          Prov Δ' (IsAll h' (allF (.var 2) (.var 3))) →
          Prov Δ' (StepRes O.toBuchholzOracle (.var 1) (consL (.var 9) Γ') α' r' (.var 7)) :=
        fun {Δ' h' Γ' α' r'} hh' hG' hα' hr' l hlt hv' hia' => by
          have hAllNe : ∀ {y z : Nat} {f : Form} {u : Term}, y ≠ z → (Form.all y f).subst z u = .all y (f.subst z u) := fun hne => by simp [Form.subst, hne]
          have hSubAA : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 u,
              (aaBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8 a9).subst z u =
                aaBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u)
                  (a5.subst z u) (a6.subst z u) (a7.subst z u) (a8.subst z u) (a9.subst z u) :=
            fun hz _ _ _ _ _ _ _ _ _ _ _ => aaBody_subst O.toBuchholzOracle (Or.inl hz) _ _ _ _ _ _ _ _ _ _ _
          have hInst := useIH1 hBF (allFreeBelow_mono (by omega) hF1) (l (weakHead (weakHead (weakHead (weakHead assumeHead))))) hh' hlt
          simp (disch := omega) only [F, hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at hInst
          have e0 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 701) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))))))))
            (termBelow_var (by omega))) hInst
          simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh'] at e0
          have e1 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 702) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _)))))))))
            (termBelow_var (by omega))) e0
          simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh'] at e1
          have e2 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 703) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))))))
            (termBelow_var (by omega))) e1
          simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh'] at e2
          have e3 := allE 703 Γ' _ (safe_of_boundIn_below (lo := 704) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _)))))))
            (termBelow_mono (by omega) hG')) e2
          simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh'] at e3
          have e4 := allE 704 α' _ (safe_of_boundIn_below (lo := 705) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))))
            (termBelow_mono (by omega) hα')) e3
          simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh', tb_sub_700 hG'] at e4
          have e5 := allE 705 r' _ (safe_of_boundIn_below (lo := 706) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _)))))
            (termBelow_mono (by omega) hr')) e4
          simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh', tb_sub_700 hG', tb_sub_700 hα'] at e5
          have e6 := allE 706 (.var 7) _ (safe_of_boundIn_below (lo := 707) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
              (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))
            (termBelow_var (by omega))) e5
          simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh', tb_sub_700 hG', tb_sub_700 hα', tb_sub_700 hr'] at e6
          have e7 := allE 707 (.var 8) _ (safe_of_boundIn_below (lo := 708) (hi := 906)
            (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _)))
            (termBelow_var (by omega))) e6
          simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh', tb_sub_700 hG', tb_sub_700 hα', tb_sub_700 hr'] at e7
          have e8 := allE 708 (.var 9) _ (safe_of_boundIn_below (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _) (tbV8 9)) e7
          simp (disch := omega) only [hSubAA, Term.subst, ↓reduceIte, if_neg, tb_sub_700 hh', tb_sub_700 hG', tb_sub_700 hα', tb_sub_700 hr'] at e8
          exact impE (impE (impE (impE e8 hv') hia') (l (weakHead assumeHead))) (l assumeHead)
      refine isAll_cases (Δ := Δ0) 10 (by omega) (by omega) (termBelow_var (by omega))
        (termBelow_allF (termBelow_var (by omega)) (termBelow_var (by omega))) hCtx10 hQ10 (weakHead (weakHead assumeHead)) ?_ ?_ ?_ ?_ ?_ ?_
      · intro _ hC l eh ef
        exact aa_allLeaf O hC (l (weakHead (weakHead (weakHead assumeHead)))) (l (weakHead assumeHead)) (l assumeHead) eh ef
      · intro _ hC l eh hia
        exact aa_invAndL O hC (fun hh' hG' hα' hr' l2 => hUseIH hh' hG' hα' hr' (fun hx => l2 (l hx)))
          (l (weakHead (weakHead (weakHead assumeHead)))) eh hia
      · intro _ hC l eh hia
        exact aa_invAndR O hC (fun hh' hG' hα' hr' l2 => hUseIH hh' hG' hα' hr' (fun hx => l2 (l hx)))
          (l (weakHead (weakHead (weakHead assumeHead)))) eh hia
      · intro _ hC l eh _ hia
        exact aa_appAll O hC (fun hh' hG' hα' hr' l2 => hUseIH hh' hG' hα' hr' (fun hx => l2 (l hx)))
          (l (weakHead (weakHead (weakHead assumeHead)))) eh hia
      · intro _ hC l eh hia
        exact aa_red O hC (fun hh' hG' hα' hr' l2 => hUseIH hh' hG' hα' hr' (fun hx => l2 (l hx)))
          (l (weakHead (weakHead (weakHead assumeHead)))) eh hia
      · intro _ hC l eh hia
        exact aa_elim O hC (fun hh' hG' hα' hr' l2 => hUseIH hh' hG' hα' hr' (fun hx => l2 (l hx)))
          (l (weakHead (weakHead (weakHead assumeHead)))) eh hia
    have hFr : ∀ v, 1 ≤ v → FreshInCtx v [.all 790 (.imp (.lt (.var 790) (.var 0)) (F.subst 0 (.var 790)))] :=
      fun v hv => freshInCtx_cons (allFreeBelow_not_mem hIHLow hv) (freshInCtx_nil _)
    have hAllNe : ∀ {y z : Nat} {f : Form} {u : Term}, y ≠ z → (Form.all y f).subst z u = .all y (f.subst z u) := fun hne => by simp [Form.subst, hne]
    have hSubAA : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 u,
        (aaBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8 a9).subst z u =
          aaBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u)
            (a5.subst z u) (a6.subst z u) (a7.subst z u) (a8.subst z u) (a9.subst z u) :=
      fun hz _ _ _ _ _ _ _ _ _ _ _ => aaBody_subst O.toBuchholzOracle (Or.inl hz) _ _ _ _ _ _ _ _ _ _ _
    refine allI 700 (hFr 700 (by omega)) (allI 701 (hFr 701 (by omega)) (allI 702 (hFr 702 (by omega))
      (allI 703 (hFr 703 (by omega)) (allI 704 (hFr 704 (by omega)) (allI 705 (hFr 705 (by omega))
      (allI 706 (hFr 706 (by omega)) (allI 707 (hFr 707 (by omega)) (allI 708 (hFr 708 (by omega)) ?_))))))))
    have hSafeMid : ∀ {k w : Nat} {f : Form}, 700 ≤ w → w < 800 → (∀ z ∈ boundVars f, z < 10 ∨ 800 ≤ z) → SafeSubst k (.var w) f :=
      fun {_ w _} hw1 hw2 hbf => safe_of_not_bound fun z hz hm => by simp [Term.vars] at hm; rcases hbf z hz with h | h <;> omega
    have hBAll : ∀ {x : Nat} {f : Form}, x < 10 → (∀ z ∈ boundVars f, z < 10 ∨ 800 ≤ z) → (∀ z ∈ boundVars (.all x f), z < 10 ∨ 800 ≤ z) :=
      fun hx hf z hz => by rcases List.mem_cons.mp hz with rfl | hm; exact Or.inl hx; exact hf z hm
    have hBAA : ∀ a0 a1 a2 a3 a4 a5 a6 a7 a8 a9, ∀ z ∈ boundVars (aaBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8 a9), z < 10 ∨ 800 ≤ z :=
      fun _ _ _ _ _ _ _ _ _ _ z hz => Or.inr (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _ z hz).1
    have s1 := allE 1 (.var 700) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAA _ _ _ _ _ _ _ _ _ _)))))))))) hLow
    simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at s1
    have s2 := allE 2 (.var 701) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAA _ _ _ _ _ _ _ _ _ _))))))))) s1
    simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at s2
    have s3 := allE 3 (.var 702) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAA _ _ _ _ _ _ _ _ _ _)))))))) s2
    simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at s3
    have s4 := allE 4 (.var 703) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAA _ _ _ _ _ _ _ _ _ _))))))) s3
    simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at s4
    have s5 := allE 5 (.var 704) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAA _ _ _ _ _ _ _ _ _ _)))))) s4
    simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at s5
    have s6 := allE 6 (.var 705) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAll (by omega) (hBAA _ _ _ _ _ _ _ _ _ _))))) s5
    simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at s6
    have s7 := allE 7 (.var 706) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAll (by omega) (hBAA _ _ _ _ _ _ _ _ _ _)))) s6
    simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at s7
    have s8 := allE 8 (.var 707) _ (hSafeMid (by omega) (by omega)
      (hBAll (by omega) (hBAA _ _ _ _ _ _ _ _ _ _))) s7
    simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at s8
    have s9 := allE 9 (.var 708) _ (safe_of_boundIn_below (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _) (tbV8 708)) s8
    simp (disch := omega) only [hSubAA, Term.subst, ↓reduceIte, if_neg] at s9
    exact s9
  have hAllNe : ∀ {y z : Nat} {f : Form} {u : Term}, y ≠ z → (Form.all y f).subst z u = .all y (f.subst z u) := fun hne => by simp [Form.subst, hne]
  have hSubAA : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 u,
      (aaBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8 a9).subst z u =
        aaBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u)
          (a5.subst z u) (a6.subst z u) (a7.subst z u) (a8.subst z u) (a9.subst z u) :=
    fun hz _ _ _ _ _ _ _ _ _ _ _ => aaBody_subst O.toBuchholzOracle (Or.inl hz) _ _ _ _ _ _ _ _ _ _ _
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _)
    (allI 4 (freshInCtx_nil _) (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) (allI 7 (freshInCtx_nil _)
    (allI 8 (freshInCtx_nil _) (allI 9 (freshInCtx_nil _) ?_)))))))))
  have r0 := allE_self 0 _ (ofDerives (Γ := []) hMain)
  have r1 := allE 700 (.var 1) _ (safe_of_boundIn_below (lo := 701) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))))))))
    (termBelow_var (by omega))) r0
  simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at r1
  have r2 := allE 701 (.var 2) _ (safe_of_boundIn_below (lo := 702) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _)))))))))
    (termBelow_var (by omega))) r1
  simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at r2
  have r3 := allE 702 (.var 3) _ (safe_of_boundIn_below (lo := 703) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))))))
    (termBelow_var (by omega))) r2
  simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at r3
  have r4 := allE 703 (.var 4) _ (safe_of_boundIn_below (lo := 704) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _)))))))
    (termBelow_var (by omega))) r3
  simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at r4
  have r5 := allE 704 (.var 5) _ (safe_of_boundIn_below (lo := 705) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))))
    (termBelow_var (by omega))) r4
  simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at r5
  have r6 := allE 705 (.var 6) _ (safe_of_boundIn_below (lo := 706) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _)))))
    (termBelow_var (by omega))) r5
  simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at r6
  have r7 := allE 706 (.var 7) _ (safe_of_boundIn_below (lo := 707) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _))))
    (termBelow_var (by omega))) r6
  simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at r7
  have r8 := allE 707 (.var 8) _ (safe_of_boundIn_below (lo := 708) (hi := 906)
    (allBoundIn_all (by omega) (by omega) (allBoundIn_mono (by omega) (by omega) (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _)))
    (termBelow_var (by omega))) r7
  simp (disch := omega) only [hAllNe, hSubAA, Term.subst, ↓reduceIte, if_neg] at r8
  have r9 := allE 708 (.var 9) _ (safe_of_boundIn_below (aaBody_boundIn O.toBuchholzOracle _ _ _ _ _ _ _ _ _ _) (tbV8 9)) r8
  simp (disch := omega) only [hSubAA, Term.subst, ↓reduceIte, if_neg] at r9
  exact r9

theorem applyAll (O : BuchholzStepOracle) {Δ : List Form} {h p x a Γ α r s n an : Term}
    (hh : TermBelow 800 h) (hp : TermBelow 800 p) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hn : TermBelow 800 n) (han : TermBelow 800 an)
    (hv : Prov Δ (Valid O.toBuchholzOracle p h Γ α r s))
    (hia : Prov Δ (IsAll h (allF x a)))
    (hwb : Prov Δ (WithinBoundP p s n))
    (hinst : Prov Δ (InstF x n a an)) :
    Prov Δ (StepRes O.toBuchholzOracle p (consL an Γ) α r s) := by
  have hB' : ∀ {lo : Nat} {f : Form} {v : Nat} {t : Term}, AllBoundIn lo 906 f → AllBoundIn lo 906 (f.subst v t) :=
    fun hb z hz => by rw [boundVars_subst] at hz; exact hb z hz
  have hSafeHi : ∀ {f : Form} {v w : Nat}, AllBoundIn 0 906 f → 906 ≤ w → SafeSubst v (.var w) f :=
    fun hf hw => safe_of_not_bound fun z hz hm => by simp [Term.vars] at hm; subst hm; have := hf z hz; omega
  have hSt : ∀ {v : Nat} {u : Term} {q : Form}, AllBoundIn 800 906 q → TermBelow 800 u → Derives q → Derives (q.subst v u) :=
    fun {v u q} hq hu hd => Derives.mp (Derives.allElim v u q (safe_of_boundIn_below hq hu)) (Derives.gen v hd)
  have hb := aaBody_boundIn O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)
  have hb0 : AllBoundIn 0 906 _ := allBoundIn_mono (by omega) (by omega) hb
  have a0 : Derives (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 ((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906))))))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 0 (.var 906) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) hb0))))))))) (by omega))) (applyAll_closed O)
  have a1 : Derives (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 (((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906)).subst 1 (.var 907)))))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 1 (.var 907) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' hb0))))))))) (by omega))) a0
  have a2 : Derives (.all 3 (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 ((((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908))))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 2 (.var 908) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB' (hB' hb0))))))))) (by omega))) a1
  have a3 : Derives (.all 4 (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 (((((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 3 (.var 909) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' hb0))))))))) (by omega))) a2
  have a4 : Derives (.all 5 (.all 6 (.all 7 (.all 8 (.all 9 ((((((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910))))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 4 (.var 910) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' (hB' hb0))))))))) (by omega))) a3
  have a5 : Derives (.all 6 (.all 7 (.all 8 (.all 9 (((((((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 5 (.var 911) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' (hB' (hB' hb0))))))))) (by omega))) a4
  have a6 : Derives (.all 7 (.all 8 (.all 9 ((((((((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 6 (.var 912))))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 6 (.var 912) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (hB' (hB' (hB' (hB' (hB' (hB' hb0))))))))) (by omega))) a5
  have a7 : Derives (.all 8 (.all 9 (((((((((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 6 (.var 912)).subst 7 (.var 913)))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 7 (.var 913) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb0))))))))) (by omega))) a6
  have a8 : Derives (.all 9 ((((((((((aaBody O.toBuchholzOracle (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9)).subst 0 (.var 906)).subst 1 (.var 907)).subst 2 (.var 908)).subst 3 (.var 909)).subst 4 (.var 910)).subst 5 (.var 911)).subst 6 (.var 912)).subst 7 (.var 913)).subst 8 (.var 914))) := by
    simpa [Form.subst] using Derives.mp (Derives.allElim 8 (.var 914) _ (hSafeHi
      (allBoundIn_all (by omega) (by omega) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb0))))))))) (by omega))) a7
  have a9 := Derives.mp (Derives.allElim 9 (.var 915) _ (hSafeHi
    (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb0))))))))) (by omega))) a8
  have h10 : Prov Δ _ := ofDerives
    (hSt (v := 915) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))))))))))) han
    (hSt (v := 914) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))))))))))) hn
    (hSt (v := 913) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))))))))) hs
    (hSt (v := 912) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))))))))) hr
    (hSt (v := 911) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))))))) hα
    (hSt (v := 910) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))))))) hG
    (hSt (v := 909) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))))) ha
    (hSt (v := 908) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))))) hx
    (hSt (v := 907) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb))))))))))) hp
    (hSt (v := 906) (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' (hB' hb)))))))))) hh a9))))))))))
  have hSubLo : ∀ {z : Nat} (_ : z < 800) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 u,
      (aaBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8 a9).subst z u =
        aaBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u)
          (a5.subst z u) (a6.subst z u) (a7.subst z u) (a8.subst z u) (a9.subst z u) :=
    fun hz _ _ _ _ _ _ _ _ _ _ _ => aaBody_subst O.toBuchholzOracle (Or.inl hz) _ _ _ _ _ _ _ _ _ _ _
  have hSubHi : ∀ {z : Nat} (_ : 906 ≤ z) a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 u,
      (aaBody O.toBuchholzOracle a0 a1 a2 a3 a4 a5 a6 a7 a8 a9).subst z u =
        aaBody O.toBuchholzOracle (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u)
          (a5.subst z u) (a6.subst z u) (a7.subst z u) (a8.subst z u) (a9.subst z u) :=
    fun hz _ _ _ _ _ _ _ _ _ _ _ => aaBody_subst O.toBuchholzOracle (Or.inr hz) _ _ _ _ _ _ _ _ _ _ _
  simp (disch := omega) only [hSubLo, hSubHi, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hh, tb_sub_800 hp, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs, tb_sub_800 hn] at h10
  exact impE (impE (impE (impE h10 hv) hia) hwb) hinst

end PAKit.Buchholz

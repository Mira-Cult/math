import PAKit.ObjectConOracle
import PAKit.BuchholzEval1

/-!
# Buchholz Oracle Step Embedding, Part 1 (`ObjectConEmbed1`)

Exports inside `PAKit.Buchholz` (zero custom axioms):
1. Ordinal / `NormLeP` / linear-arithmetic helpers (`repeatOmegaO_zero_lt_omegaO`,
   `normLeP_repeatOmegaO_zero`, `normLeP_repeatOmegaO_zero_of_pair`,
   `normLeP_repeatOmegaO_one_of_addOne`, etc.).
2. `paOracle_lazyId_step`: single-step reduction of `paLazyId` (all 6 closed NNF formula cases).
3. The 5 `AllLeaf` single-step reductions (`paOracle_allId_step`, `paOracle_allGen_step`,
   `paOracle_allDist_step`, `paOracle_allVac_step`, `paOracle_allInd_step`), combined into
   headline export **`paOracle_allLeaf_step`**.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

/-! ## 1. Ordinal, `NormLeP`, and Linear-Arithmetic Helpers -/

private theorem mem_freeVars_or (a b : Form) {z : Nat} :
    z ∈ (Form.or a b).freeVars ↔ z ∈ a.freeVars ∨ z ∈ b.freeVars := by
  simp [Form.or, Form.freeVars]

private theorem exList_freeVars_sub : ∀ (ys : List Nat) (p : Form) (z : Nat),
    z ∈ (exList ys p).freeVars → z ∈ p.freeVars ∧ z ∉ ys
  | [], _, _, hz => ⟨hz, by simp⟩
  | y :: ys, p, z, hz => by
    simp only [exList, Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hz
    rcases exList_freeVars_sub ys p z hz.1 with ⟨hp, hnot⟩
    exact ⟨hp, by simp [hz.2, hnot]⟩

private theorem ov_ge {y : Nat} {ls : List Nat} (hls : ∀ w ∈ ls, 860 ≤ w ∧ w < 870) (hy : y ∈ ls) :
    860 ≤ y ∧ y < 870 := hls y hy

private theorem hv_ge {y : Nat} {ls : List Nat} (hls : ∀ w ∈ ls, 800 ≤ w ∧ w < 820) (hy : y ∈ ls) :
    800 ≤ y ∧ y < 820 := hls y hy

private theorem ltOfLtLe {Δ : List Form} {a b c : Term} (h1 : Prov Δ (.lt a b)) (h2 : Prov Δ (.le b c)) :
    Prov Δ (.lt a c) :=
  ltOfSuccLe (leTransCtx (succLeOfLt h1) h2)

private theorem ltOfLeLt {Δ : List Form} {a b c : Term} (h1 : Prov Δ (.le a b)) (h2 : Prov Δ (.lt b c)) :
    Prov Δ (.lt a c) :=
  ltOfSuccLe (leTransCtx (succLtSucc h1) (succLeOfLt h2))

private theorem allFreeBelow_ex_repeatOmegaO_zero {N : Nat} {k : Term} (hk : TermBelow N k) :
    AllFreeBelow N (.ex hv0 (RepeatOmegaO zeroO k (.var hv0))) :=
  allFreeBelow_ex fun z hz => by
    have h := (pair3T_vars zeroO k (.var hv0) z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z hz)
    simp only [Term.vars, List.not_mem_nil, false_or, List.mem_singleton] at h
    rcases h with hk' | rfl; exact Or.inr (hk z hk'); exact Or.inl rfl

private theorem withCtx {Δ : List Form} {q : Form} (N : Nat) (h : CtxFreeBelow N Δ)
    (f : CtxFreeBelow N Δ → Prov Δ q) : Prov Δ q := f h

private theorem addOneLt_rep0 {Δ : List Form} {k1 a1 k2 a2 : Term}
    (hk1 : TermBelow 800 k1) (ha1 : TermBelow 800 a1) (hk2 : TermBelow 800 k2) (ha2 : TermBelow 800 a2)
    (h1 : Prov Δ (RepeatOmegaO zeroO k1 a1)) (h2 : Prov Δ (RepeatOmegaO zeroO k2 a2)) (hlt : Prov Δ (.lt (.succ k1) k2)) :
    Prov Δ (AddOneLt a1 a2) :=
  repeatOmegaO_zero_addOneLt hk1 hk2 ha1 ha2 hlt h1 h2

private theorem repeatOmegaO_zero_lt {Δ : List Form} {k1 k2 a1 a2 : Term}
    (hk1 : TermBelow 800 k1) (hk2 : TermBelow 800 k2) (ha1 : TermBelow 800 a1) (ha2 : TermBelow 800 a2)
    (h1 : Prov Δ (RepeatOmegaO zeroO k1 a1)) (h2 : Prov Δ (RepeatOmegaO zeroO k2 a2)) (hlt : Prov Δ (.lt k1 k2)) :
    Prov Δ (LtO a1 a2) :=
  repeatOmegaO_lt_of_lt (termBelow_zeroO 800) hk1 hk2 ha1 ha2 isRawE0_zero hlt h1 h2

theorem repeatOmegaO_zero_lt_omegaO {Δ : List Form} {k g : Term}
    (hk : TermBelow 800 k) (hg : TermBelow 800 g)
    (hrep : Prov Δ (RepeatOmegaO zeroO k g)) : Prov Δ (LtO g omegaO) := by
  have hClosed : Derives (.all 0 (.all 1 (.imp (RepeatOmegaO zeroO (.var 0) (.var 1)) (LtO (.var 1) omegaO)))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (impI ?_))
    have hCtx2 : CtxFreeBelow 2 [RepeatOmegaO zeroO (.var 0) (.var 1)] :=
      ctxFreeBelow_cons (allFreeBelow_horn repeatOmegaBody_valid
        (termBelow_pair3T (termBelow_zeroO 2) (termBelow_var (by omega)) (termBelow_var (by omega)))) (ctxFreeBelow_nil 2)
    have hG2 : AllFreeBelow 2 (LtO (.var 1) omegaO) :=
      allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_omegaO 2) (termBelow_zero 2))
    refine repeatOmegaO_cases 10 11 12 (termBelow_zeroO 800) (tbV8 0) (tbV8 1) ⟨by omega, by omega, by omega⟩
      (fun y hy => ctxFreeBelow_fresh hCtx2 (by omega)) (allFreeBelow_mono (by omega) hG2)
      ⟨ctxFreeBelow_fresh hCtx2 (by omega), ctxFreeBelow_fresh hCtx2 (by omega), ctxFreeBelow_fresh hCtx2 (by omega)⟩
      ⟨allFreeBelow_not_mem hG2 (by omega), allFreeBelow_not_mem hG2 (by omega), allFreeBelow_not_mem hG2 (by omega)⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      assumeHead ?_ ?_
    · exact cmpO_congr (termBelow_zeroO 800) (termBelow_omegaO 800) (termBelow_zero 800)
        (tbV8 1) (termBelow_omegaO 800) (termBelow_zero 800)
        (eqSymm (andER assumeHead)) (eqRefl _) (eqRefl _)
        (cmpO_zero_cons (termBelow_oneO 800) (termBelow_zeroO 800))
    · exact cmpO_congr (termBelow_consO (termBelow_zeroO 800) (tbV8 12)) (termBelow_omegaO 800) (termBelow_zero 800)
        (tbV8 1) (termBelow_omegaO 800) (termBelow_zero 800)
        (eqSymm (andEL (andER assumeHead))) (eqRefl _) (eqRefl _)
        (ltO_cons_intro_head (termBelow_zeroO 800) (tbV8 12) (termBelow_oneO 800) (termBelow_zeroO 800)
          (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800)))
  have hi := inst01 (Γ := Δ) hClosed (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (cmpO_boundIn _ _ _)) hk hg
  simp (disch := first | omega | (left; omega) | (right; omega)) only [Form.subst, repeatOmegaO_subst, cmpO_subst, consO_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hk] at hi
  exact impE hi hrep

theorem normLeP_repeatOmegaO_zero_of_pair {Δ : List Form} {p ctx cap m α s : Term}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap)
    (hm : TermBelow 800 m) (hα : TermBelow 800 α) (hs : TermBelow 800 s)
    (hep : Prov Δ (.eq p (pairT ctx cap)))
    (hrep : Prov Δ (RepeatOmegaO zeroO m α))
    (hle : Prov Δ (.le m (.add s (.add cap (.num 4))))) :
    Prov Δ (NormLeP p α s) := by
  have hn : Prov Δ (NormLeP (pairT ctx cap) α s) :=
    normLeP_intro hctx hcap hα hs
      (repeatOmegaO_zero_normLe hm hα (termBelow_add hs (termBelow_add hcap (termBelow_num 800 4))) hrep hle)
  have hClosed : Derives (.all 0 (.all 1 (.all 2 (.all 3 (.imp (.eq (.var 0) (.var 1))
      (.imp (NormLeP (.var 1) (.var 2) (.var 3)) (NormLeP (.var 0) (.var 2) (.var 3)))))))) := by
    refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (impI (impI ?_)))))
    suffices h : Prov _ ((NormLeP (.var 0) (.var 2) (.var 3)).subst 0 (.var 0)) by
      simpa (disch := first | omega | (left; omega)) only [normLeP_subst, Term.subst, ↓reduceIte, if_neg] using h
    refine eqSubstCtx 0 (.var 1) (.var 0) (NormLeP (.var 0) (.var 2) (.var 3))
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 1))
      (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 0)) (eqSymm (weakHead assumeHead)) ?_
    simp (disch := first | omega | (left; omega)) only [normLeP_subst, Term.subst, ↓reduceIte, if_neg]
    exact assumeHead
  have hi := inst0123 (Γ := Δ) hClosed
    (allBoundIn_imp (allBoundIn_eq _ _ _ _) (allBoundIn_imp (normLeP_boundIn _ _ _) (normLeP_boundIn _ _ _)))
    hp (termBelow_pairT hctx hcap) hα hs
  simp (disch := first | omega | (left; omega) | (right; omega)) only [Form.subst, normLeP_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 (termBelow_pairT hctx hcap), tb_sub_800 hα] at hi
  exact impE (impE hi hep) hn

theorem normLeP_repeatOmegaO_zero {Δ : List Form} {p m1 a1 m2 a2 s : Term}
    (hp : TermBelow 800 p) (hm1 : TermBelow 800 m1) (ha1 : TermBelow 800 a1)
    (hm2 : TermBelow 800 m2) (ha2 : TermBelow 800 a2) (hs : TermBelow 800 s)
    (hnorm : Prov Δ (NormLeP p a1 s))
    (hr1 : Prov Δ (RepeatOmegaO zeroO m1 a1)) (hr2 : Prov Δ (RepeatOmegaO zeroO m2 a2))
    (hle : Prov Δ (.le m2 m1)) : Prov Δ (NormLeP p a2 s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5]
      (.imp (NormLeP (.var 0) (.var 2) (.var 5))
      (.imp (RepeatOmegaO zeroO (.var 1) (.var 2))
      (.imp (RepeatOmegaO zeroO (.var 3) (.var 4))
      (.imp (.le (.var 3) (.var 1)) (NormLeP (.var 0) (.var 4) (.var 5))))))) := by
    refine allList_allI_nil _ _ (impI (impI (impI (impI ?_))))
    have hCtx6 : CtxFreeBelow 6 [.le (.var 3) (.var 1), RepeatOmegaO zeroO (.var 3) (.var 4),
        RepeatOmegaO zeroO (.var 1) (.var 2), NormLeP (.var 0) (.var 2) (.var 5)] :=
      ctxFreeBelow_cons (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega)))
        (ctxFreeBelow_cons (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_zeroO 6) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_zeroO 6) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 2) (.var 5) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 6))))
    have hG6 : AllFreeBelow 6 (NormLeP (.var 0) (.var 4) (.var 5)) := fun z hz => by
      rcases normLeP_freeVars (.var 0) (.var 4) (.var 5) z hz with h | h | h <;> simp [Term.vars] at h <;> omega
    refine exE2_low fb0 fb1 10 11 (weakHead (weakHead (weakHead assumeHead)))
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _))
      (ctxFreeBelow_mono (N := 10) (by omega) hCtx6) (allFreeBelow_mono (by omega) hG6)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 2) (.var 5) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp (disch := omega) only [form_subst_and, Form.subst, Code.pairT_subst,
      normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)),
      ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    refine useH (repeatOmegaO_normLe_inv (termBelow_zeroO 800) (tbV8 1) (tbV8 2)
      (termBelow_add (tbV8 5) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
      (weakHead (weakHead (weakHead assumeHead))) (andER assumeHead)) fun hm1Le => ?_
    exact normLeP_repeatOmegaO_zero_of_pair (tbV8 0) (tbV8 10) (tbV8 11) (tbV8 3) (tbV8 4) (tbV8 5)
      (andEL assumeHead) (weakHead (weakHead assumeHead)) (leTransCtx (weakHead assumeHead) hm1Le)
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5] [906, 907, 908, 909, 910, 911]
    [p, m1, a1, m2, a2, s] hClosed rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp [hp, hm1, ha1, hm2, ha2, hs])
    (allBoundIn_imp (normLeP_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (allBoundIn_lt _ _ _ _) (normLeP_boundIn _ _ _)))))
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms,
    Form.subst, subst_le, normLeP_subst, repeatOmegaO_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hm1, tb_sub_800 ha1, tb_sub_800 hm2, tb_sub_800 ha2] at hi
  exact impE (impE (impE (impE hi hnorm) hr1) hr2) hle

theorem repeatOmegaO_one_addOne_runLe_inv_closed :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (RepeatOmegaO oneO (.var 0) (.var 1))
      (.imp (AddO (.var 1) oneO (.var 2))
      (.imp (RunLeO oneO (.var 2) (.var 3)) (.le (.var 0) (.var 3))))))))) := by
  let P : Form := .all 700 (.all 701 (.all 702
    (.imp (RepeatOmegaO oneO (.var 0) (.var 700))
    (.imp (AddO (.var 700) oneO (.var 701))
    (.imp (RunLeO oneO (.var 701) (.var 702)) (.le (.var 0) (.var 702)))))))
  have hInd : Derives (.all 0 P) := by
    refine indOn 0 P (freshInCtx_nil _) ?_ ?_
    · simp (disch := first | omega | (left; omega)) only [P, Form.subst, subst_le,
        repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg]
      exact allI 700 (freshInCtx_nil _) (allI 701 (freshInCtx_nil _) (allI 702 (freshInCtx_nil _)
        (impI (impI (impI (zeroLe (.var 702)))))))
    · simp (disch := first | omega | (left; omega)) only [P, Form.subst, subst_le,
        repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg]
      have hPFree : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ P.freeVars := fun v hv hm => by
        simp only [P, Form.freeVars, Form.le, List.mem_filter, List.mem_append, bne_iff_ne, ne_eq] at hm
        rcases hm with ⟨⟨⟨h1 | (h2 | (h3 | h4)), h702⟩, h701⟩, h700⟩
        · have := (pair3T_vars oneO (.var 0) (.var 700) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v h1)
          simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at this
          rcases this with (h | h) | rfl | rfl; exact nomatch h; exact nomatch h; omega; exact absurd rfl h700
        · have := (pair3T_vars (.var 700) oneO (.var 701) v).mp (hornDerivable_freeVars addBody_valid _ v h2)
          simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at this
          rcases this with rfl | (h | h) | rfl; exact absurd rfl h700; exact nomatch h; exact nomatch h; exact absurd rfl h701
        · have := (pair3T_vars oneO (.var 701) (.var 702) v).mp (hornDerivable_freeVars runLeBody_valid _ v h3)
          simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at this
          rcases this with (h | h) | rfl | rfl; exact nomatch h; exact nomatch h; exact absurd rfl h701; exact absurd rfl h702
        · simp only [Term.vars, List.mem_singleton] at h4; omega
      refine allI 700 (freshInCtx_cons (fun hm => by simp [Form.freeVars] at hm) (freshInCtx_nil _))
        (allI 701 (freshInCtx_cons (fun hm => by simp [Form.freeVars] at hm) (freshInCtx_nil _))
        (allI 702 (freshInCtx_cons (fun hm => by simp [Form.freeVars] at hm) (freshInCtx_nil _))
        (impI (impI (impI ?_)))))
      have hCtxLow : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v →
          FreshInCtx v [RunLeO oneO (.var 701) (.var 702), AddO (.var 700) oneO (.var 701),
            RepeatOmegaO oneO (.succ (.var 0)) (.var 700), P] := fun v hv =>
        freshInCtx_cons (hornDerivable_not_free runLeBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
        (freshInCtx_cons (hornDerivable_not_free repeatOmegaBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]; omega))
        (freshInCtx_cons (hPFree v hv) (freshInCtx_nil _))))
      have hGFr : ∀ v, (1 ≤ v ∧ v < 700) ∨ 800 ≤ v → v ∉ (Form.le (.succ (.var 0)) (.var 702)).freeVars := fun v hv hm => by
        simp only [Form.le, Form.freeVars, Term.vars, List.mem_append, List.mem_singleton] at hm; omega
      refine repeatOmegaO_cases 10 11 12 (termBelow_oneO 800) (termBelow_succ (tbV8 0)) (tbV8 700)
        ⟨by omega, by omega, by omega⟩
        (fun y hy => hCtxLow y (Or.inr hy))
        (allFreeBelow_le (termBelow_succ (tbV8 0)) (tbV8 702))
        ⟨hCtxLow 10 (Or.inl (by omega)), hCtxLow 11 (Or.inl (by omega)), hCtxLow 12 (Or.inl (by omega))⟩
        ⟨hGFr 10 (Or.inl (by omega)), hGFr 11 (Or.inl (by omega)), hGFr 12 (Or.inl (by omega))⟩
        ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
        (weakHead (weakHead assumeHead)) ?_ ?_
      · exact botE (negE (succNeZero (.var 0)) (andEL assumeHead))
      · -- var 11 = var 0, var 700 = consO oneO (var 12), RepeatOmegaO oneO (var 11) (var 12)
        refine useH (succInj (andEL assumeHead)) fun h11 => ?_
        refine useH (repeatOmegaO_congr (termBelow_oneO 800) (tbV8 11) (tbV8 12) (termBelow_oneO 800) (tbV8 0) (tbV8 12)
          (eqRefl _) (eqSymm h11) (eqRefl _) (andER (andER assumeHead))) fun hRep12 => ?_
        refine useH (isCNF_to_raw (tbV8 12) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbV8 0) (tbV8 12) isCNF_one hRep12)) fun hRaw12 => ?_
        have hHeadFr : ∀ v, v ≠ 0 → v ≠ 11 → v ≠ 12 → v ≠ 700 →
            v ∉ (Form.and (.eq (.succ (.var 0)) (.succ (.var 11)))
              (.and (.eq (.var 700) (consO oneO (.var 12))) (RepeatOmegaO oneO (.var 11) (.var 12)))).freeVars := fun v h0 h11 h12 h700 hm => by
          simp only [Form.and, Form.freeVars, consO_vars, Term.vars, List.mem_append, List.mem_singleton, List.not_mem_nil] at hm
          rcases hm with (rfl | rfl) | (rfl | ((h | h) | rfl)) | hr
          · exact h0 rfl
          · exact h11 rfl
          · exact h700 rfl
          · exact nomatch h
          · exact nomatch h
          · exact h12 rfl
          · have := (pair3T_vars oneO (.var 11) (.var 12) v).mp (hornDerivable_freeVars repeatOmegaBody_valid _ v hr)
            simp only [consO_vars, Term.vars, List.mem_singleton, List.not_mem_nil] at this
            rcases this with (h | h) | rfl | rfl
            · exact nomatch h
            · exact nomatch h
            · exact h11 rfl
            · exact h12 rfl
        -- get a' with AddO (var 12) oneO a'
        refine cut (addO_total (tbV8 12) (termBelow_oneO 800) hRaw12 isRawE0_one) ?_
        refine exE1_fresh_head hv0 20 (by omega) (by omega) (addO_boundIn _ _ _)
          (freshInCtx_cons (hHeadFr hv0 (by omega) (by omega) (by omega) (by omega)) (hCtxLow hv0 (Or.inr (by omega))))
          (hGFr hv0 (Or.inr (by omega)))
          (freshInCtx_cons (hHeadFr 20 (by omega) (by omega) (by omega) (by omega)) (hCtxLow 20 (Or.inl (by omega))))
          (hGFr 20 (Or.inl (by omega)))
          (fun hm => by
            simp only [Form.ex, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq] at hm
            have := (pair3T_vars (.var 12) oneO (.var hv0) 20).mp (hornDerivable_freeVars addBody_valid _ 20 hm.1)
            simp [consO_vars, Term.vars] at this) ?_
        simp (disch := first | omega | (left; omega)) only [addO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg]
        -- var 701 = consO oneO (var 20)
        refine useH (addO_cons_one (termBelow_oneO 800) (tbV8 12) (tbV8 20) isRawE0_one assumeHead) fun hAddCons => ?_
        refine useH (addO_congr (tbV8 700) (termBelow_oneO 800) (tbV8 701)
          (termBelow_consO (termBelow_oneO 800) (tbV8 12)) (termBelow_oneO 800) (tbV8 701)
          (andEL (andER (weakHead assumeHead))) (eqRefl _) (eqRefl _)
          (weakHead (weakHead (weakHead assumeHead)))) fun hAdd701 => ?_
        refine useH (addO_unique (termBelow_consO (termBelow_oneO 800) (tbV8 12)) (termBelow_oneO 800)
          (tbV8 701) (termBelow_consO (termBelow_oneO 800) (tbV8 20)) hAdd701 hAddCons) fun h701Eq => ?_
        refine useH (runLeO_congr (termBelow_oneO 800) (tbV8 701) (tbV8 702)
          (termBelow_oneO 800) (termBelow_consO (termBelow_oneO 800) (tbV8 20)) (tbV8 702)
          (eqRefl _) h701Eq (eqRefl _) (weakHead (weakHead assumeHead))) fun hRunCons => ?_
        -- runLeO_cons_eq_inv gives ∃ m', var 702 = succ m' ∧ RunLeO oneO (var 20) m'
        refine cut (runLeO_cons_eq_inv (termBelow_oneO 800) (tbV8 20) (tbV8 702) hRunCons) ?_
        refine exE1_fresh_head hv0 21 (by omega) (by omega)
          (allBoundIn_and (allBoundIn_eq _ _ _ _) (runLeO_boundIn _ _ _))
          (freshInCtx_cons (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))
            (freshInCtx_cons (hHeadFr hv0 (by omega) (by omega) (by omega) (by omega)) (hCtxLow hv0 (Or.inr (by omega)))))
          (hGFr hv0 (Or.inr (by omega)))
          (freshInCtx_cons (hornDerivable_not_free addBody_valid (by simp [pair3T_vars, consO_vars, Term.vars]))
            (freshInCtx_cons (hHeadFr 21 (by omega) (by omega) (by omega) (by omega)) (hCtxLow 21 (Or.inl (by omega)))))
          (hGFr 21 (Or.inl (by omega)))
          (fun hm => by
            simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, Term.vars, List.mem_singleton] at hm
            rcases hm.1 with (h | h) | hr
            · omega
            · omega
            · have := (pair3T_vars oneO (.var 20) (.var hv0) 21).mp (hornDerivable_freeVars runLeBody_valid _ 21 hr)
              simp [consO_vars, Term.vars] at this) ?_
        simp (disch := first | omega | (left; omega)) only [form_subst_and, Form.subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg]
        -- instantiate IH P at [var 12, var 20, var 21]
        refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun hIH => ?_
        have hI1 := allE 700 (.var 12) (.all 701 (.all 702
          (.imp (RepeatOmegaO oneO (.var 0) (.var 700))
          (.imp (AddO (.var 700) oneO (.var 701))
          (.imp (RunLeO oneO (.var 701) (.var 702)) (.le (.var 0) (.var 702)))))))
          (safe_of_boundIn_below (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega)
          (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (repeatOmegaO_boundIn _ _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (addO_boundIn _ _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (runLeO_boundIn _ _ _)) (allBoundIn_lt _ _ _ _)))))) (termBelow_var (by omega))) hIH
        simp (disch := first | omega | (left; omega)) only [Form.subst, subst_le,
          repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg] at hI1
        have hI2 := allE 701 (.var 20) _ (safe_of_boundIn_below (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega)
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (repeatOmegaO_boundIn _ _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (addO_boundIn _ _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (runLeO_boundIn _ _ _)) (allBoundIn_lt _ _ _ _))))) (termBelow_var (by omega))) hI1
        simp (disch := first | omega | (left; omega)) only [Form.subst,
          repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg] at hI2
        have hI3 := allE 702 (.var 21) _ (safe_of_boundIn_below
          (allBoundIn_imp (allBoundIn_mono (lo2 := 700) (hi2 := 906) (by omega) (by omega) (repeatOmegaO_boundIn _ _ _))
            (allBoundIn_imp (allBoundIn_mono (lo2 := 700) (hi2 := 906) (by omega) (by omega) (addO_boundIn _ _ _))
            (allBoundIn_imp (allBoundIn_mono (lo2 := 700) (hi2 := 906) (by omega) (by omega) (runLeO_boundIn _ _ _)) (allBoundIn_lt _ _ _ _)))) (termBelow_var (by omega))) hI2
        simp (disch := first | omega | (left; omega)) only [Form.subst,
          repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg] at hI3
        refine useH (weakHead (weakHead hRep12)) fun hRep12' => ?_
        have hLe := impE (impE (impE hI3 hRep12') (weakHead assumeHead)) (andER assumeHead)
        exact leRwR (.succ (.var 0)) (eqSymm (andEL assumeHead)) (succLtSucc hLe)
  refine allI 0 (freshInCtx_nil _) (allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) ?_)))
  have h0 := allE 0 (.var 0) P (safe_of_boundIn_below (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega) (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega)
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (repeatOmegaO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (addO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (runLeO_boundIn _ _ _)) (allBoundIn_lt _ _ _ _))))))) (termBelow_var (by omega))) (ofDerives (Γ := []) hInd)
  simp only [form_subst_self] at h0
  have h1 := allE 700 (.var 1) _ (safe_of_boundIn_below (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega)
    (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (repeatOmegaO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (addO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (runLeO_boundIn _ _ _)) (allBoundIn_lt _ _ _ _)))))) (termBelow_var (by omega))) h0
  simp (disch := first | omega | (left; omega)) only [Form.subst,
    repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg] at h1
  have h2 := allE 701 (.var 2) _ (safe_of_boundIn_below (allBoundIn_all (lo := 700) (hi := 906) (by omega) (by omega)
    (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (repeatOmegaO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (addO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (runLeO_boundIn _ _ _)) (allBoundIn_lt _ _ _ _))))) (termBelow_var (by omega))) h1
  simp (disch := first | omega | (left; omega)) only [Form.subst,
    repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg] at h2
  have h3 := allE 702 (.var 3) _ (safe_of_boundIn_below
    (allBoundIn_imp (allBoundIn_mono (lo2 := 700) (hi2 := 906) (by omega) (by omega) (repeatOmegaO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (lo2 := 700) (hi2 := 906) (by omega) (by omega) (addO_boundIn _ _ _))
      (allBoundIn_imp (allBoundIn_mono (lo2 := 700) (hi2 := 906) (by omega) (by omega) (runLeO_boundIn _ _ _)) (allBoundIn_lt _ _ _ _)))) (termBelow_var (by omega))) h2
  simp (disch := first | omega | (left; omega)) only [Form.subst,
    repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg] at h3
  exact h3

theorem repeatOmegaO_one_addOne_runLe_inv {Δ : List Form} {k g a m : Term}
    (hk : TermBelow 800 k) (hg : TermBelow 800 g) (ha : TermBelow 800 a) (hm : TermBelow 800 m)
    (hrep : Prov Δ (RepeatOmegaO oneO k g)) (hadd : Prov Δ (AddO g oneO a))
    (hrun : Prov Δ (RunLeO oneO a m)) : Prov Δ (.le k m) := by
  have hi := inst0123 (Γ := Δ) repeatOmegaO_one_addOne_runLe_inv_closed
    (allBoundIn_imp (repeatOmegaO_boundIn _ _ _) (allBoundIn_imp (addO_boundIn _ _ _)
      (allBoundIn_imp (runLeO_boundIn _ _ _) (allBoundIn_lt _ _ _ _)))) hk hg ha hm
  simp (disch := first | omega | (left; omega) | (right; omega)) only [Form.subst, subst_le,
    repeatOmegaO_subst, addO_subst, runLeO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hk, tb_sub_800 hg, tb_sub_800 ha] at hi
  exact impE (impE (impE hi hrep) hadd) hrun

theorem normLeP_repeatOmegaO_one_of_addOne {Δ : List Form} {p k g α s : Term}
    (hp : TermBelow 800 p) (hk : TermBelow 800 k) (hg : TermBelow 800 g) (hα : TermBelow 800 α) (hs : TermBelow 800 s)
    (hnorm : Prov Δ (NormLeP p α s)) (hrep : Prov Δ (RepeatOmegaO oneO k g)) (hadd : Prov Δ (AddO g oneO α)) :
    Prov Δ (NormLeP p g s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4]
      (.imp (NormLeP (.var 0) (.var 3) (.var 4))
      (.imp (RepeatOmegaO oneO (.var 1) (.var 2))
      (.imp (AddO (.var 2) oneO (.var 3)) (NormLeP (.var 0) (.var 2) (.var 4)))))) := by
    refine allList_allI_nil _ _ (impI (impI (impI ?_)))
    have hCtx5 : CtxFreeBelow 5 [AddO (.var 2) oneO (.var 3), RepeatOmegaO oneO (.var 1) (.var 2),
        NormLeP (.var 0) (.var 3) (.var 4)] :=
      ctxFreeBelow_cons (allFreeBelow_horn addBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_oneO 5) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_oneO 5) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 3) (.var 4) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 5)))
    have hG5 : AllFreeBelow 5 (NormLeP (.var 0) (.var 2) (.var 4)) := fun z hz => by
      rcases normLeP_freeVars (.var 0) (.var 2) (.var 4) z hz with h | h | h <;> simp [Term.vars] at h <;> omega
    refine exE2_low fb0 fb1 10 11 (weakHead (weakHead assumeHead))
      (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (normLeO_boundIn _ _))
      (ctxFreeBelow_mono (N := 10) (by omega) hCtx5) (allFreeBelow_mono (by omega) hG5)
      (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 3) (.var 4) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) ?_
    simp (disch := omega) only [form_subst_and, Form.subst, Code.pairT_subst,
      normLeO_subst (x := fb0) (Or.inl (by omega)), normLeO_subst (x := fb1) (Or.inl (by omega)),
      ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    refine withCtx 12 ?_ fun hCtx12 => ?_
    · exact ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_horn normLeBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_add (termBelow_var (by omega)) (termBelow_add (termBelow_var (by omega)) (termBelow_num 12 4))))))
        (ctxFreeBelow_mono (by omega) hCtx5)
    -- case split on k = 0 vs k = k' + 1 via repeatOmegaO_cases (13=k', 14=g')
    refine repeatOmegaO_cases 12 13 14 (termBelow_oneO 800) (tbV8 1) (tbV8 2) ⟨by omega, by omega, by omega⟩
      (fun y hy => ctxFreeBelow_fresh hCtx12 (by omega)) (allFreeBelow_mono (by omega) hG5)
      ⟨ctxFreeBelow_fresh hCtx12 (by omega), ctxFreeBelow_fresh hCtx12 (by omega), ctxFreeBelow_fresh hCtx12 (by omega)⟩
      ⟨allFreeBelow_not_mem hG5 (by omega), allFreeBelow_not_mem hG5 (by omega), allFreeBelow_not_mem hG5 (by omega)⟩
      ⟨by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars], by simp [consO_vars, Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      ⟨by simp [Term.vars], by simp [Term.vars], by simp [Term.vars]⟩
      (weakHead (weakHead assumeHead)) ?_ ?_
    · -- g = zeroO
      refine useH (normLeO_congr (termBelow_zeroO 800) (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
          (tbV8 2) (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
          (eqSymm (andER assumeHead)) (eqRefl _)
          (normLeO_zero (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4))))) fun hN0 => ?_
      suffices h : Prov _ ((NormLeP (.var 0) (.var 2) (.var 4)).subst 0 (.var 0)) by
        simpa (disch := first | omega | (left; omega)) only [normLeP_subst, Term.subst, ↓reduceIte, if_neg] using h
      refine eqSubstCtx 0 (pairT (.var 10) (.var 11)) (.var 0) (NormLeP (.var 0) (.var 2) (.var 4))
        (safe_of_boundIn_below (normLeP_boundIn _ _ _) (termBelow_pairT (tbV8 10) (tbV8 11)))
        (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 0)) (eqSymm (andEL (weakHead assumeHead))) ?_
      simp (disch := first | omega | (left; omega)) only [normLeP_subst, Term.subst, ↓reduceIte, if_neg]
      exact normLeP_intro (tbV8 10) (tbV8 11) (tbV8 2) (tbV8 4) hN0
    · -- var 2 = consO oneO (var 14), RepeatOmegaO oneO (var 13) (var 14)
      refine useH (isCNF_to_raw (tbV8 14) (repeatOmegaO_isCNF (termBelow_oneO 800) (tbV8 13) (tbV8 14) isCNF_one (andER (andER assumeHead)))) fun hRaw14 => ?_
      refine exE1_low hv0 15 (addO_total (tbV8 14) (termBelow_oneO 800) hRaw14 isRawE0_one)
        (by omega) ⟨by omega, by omega⟩ (addO_boundIn _ _ _)
        (ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_consO (termBelow_oneO 15) (termBelow_var (by omega))))
          (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_oneO 15) (termBelow_var (by omega)) (termBelow_var (by omega))))))
          (ctxFreeBelow_mono (by omega) hCtx12))
        (allFreeBelow_mono (by omega) hG5)
        (allFreeBelow_ex fun z hz => by
          have := (pair3T_vars (.var 14) oneO (.var hv0) z).mp (hornDerivable_freeVars addBody_valid _ z hz)
          simp only [consO_vars, Term.vars, List.not_mem_nil, List.mem_singleton] at this
          rcases this with rfl | (h | h) | rfl
          · exact Or.inr (by omega)
          · exact nomatch h
          · exact nomatch h
          · exact Or.inl rfl) fun _ => ?_
      simp (disch := first | omega | (left; omega)) only [addO_subst, consO_subst, Term.subst, ↓reduceIte, if_neg]
      refine useH (addO_cons_one (termBelow_oneO 800) (tbV8 14) (tbV8 15) isRawE0_one assumeHead) fun hAddCons => ?_
      refine useH (addO_congr (tbV8 2) (termBelow_oneO 800) (tbV8 3)
        (termBelow_consO (termBelow_oneO 800) (tbV8 14)) (termBelow_oneO 800) (tbV8 3)
        (andEL (andER (weakHead assumeHead))) (eqRefl _) (eqRefl _)
        (weakHead (weakHead (weakHead assumeHead)))) fun hAdd3 => ?_
      refine useH (addO_unique (termBelow_consO (termBelow_oneO 800) (tbV8 14)) (termBelow_oneO 800)
        (tbV8 3) (termBelow_consO (termBelow_oneO 800) (tbV8 15)) hAdd3 hAddCons) fun h3Eq => ?_
      refine useH (normLeO_cons_inv (termBelow_oneO 800) (tbV8 15)
        (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (normLeO_congr (tbV8 3) (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
          (termBelow_consO (termBelow_oneO 800) (tbV8 15)) (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
          h3Eq (eqRefl _) (andER (weakHead (weakHead assumeHead))))) fun hConsInv => ?_
      refine useH (runLeO_congr (termBelow_oneO 800) (termBelow_consO (termBelow_oneO 800) (tbV8 15))
        (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (termBelow_oneO 800) (tbV8 3) (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (eqRefl _) (eqSymm h3Eq) (eqRefl _) (andEL hConsInv)) fun hRun3 => ?_
      refine useH (repeatOmegaO_one_addOne_runLe_inv (tbV8 1) (tbV8 2) (tbV8 3)
        (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (weakHead (weakHead (weakHead (weakHead assumeHead))))
        (weakHead (weakHead (weakHead assumeHead))) hRun3) fun h1Le => ?_
      refine useH (leTransCtx (leTransCtx (numLe (m := 1) (n := 4) (by omega)) (rightLeAdd (.var 11) (.num 4)))
          (rightLeAdd (.var 4) (.add (.var 11) (.num 4)))) fun hOneLe => ?_
      have hN2 := repeatOmegaO_one_normLe (tbV8 1) (tbV8 2)
        (termBelow_add (tbV8 4) (termBelow_add (tbV8 11) (termBelow_num 800 4)))
        (weakHead (weakHead (weakHead (weakHead assumeHead)))) hOneLe h1Le
      suffices h : Prov _ ((NormLeP (.var 0) (.var 2) (.var 4)).subst 0 (.var 0)) by
        simpa (disch := first | omega | (left; omega)) only [normLeP_subst, Term.subst, ↓reduceIte, if_neg] using h
      refine eqSubstCtx 0 (pairT (.var 10) (.var 11)) (.var 0) (NormLeP (.var 0) (.var 2) (.var 4))
        (safe_of_boundIn_below (normLeP_boundIn _ _ _) (termBelow_pairT (tbV8 10) (tbV8 11)))
        (safe_of_boundIn_below (normLeP_boundIn _ _ _) (tbV8 0)) (eqSymm (andEL (weakHead (weakHead assumeHead)))) ?_
      simp (disch := first | omega | (left; omega)) only [normLeP_subst, Term.subst, ↓reduceIte, if_neg]
      exact normLeP_intro (tbV8 10) (tbV8 11) (tbV8 2) (tbV8 4) hN2
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4] [906, 907, 908, 909, 910]
    [p, k, g, α, s] hClosed rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp [hp, hk, hg, hα, hs])
    (allBoundIn_imp (normLeP_boundIn _ _ _) (allBoundIn_imp (repeatOmegaO_boundIn _ _ _)
      (allBoundIn_imp (addO_boundIn _ _ _) (normLeP_boundIn _ _ _))))
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms,
    Form.subst, normLeP_subst, repeatOmegaO_subst, addO_subst, consO_subst,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 hk, tb_sub_800 hg, tb_sub_800 hα] at hi
  exact impE (impE (impE hi hnorm) hrep) hadd

/-- Linear arithmetic: `r < k → succ (4 * r + 2) < 4 * k`. -/
theorem lt_succ_4mul_add2 {Δ : List Form} {r k : Term} (h : Prov Δ (.lt r k)) :
    Prov Δ (.lt (.succ (.add (.mul (.num 4) r) (.num 2))) (.mul (.num 4) k)) := by
  -- r + 1 ≤ k ⇒ 4*(r + 1) ≤ 4*k, and succ (4*r + 2) = 4*r + 3 < 4*r + 4 = 4*(r + 1)
  have h1 : Prov Δ (.le (.mul (.num 4) (.succ r)) (.mul (.num 4) k)) := mulLeMulL (.num 4) (succLeOfLt h)
  have hEq : Prov Δ (.eq (.mul (.num 4) (.succ r)) (.add (.mul (.num 4) r) (.num 4))) := mulSucc (.num 4) r
  have h2 : Prov Δ (.le (.add (.mul (.num 4) r) (.num 4)) (.mul (.num 4) k)) := leRwL (.mul (.num 4) k) hEq h1
  have h3 : Prov Δ (.eq (.succ (.add (.mul (.num 4) r) (.num 2))) (.add (.mul (.num 4) r) (.num 3))) :=
    eqSymm (addSucc (.mul (.num 4) r) (.num 2))
  have h4 : Prov Δ (.lt (.add (.mul (.num 4) r) (.num 3)) (.add (.mul (.num 4) r) (.num 4))) :=
    ltRwR (.add (.mul (.num 4) r) (.num 3)) (eqSymm (addSucc (.mul (.num 4) r) (.num 3))) (ltSuccSelf _)
  exact ltOfLtLe (ltRwL (.add (.mul (.num 4) r) (.num 4)) (eqSymm h3) h4) h2

/-- Linear arithmetic: `r < k → 4 * r + 2 ≤ 4 * k + 2`. -/
theorem le_4mul_add2_of_lt {Δ : List Form} {r k : Term} (h : Prov Δ (.lt r k)) :
    Prov Δ (.le (.add (.mul (.num 4) r) (.num 2)) (.add (.mul (.num 4) k) (.num 2))) :=
  addLeAddR (.num 2) (mulLeMulL (.num 4) (leOfLt h))

/-- Linear arithmetic: `r < k → 4 * r + 2 ≤ 4 * k + 1`. -/
theorem le_4mul_add2_add1_of_lt {Δ : List Form} {r k : Term} (h : Prov Δ (.lt r k)) :
    Prov Δ (.le (.add (.mul (.num 4) r) (.num 2)) (.add (.mul (.num 4) k) (.num 1))) :=
  leTransCtx (leOfLt (ltTransCtx (ltSuccSelf _) (lt_succ_4mul_add2 h))) (leftLeAdd (.mul (.num 4) k) (.num 1))

/-- Linear arithmetic: `3 * (m + 1) + 4 * k + 2 = (3 * m + 4 * k + 3) + 2`. -/
theorem ind_ord_step_eq {Δ : List Form} (m k : Term) :
    Prov Δ (.eq (.add (.add (.mul (.num 3) (.succ m)) (.mul (.num 4) k)) (.num 2))
                (.succ (.succ (.add (.add (.mul (.num 3) m) (.mul (.num 4) k)) (.num 3))))) := by
  have h3 : Prov Δ (.eq (.mul (.num 3) (.succ m)) (.add (.mul (.num 3) m) (.num 3))) := mulSucc (.num 3) m
  have hA : Prov Δ (.eq (.add (.mul (.num 3) (.succ m)) (.mul (.num 4) k))
                        (.add (.add (.mul (.num 3) m) (.mul (.num 4) k)) (.num 3))) :=
    eqTrans (congrAddL (.mul (.num 4) k) h3)
      (eqTrans (addAssoc (.mul (.num 3) m) (.num 3) (.mul (.num 4) k))
      (eqTrans (congrAddR (.mul (.num 3) m) (addComm (.num 3) (.mul (.num 4) k)))
        (eqSymm (addAssoc (.mul (.num 3) m) (.mul (.num 4) k) (.num 3)))))
  have hB : Prov Δ (.eq (.add (.add (.mul (.num 3) (.succ m)) (.mul (.num 4) k)) (.num 2))
                        (.add (.add (.add (.mul (.num 3) m) (.mul (.num 4) k)) (.num 3)) (.num 2))) :=
    congrAddL (.num 2) hA
  have h2 : Prov Δ (.eq (.add (.add (.add (.mul (.num 3) m) (.mul (.num 4) k)) (.num 3)) (.num 2))
                        (.succ (.succ (.add (.add (.mul (.num 3) m) (.mul (.num 4) k)) (.num 3))))) :=
    eqTrans (addSucc _ (.num 1)) (congrSucc (eqTrans (addSucc _ .zero) (congrSucc (addZero _))))
  exact eqTrans hB h2

/-! ## 2. `paOracle_lazyId_step` (6 Closed NNF Formula Cases) -/

theorem paOracle_lazyId_step {Δ : List Form} {p tag Γ α r s : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hG : TermBelow 800 Γ)
    (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s))
    (hid : Prov Δ (paLazyId p tag Γ α r s)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5]
      (.imp (IsCNF (.var 3))
      (.imp (NormLeP (.var 0) (.var 3) (.var 5))
      (.imp (paLazyId (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5))
            (StepRes paOracle (.var 0) (.var 2) (.var 3) (.var 4) (.var 5)))))) := by
    refine allList_allI_nil _ _ (impI (impI (impI ?_)))
    have hCtx6 : CtxFreeBelow 6 [NormLeP (.var 0) (.var 3) (.var 5), IsCNF (.var 3)] :=
      ctxFreeBelow_cons (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 3) (.var 5) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (ctxFreeBelow_cons (allFreeBelow_horn isCNFBody_valid (termBelow_var (by omega))) (ctxFreeBelow_nil 6))
    have hG6 : AllFreeBelow 6 (StepRes paOracle (.var 0) (.var 2) (.var 3) (.var 4) (.var 5)) :=
      allFreeBelow_stepRes paOracle (termBelow_var (by omega)) (termBelow_var (by omega))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    have hId6 : AllFreeBelow 6 (paLazyId (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) := fun z hz => by
      rcases paLazyLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) z
        ((mem_freeVars_or _ _).mpr (Or.inl hz)) with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    -- unpack paLazyId: 10=f, 11=nf, 12=k
    refine exE_list_fresh_head [ov0, ov1, ov2] [10, 11, 12] rfl (by decide) (by decide)
      (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (negF_boundIn _ _)
        (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))))
      (fun y hy => ⟨ctxFreeBelow_fresh hCtx6 (by have := ov_ge (by decide) hy; omega), allFreeBelow_not_mem hG6 (by have := ov_ge (by decide) hy; omega)⟩)
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx6 (by simp at hv; omega), allFreeBelow_not_mem hG6 (by simp at hv; omega),
        allFreeBelow_not_mem hId6 (by simp at hv; omega)⟩) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and,
      Form.subst, tagLazyId, tagT_subst, formOk_subst, negF_subst, memL_subst, rankF_subst, repeatOmegaO_subst,
      ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    -- Head is: tag=tagLazyId v10 ∧ FormOk nilL v10 ∧ NegF v10 v11 ∧ MemL v10 v2 ∧ MemL v11 v2 ∧ RankF v10 v12 ∧ RepeatOmegaO zeroO (4*v12+2) v3
    refine withCtx 13 ?_ fun hCtx13 => ?_
    · exact ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_tagLazyId (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 13) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_zeroO 13)
            (termBelow_add (termBelow_mul (termBelow_num 13 4) (termBelow_var (by omega))) (termBelow_num 13 2))
            (termBelow_var (by omega))))))))))
        (ctxFreeBelow_mono (by omega) hCtx6)
    have hG13 : AllFreeBelow 13 (StepRes paOracle (.var 0) (.var 2) (.var 3) (.var 4) (.var 5)) :=
      allFreeBelow_mono (by omega) hG6
    refine cut (formOk_nil_cases (tbV8 10) (andEL (andER assumeHead))) ?_
    refine orE2_head ?_ (orE2_head ?_ (orE2_head ?_ (orE2_head ?_ (orE2_head ?_ ?_))))
    · -- Case 1: f = trueF
      refine useH (weakHead assumeHead) fun hB => ?_
      refine useH (weakHead (weakHead assumeHead)) fun hN => ?_
      have hMemT := memL_congr (tbV8 10) (tbV8 2) (termBelow_trueF 800) (tbV8 2) assumeHead (eqRefl _) (andEL (andER (andER (andER hB))))
      have hRep := andER (andER (andER (andER (andER (andER hB)))))
      have hN0 := normLeP_repeatOmegaO_zero (tbV8 0)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_zero 800) (termBelow_zeroO 800) (tbV8 5)
        hN hRep (repeatOmegaO_zero (termBelow_zeroO 800)) (zeroLe _)
      have hLt0 := repeatOmegaO_zero_lt (termBelow_zero 800)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2))
        (termBelow_zeroO 800) (tbV8 3)
        (repeatOmegaO_zero (termBelow_zeroO 800)) hRep
        (ltOfLtLe (numLt (m := 0) (n := 2) (by omega)) (rightLeAdd (.mul (.num 4) (.var 12)) (.num 2)))
      exact stepRes_intro paOracle (tbV8 0) (termBelow_tagT 0 (termBelow_zero 800)) (tbV8 2) (tbV8 3)
        (termBelow_zeroO 800) (tbV8 4) (tbV8 5) (tbV8 5)
        (valid_true paOracle (tbV8 0) (tbV8 2) (termBelow_zeroO 800) (tbV8 4) (tbV8 5) isCNF_zero hN0 hMemT)
        hLt0 (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 3) (tbV8 5) hN)
    · -- Case 2: f = falseF ⇒ nf = trueF
      refine useH (weakHead assumeHead) fun hB => ?_
      refine useH (weakHead (weakHead assumeHead)) fun hN => ?_
      have hNfT := negF_unique (termBelow_falseF 800) (tbV8 11) (termBelow_trueF 800)
        (negF_congr (tbV8 10) (tbV8 11) (termBelow_falseF 800) (tbV8 11) assumeHead (eqRefl _) (andEL (andER (andER hB))))
        negF_false
      have hMemT := memL_congr (tbV8 11) (tbV8 2) (termBelow_trueF 800) (tbV8 2) hNfT (eqRefl _) (andEL (andER (andER (andER (andER hB)))))
      have hRep := andER (andER (andER (andER (andER (andER hB)))))
      have hN0 := normLeP_repeatOmegaO_zero (tbV8 0)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_zero 800) (termBelow_zeroO 800) (tbV8 5)
        hN hRep (repeatOmegaO_zero (termBelow_zeroO 800)) (zeroLe _)
      have hLt0 := repeatOmegaO_zero_lt (termBelow_zero 800)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2))
        (termBelow_zeroO 800) (tbV8 3)
        (repeatOmegaO_zero (termBelow_zeroO 800)) hRep
        (ltOfLtLe (numLt (m := 0) (n := 2) (by omega)) (rightLeAdd (.mul (.num 4) (.var 12)) (.num 2)))
      exact stepRes_intro paOracle (tbV8 0) (termBelow_tagT 0 (termBelow_zero 800)) (tbV8 2) (tbV8 3)
        (termBelow_zeroO 800) (tbV8 4) (tbV8 5) (tbV8 5)
        (valid_true paOracle (tbV8 0) (tbV8 2) (termBelow_zeroO 800) (tbV8 4) (tbV8 5) isCNF_zero hN0 hMemT)
        hLt0 (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 3) (tbV8 5) hN)
    · -- Case 3: f = andF v13 v14
      refine exE2_low_head fb0 fb1 13 14 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))
        hCtx13 hG13
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with (rfl | rfl | rfl) | (h1 | h2)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · have := (pairT_vars nilL (.var fb0) z).mp (hornDerivable_freeVars formOkBody_valid _ z h1); simp [Term.vars] at this; exact Or.inl this
          · have := (pairT_vars nilL (.var fb1) z).mp (hornDerivable_freeVars formOkBody_valid _ z h2); simp [Term.vars] at this; exact absurd this hz.2) ?_
      simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
      refine withCtx 15 ?_ fun hCtx15 => ?_
      · exact ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_andF (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 15) (termBelow_var (by omega))))
            (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 15) (termBelow_var (by omega))))))
          (ctxFreeBelow_mono (by omega) hCtx13)
      -- NegF (andF v13 v14) v11 ⇒ ∃ na=v15, nb=v16
      refine exE2_low fb0 fb1 15 16
        (negF_and_inv (tbV8 13) (tbV8 14) (tbV8 11)
          (formOk_congr (termBelow_zero 800) (tbV8 10) (termBelow_zero 800) (termBelow_andF (tbV8 13) (tbV8 14))
            (eqRefl _) (andEL assumeHead) (andEL (andER (weakHead assumeHead))))
          (negF_congr (tbV8 10) (tbV8 11) (termBelow_andF (tbV8 13) (tbV8 14)) (tbV8 11)
            (andEL assumeHead) (eqRefl _) (andEL (andER (andER (weakHead assumeHead))))))
        (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (negF_boundIn _ _)))
        hCtx15 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with (rfl | rfl | rfl) | (h1 | h2)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · have := (pairT_vars (.var 13) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl
          · have := (pairT_vars (.var 14) (.var fb1) z).mp (hornDerivable_freeVars negFBody_valid _ z h2); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact absurd rfl hz.2) ?_
      simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        negF_subst (z := fb0) (Or.inl (by omega)), negF_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
      refine withCtx 17 ?_ fun hCtx17 => ?_
      · exact ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_orF (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
            (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))))
          (ctxFreeBelow_mono (by omega) hCtx15)
      -- ranks r1=v17, r2=v18 and ordinals α'=v19 (4k+1), α1=v20 (4k), β1=v21 (4r1+2), β2=v22 (4r2+2)
      refine exE1_low fb2 17 (rankF_total (termBelow_zero 800) (tbV8 13) (andEL (andER (weakHead assumeHead))))
        (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _) hCtx17 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by have := (pairT_vars (.var 13) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx18 => ?_
      simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx18 ⊢
      refine exE1_low fb2 18 (rankF_total (termBelow_zero 800) (tbV8 14) (andER (andER (weakHead (weakHead assumeHead)))))
        (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _) hCtx18 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by have := (pairT_vars (.var 14) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx19 => ?_
      simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx19 ⊢
      refine exE1_low hv0 19 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx19 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 1))) fun hCtx20 => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx20 ⊢
      refine exE1_low hv0 20 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_mul (termBelow_num 800 4) (tbV8 12)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx20 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega)))) fun hCtx21 => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx21 ⊢
      refine exE1_low hv0 21 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 17)) (termBelow_num 800 2)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx21 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun hCtx22 => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx22 ⊢
      refine exE1_low hv0 22 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 18)) (termBelow_num 800 2)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx22 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun _ => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
      -- Extract context assumptions cleanly
      -- 0:β2, 1:β1, 2:α1, 3:α', 4:r2, 5:r1, 6:negInv, 7:andEq, 8:lazyId, 9:NormLeP, 10:IsCNF
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) fun hB => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) fun hN => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) fun hAnd => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun hNeg => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) fun hR1 => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead assumeHead)))) fun hR2 => ?_
      refine useH (weakHead (weakHead (weakHead assumeHead))) fun hA' => ?_
      refine useH (weakHead (weakHead assumeHead)) fun hA1 => ?_
      refine useH (weakHead assumeHead) fun hB1 => ?_
      refine useH assumeHead fun hB2 => ?_
      have hRep := andER (andER (andER (andER (andER (andER hB)))))
      have hRk := rankF_congr (tbV8 10) (tbV8 12) (termBelow_andF (tbV8 13) (tbV8 14)) (tbV8 12) (andEL hAnd) (eqRefl _) (andEL (andER (andER (andER (andER (andER hB))))))
      have hRlt := rankF_bin_lt 6 (Or.inl rfl) (tbV8 13) (tbV8 14) (tbV8 12) (tbV8 17) (tbV8 18) hRk hR1 hR2
      have hOkAnd := formOk_congr (termBelow_zero 800) (tbV8 10) (termBelow_zero 800) (termBelow_andF (tbV8 13) (tbV8 14)) (eqRefl _) (andEL hAnd) (andEL (andER hB))
      have hOkOr := formOk_congr (termBelow_zero 800) (tbV8 11) (termBelow_zero 800) (termBelow_orF (tbV8 15) (tbV8 16))
        (eqRefl _) (andEL hNeg) (negF_formOk (termBelow_zero 800) (tbV8 10) (tbV8 11) (andEL (andER hB)) (andEL (andER (andER hB))))
      have hMemAnd := memL_congr (tbV8 10) (tbV8 2) (termBelow_andF (tbV8 13) (tbV8 14)) (tbV8 2) (andEL hAnd) (eqRefl _) (andEL (andER (andER (andER hB))))
      have hMemOr := memL_congr (tbV8 11) (tbV8 2) (termBelow_orF (tbV8 15) (tbV8 16)) (tbV8 2) (andEL hNeg) (eqRefl _) (andEL (andER (andER (andER (andER hB)))))
      -- NormLeP for α', α1, β1, β2
      have hNA' := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 19) (tbV8 5)
        hN hRep hA' (addLeAddL (.mul (.num 4) (.var 12)) (numLe (m := 1) (n := 2) (by omega)))
      have hNA1 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) (tbV8 5)
        hN hRep hA1 (leftLeAdd (.mul (.num 4) (.var 12)) (.num 2))
      have hNB1 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 17)) (termBelow_num 800 2)) (tbV8 21) (tbV8 5)
        hN hRep hB1 (le_4mul_add2_of_lt (andEL hRlt))
      have hNB2 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 18)) (termBelow_num 800 2)) (tbV8 22) (tbV8 5)
        hN hRep hB2 (le_4mul_add2_of_lt (andER hRlt))
      -- Left branch: pOr1 v15 v16 (pLazy (tagLazyId v13)) on consL v13 v2 at α1=v20
      have hLazy1 := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 13))
        (termBelow_consL (tbV8 15) (termBelow_consL (tbV8 13) (tbV8 2))) (tbV8 21) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 17)) (termBelow_num 800 2)) (tbV8 21) isCNF_zero hB1) hNB1
        (paOracle_lazyLeaf_id (tbV8 13) (tbV8 15) (tbV8 17) (termBelow_consL (tbV8 15) (termBelow_consL (tbV8 13) (tbV8 2))) (tbV8 21)
          (andEL (andER hAnd)) (andEL (andER hNeg))
          (memL_tail (tbV8 13) (tbV8 15) (termBelow_consL (tbV8 13) (tbV8 2)) (memL_head (tbV8 13) (tbV8 2)))
          (memL_head (tbV8 15) (termBelow_consL (tbV8 13) (tbV8 2))) hR1 hB1)
      have hOr1 := valid_or1 paOracle (tbV8 0) (tbV8 15) (tbV8 16) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 13)))
        (termBelow_consL (tbV8 13) (tbV8 2)) (tbV8 20) (tbV8 21) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) isCNF_zero hA1) hNA1
        (memL_tail (termBelow_orF (tbV8 15) (tbV8 16)) (tbV8 13) (tbV8 2) hMemOr) hOkOr
        (addOneLt_rep0 (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 17)) (termBelow_num 800 2))
          (tbV8 21) (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) hB1 hA1 (lt_succ_4mul_add2 (andEL hRlt)))
        hLazy1
      -- Right branch: pOr2 v15 v16 (pLazy (tagLazyId v14)) on consL v14 v2 at α1=v20
      have hLazy2 := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 14))
        (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 14) (tbV8 2))) (tbV8 22) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 18)) (termBelow_num 800 2)) (tbV8 22) isCNF_zero hB2) hNB2
        (paOracle_lazyLeaf_id (tbV8 14) (tbV8 16) (tbV8 18) (termBelow_consL (tbV8 16) (termBelow_consL (tbV8 14) (tbV8 2))) (tbV8 22)
          (andER (andER hAnd)) (andER (andER hNeg))
          (memL_tail (tbV8 14) (tbV8 16) (termBelow_consL (tbV8 14) (tbV8 2)) (memL_head (tbV8 14) (tbV8 2)))
          (memL_head (tbV8 16) (termBelow_consL (tbV8 14) (tbV8 2))) hR2 hB2)
      have hOr2 := valid_or2 paOracle (tbV8 0) (tbV8 15) (tbV8 16) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 14)))
        (termBelow_consL (tbV8 14) (tbV8 2)) (tbV8 20) (tbV8 22) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) isCNF_zero hA1) hNA1
        (memL_tail (termBelow_orF (tbV8 15) (tbV8 16)) (tbV8 14) (tbV8 2) hMemOr) hOkOr
        (addOneLt_rep0 (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 18)) (termBelow_num 800 2))
          (tbV8 22) (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) hB2 hA1 (lt_succ_4mul_add2 (andER hRlt)))
        hLazy2
      -- Combine with valid_and at α' = 4k+1 < 4k+2 = α
      have hLtA1A' := repeatOmegaO_zero_lt (termBelow_mul (termBelow_num 800 4) (tbV8 12))
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 20) (tbV8 19) hA1 hA'
        (ltRwR (.mul (.num 4) (.var 12)) (eqSymm (eqTrans (addSucc _ .zero) (congrSucc (addZero _)))) (ltSuccSelf _))
      have hLtA'A := repeatOmegaO_zero_lt
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1))
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 19) (tbV8 3) hA' hRep
        (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 12)) (.num 1))) (ltSuccSelf _))
      have hV := valid_and paOracle (tbV8 0) (tbV8 13) (tbV8 14)
        (termBelow_tagT 1 (termBelow_pair3T (tbV8 15) (tbV8 16) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 13)))))
        (termBelow_tagT 2 (termBelow_pair3T (tbV8 15) (tbV8 16) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 14)))))
        (tbV8 2) (tbV8 19) (tbV8 20) (tbV8 20) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 19) isCNF_zero hA')
        hNA' hMemAnd hOkAnd hLtA1A' hLtA1A' hOr1 hOr2
      exact stepRes_intro paOracle (tbV8 0)
        (termBelow_tagT 3 (termBelow_pair4T (tbV8 13) (tbV8 14)
          (termBelow_tagT 1 (termBelow_pair3T (tbV8 15) (tbV8 16) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 13)))))
          (termBelow_tagT 2 (termBelow_pair3T (tbV8 15) (tbV8 16) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 14)))))))
        (tbV8 2) (tbV8 3) (tbV8 19) (tbV8 4) (tbV8 5) (tbV8 5)
        hV hLtA'A (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 3) (tbV8 5) hN)
    · -- Case 4: f = orF v13 v14 (mirror of Case 3: nf = andF v15 v16)
      refine exE2_low_head fb0 fb1 13 14 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (formOk_boundIn _ _) (formOk_boundIn _ _)))
        hCtx13 hG13
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with (rfl | rfl | rfl) | (h1 | h2)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · have := (pairT_vars nilL (.var fb0) z).mp (hornDerivable_freeVars formOkBody_valid _ z h1); simp [Term.vars] at this; exact Or.inl this
          · have := (pairT_vars nilL (.var fb1) z).mp (hornDerivable_freeVars formOkBody_valid _ z h2); simp [Term.vars] at this; exact absurd this hz.2) ?_
      simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
      refine withCtx 15 ?_ fun hCtx15 => ?_
      · exact ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_orF (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_and (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 15) (termBelow_var (by omega))))
            (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 15) (termBelow_var (by omega))))))
          (ctxFreeBelow_mono (by omega) hCtx13)
      -- negF_total for v13 -> v15 and v14 -> v16
      refine exE1_low fb2 15 (negF_total (termBelow_zero 800) (tbV8 13) (andEL (andER assumeHead)))
        (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx15 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by have := (pairT_vars (.var 13) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx16 => ?_
      simp (disch := omega) only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx16 ⊢
      refine exE1_low fb2 16 (negF_total (termBelow_zero 800) (tbV8 14) (andER (andER (weakHead assumeHead))))
        (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx16 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by have := (pairT_vars (.var 14) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx17 => ?_
      simp (disch := omega) only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx17 ⊢
      refine exE1_low fb2 17 (rankF_total (termBelow_zero 800) (tbV8 13) (andEL (andER (weakHead (weakHead assumeHead)))))
        (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _) hCtx17 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by have := (pairT_vars (.var 13) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx18 => ?_
      simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx18 ⊢
      refine exE1_low fb2 18 (rankF_total (termBelow_zero 800) (tbV8 14) (andER (andER (weakHead (weakHead (weakHead assumeHead))))))
        (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _) hCtx18 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by have := (pairT_vars (.var 14) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx19 => ?_
      simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx19 ⊢
      refine exE1_low hv0 19 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx19 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 1))) fun hCtx20 => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx20 ⊢
      refine exE1_low hv0 20 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_mul (termBelow_num 800 4) (tbV8 12)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx20 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega)))) fun hCtx21 => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx21 ⊢
      refine exE1_low hv0 21 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 17)) (termBelow_num 800 2)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx21 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun hCtx22 => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx22 ⊢
      refine exE1_low hv0 22 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 18)) (termBelow_num 800 2)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx22 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun _ => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
      -- 0:β2, 1:β1, 2:α1, 3:α', 4:r2, 5:r1, 6:NegF 14 16, 7:NegF 13 15, 8:orEq, 9:lazyId, 10:NormLeP
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) fun hB => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) fun hN => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) fun hOr => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) fun hNeg1 => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun hNeg2 => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) fun hR1 => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead assumeHead)))) fun hR2 => ?_
      refine useH (weakHead (weakHead (weakHead assumeHead))) fun hA' => ?_
      refine useH (weakHead (weakHead assumeHead)) fun hA1 => ?_
      refine useH (weakHead assumeHead) fun hB1 => ?_
      refine useH assumeHead fun hB2 => ?_
      have hRep := andER (andER (andER (andER (andER (andER hB)))))
      have hNfEq := negF_unique (termBelow_orF (tbV8 13) (tbV8 14)) (tbV8 11) (termBelow_andF (tbV8 15) (tbV8 16))
        (negF_congr (tbV8 10) (tbV8 11) (termBelow_orF (tbV8 13) (tbV8 14)) (tbV8 11) (andEL hOr) (eqRefl _) (andEL (andER (andER hB))))
        (negF_or (tbV8 13) (tbV8 14) (tbV8 15) (tbV8 16) hNeg1 hNeg2)
      have hRk := rankF_congr (tbV8 10) (tbV8 12) (termBelow_orF (tbV8 13) (tbV8 14)) (tbV8 12) (andEL hOr) (eqRefl _) (andEL (andER (andER (andER (andER (andER hB))))))
      have hRlt := rankF_bin_lt 7 (Or.inr rfl) (tbV8 13) (tbV8 14) (tbV8 12) (tbV8 17) (tbV8 18) hRk hR1 hR2
      have hOkOr := formOk_congr (termBelow_zero 800) (tbV8 10) (termBelow_zero 800) (termBelow_orF (tbV8 13) (tbV8 14)) (eqRefl _) (andEL hOr) (andEL (andER hB))
      have hOkAnd := formOk_congr (termBelow_zero 800) (tbV8 11) (termBelow_zero 800) (termBelow_andF (tbV8 15) (tbV8 16))
        (eqRefl _) hNfEq (negF_formOk (termBelow_zero 800) (tbV8 10) (tbV8 11) (andEL (andER hB)) (andEL (andER (andER hB))))
      have hMemOr := memL_congr (tbV8 10) (tbV8 2) (termBelow_orF (tbV8 13) (tbV8 14)) (tbV8 2) (andEL hOr) (eqRefl _) (andEL (andER (andER (andER hB))))
      have hMemAnd := memL_congr (tbV8 11) (tbV8 2) (termBelow_andF (tbV8 15) (tbV8 16)) (tbV8 2) hNfEq (eqRefl _) (andEL (andER (andER (andER (andER hB)))))
      have hNA' := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 19) (tbV8 5)
        hN hRep hA' (addLeAddL (.mul (.num 4) (.var 12)) (numLe (m := 1) (n := 2) (by omega)))
      have hNA1 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) (tbV8 5)
        hN hRep hA1 (leftLeAdd (.mul (.num 4) (.var 12)) (.num 2))
      have hNB1 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 17)) (termBelow_num 800 2)) (tbV8 21) (tbV8 5)
        hN hRep hB1 (le_4mul_add2_of_lt (andEL hRlt))
      have hNB2 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 18)) (termBelow_num 800 2)) (tbV8 22) (tbV8 5)
        hN hRep hB2 (le_4mul_add2_of_lt (andER hRlt))
      have hLazy1 := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 13))
        (termBelow_consL (tbV8 13) (termBelow_consL (tbV8 15) (tbV8 2))) (tbV8 21) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 17)) (termBelow_num 800 2)) (tbV8 21) isCNF_zero hB1) hNB1
        (paOracle_lazyLeaf_id (tbV8 13) (tbV8 15) (tbV8 17) (termBelow_consL (tbV8 13) (termBelow_consL (tbV8 15) (tbV8 2))) (tbV8 21)
          (andEL (andER hOr)) hNeg1
          (memL_head (tbV8 13) (termBelow_consL (tbV8 15) (tbV8 2)))
          (memL_tail (tbV8 15) (tbV8 13) (termBelow_consL (tbV8 15) (tbV8 2)) (memL_head (tbV8 15) (tbV8 2))) hR1 hB1)
      have hOr1 := valid_or1 paOracle (tbV8 0) (tbV8 13) (tbV8 14) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 13)))
        (termBelow_consL (tbV8 15) (tbV8 2)) (tbV8 20) (tbV8 21) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) isCNF_zero hA1) hNA1
        (memL_tail (termBelow_orF (tbV8 13) (tbV8 14)) (tbV8 15) (tbV8 2) hMemOr) hOkOr
        (addOneLt_rep0 (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 17)) (termBelow_num 800 2))
          (tbV8 21) (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) hB1 hA1 (lt_succ_4mul_add2 (andEL hRlt)))
        hLazy1
      have hLazy2 := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 14))
        (termBelow_consL (tbV8 14) (termBelow_consL (tbV8 16) (tbV8 2))) (tbV8 22) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 18)) (termBelow_num 800 2)) (tbV8 22) isCNF_zero hB2) hNB2
        (paOracle_lazyLeaf_id (tbV8 14) (tbV8 16) (tbV8 18) (termBelow_consL (tbV8 14) (termBelow_consL (tbV8 16) (tbV8 2))) (tbV8 22)
          (andER (andER hOr)) hNeg2
          (memL_head (tbV8 14) (termBelow_consL (tbV8 16) (tbV8 2)))
          (memL_tail (tbV8 16) (tbV8 14) (termBelow_consL (tbV8 16) (tbV8 2)) (memL_head (tbV8 16) (tbV8 2))) hR2 hB2)
      have hOr2 := valid_or2 paOracle (tbV8 0) (tbV8 13) (tbV8 14) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 14)))
        (termBelow_consL (tbV8 16) (tbV8 2)) (tbV8 20) (tbV8 22) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) isCNF_zero hA1) hNA1
        (memL_tail (termBelow_orF (tbV8 13) (tbV8 14)) (tbV8 16) (tbV8 2) hMemOr) hOkOr
        (addOneLt_rep0 (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 18)) (termBelow_num 800 2))
          (tbV8 22) (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (tbV8 20) hB2 hA1 (lt_succ_4mul_add2 (andER hRlt)))
        hLazy2
      have hLtA1A' := repeatOmegaO_zero_lt (termBelow_mul (termBelow_num 800 4) (tbV8 12))
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 20) (tbV8 19) hA1 hA'
        (ltRwR (.mul (.num 4) (.var 12)) (eqSymm (eqTrans (addSucc _ .zero) (congrSucc (addZero _)))) (ltSuccSelf _))
      have hLtA'A := repeatOmegaO_zero_lt
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1))
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 19) (tbV8 3) hA' hRep
        (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 12)) (.num 1))) (ltSuccSelf _))
      have hV := valid_and paOracle (tbV8 0) (tbV8 15) (tbV8 16)
        (termBelow_tagT 1 (termBelow_pair3T (tbV8 13) (tbV8 14) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 13)))))
        (termBelow_tagT 2 (termBelow_pair3T (tbV8 13) (tbV8 14) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 14)))))
        (tbV8 2) (tbV8 19) (tbV8 20) (tbV8 20) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 19) isCNF_zero hA')
        hNA' hMemAnd hOkAnd hLtA1A' hLtA1A' hOr1 hOr2
      exact stepRes_intro paOracle (tbV8 0)
        (termBelow_tagT 3 (termBelow_pair4T (tbV8 15) (tbV8 16)
          (termBelow_tagT 1 (termBelow_pair3T (tbV8 13) (tbV8 14) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 13)))))
          (termBelow_tagT 2 (termBelow_pair3T (tbV8 13) (tbV8 14) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 14)))))))
        (tbV8 2) (tbV8 3) (tbV8 19) (tbV8 4) (tbV8 5) (tbV8 5)
        hV hLtA'A (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 3) (tbV8 5) hN)
    · -- Case 5: f = allF v13 v14
      refine exE2_low_head fb0 fb1 13 14 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))
        hCtx13 hG13
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with (rfl | rfl | rfl) | h1
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · have := (pairT_vars (consL (.var fb0) nilL) (.var fb1) z).mp (hornDerivable_freeVars formOkBody_valid _ z h1)
            simp [consT, pairT_vars, Term.vars] at this; rcases this with rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
      refine withCtx 15 ?_ fun hCtx15 => ?_
      · exact ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_allF (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_consL (termBelow_var (by omega)) (termBelow_zero 15)) (termBelow_var (by omega)))))
          (ctxFreeBelow_mono (by omega) hCtx13)
      refine exE1_low fb0 15
        (negF_all_inv (tbV8 13) (tbV8 14) (tbV8 11)
          (formOk_congr (termBelow_zero 800) (tbV8 10) (termBelow_zero 800) (termBelow_allF (tbV8 13) (tbV8 14))
            (eqRefl _) (andEL assumeHead) (andEL (andER (weakHead assumeHead))))
          (negF_congr (tbV8 10) (tbV8 11) (termBelow_allF (tbV8 13) (tbV8 14)) (tbV8 11)
            (andEL assumeHead) (eqRefl _) (andEL (andER (andER (weakHead assumeHead))))))
        (by omega) ⟨by omega, by omega⟩ (allBoundIn_and (allBoundIn_eq _ _ _ _) (negF_boundIn _ _))
        hCtx15 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz with (rfl | rfl | rfl) | h1
          · exact Or.inr (by omega)
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · have := (pairT_vars (.var 14) (.var fb0) z).mp (hornDerivable_freeVars negFBody_valid _ z h1); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx16 => ?_
      simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
        negF_subst (z := fb0) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx16 ⊢
      refine exE1_low hv0 16 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx16 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 1))) fun _ => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
      refine useH (weakHead (weakHead (weakHead assumeHead))) fun hB => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead assumeHead)))) fun hN => ?_
      refine useH (weakHead (weakHead assumeHead)) fun hAll => ?_
      refine useH (weakHead assumeHead) fun hNeg => ?_
      have hRep := andER (andER (andER (andER (andER (andER hB)))))
      have hNA' := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 16) (tbV8 5)
        hN hRep assumeHead (addLeAddL (.mul (.num 4) (.var 12)) (numLe (m := 1) (n := 2) (by omega)))
      have hLtA'A := repeatOmegaO_zero_lt
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1))
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 16) (tbV8 3) assumeHead hRep
        (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 12)) (.num 1))) (ltSuccSelf _))
      have hV := valid_allLeaf paOracle (tbV8 0) (tbV8 13) (tbV8 14) (termBelow_tagAllId (termBelow_allF (tbV8 13) (tbV8 14)))
        (tbV8 2) (tbV8 16) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 16) isCNF_zero assumeHead)
        hNA'
        (memL_congr (tbV8 10) (tbV8 2) (termBelow_allF (tbV8 13) (tbV8 14)) (tbV8 2) (andEL hAll) (eqRefl _) (andEL (andER (andER (andER hB)))))
        (formOk_congr (termBelow_zero 800) (tbV8 10) (termBelow_zero 800) (termBelow_allF (tbV8 13) (tbV8 14)) (eqRefl _) (andEL hAll) (andEL (andER hB)))
        (paOracle_allLeaf_id (tbV8 13) (tbV8 14) (tbV8 15) (tbV8 12) (tbV8 2) (tbV8 16) (andER hNeg)
          (memL_congr (tbV8 11) (tbV8 2) (termBelow_exF (tbV8 13) (tbV8 15)) (tbV8 2) (andEL hNeg) (eqRefl _) (andEL (andER (andER (andER (andER hB))))))
          (rankF_congr (tbV8 10) (tbV8 12) (termBelow_allF (tbV8 13) (tbV8 14)) (tbV8 12) (andEL hAll) (eqRefl _) (andEL (andER (andER (andER (andER (andER hB)))))))
          assumeHead)
      exact stepRes_intro paOracle (tbV8 0)
        (termBelow_tagT 6 (termBelow_pair3T (tbV8 13) (tbV8 14) (termBelow_tagAllId (termBelow_allF (tbV8 13) (tbV8 14)))))
        (tbV8 2) (tbV8 3) (tbV8 16) (tbV8 4) (tbV8 5) (tbV8 5)
        hV hLtA'A (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 3) (tbV8 5) hN)
    · -- Case 6: f = exF v13 v14 ⇒ nf = allF v13 v15
      refine exE2_low_head fb0 fb1 13 14 (by omega) ⟨by omega, by omega⟩ (by omega) ⟨by omega, by omega, by omega⟩
        (allBoundIn_and (allBoundIn_eq _ _ _ _) (formOk_boundIn _ _))
        hCtx13 hG13
        (allFreeBelow_ex fun z hz => by
          simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append, tagT_vars, pairT_vars, Term.vars, List.mem_singleton] at hz
          rcases hz.1 with (rfl | rfl | rfl) | h1
          · exact Or.inr (by omega)
          · exact Or.inl rfl
          · exact absurd rfl hz.2
          · have := (pairT_vars (consL (.var fb0) nilL) (.var fb1) z).mp (hornDerivable_freeVars formOkBody_valid _ z h1)
            simp [consT, pairT_vars, Term.vars] at this; rcases this with rfl | rfl; exact Or.inl rfl; exact absurd rfl hz.2) ?_
      simp (disch := omega) only [form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
        formOk_subst (z := fb0) (Or.inl (by omega)), formOk_subst (z := fb1) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg]
      refine withCtx 15 ?_ fun hCtx15 => ?_
      · exact ctxFreeBelow_cons (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_exF (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_consL (termBelow_var (by omega)) (termBelow_zero 15)) (termBelow_var (by omega)))))
          (ctxFreeBelow_mono (by omega) hCtx13)
      refine exE1_low fb2 15 (negF_total (termBelow_consL (tbV8 13) (termBelow_zero 800)) (tbV8 14) (andER assumeHead))
        (by omega) ⟨by omega, by omega⟩ (negF_boundIn _ _) hCtx15 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex fun z hz => by have := (pairT_vars (.var 14) (.var fb2) z).mp (hornDerivable_freeVars negFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx16 => ?_
      simp (disch := omega) only [negF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx16 ⊢
      refine exE1_low hv0 16 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)))
        (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx16 (allFreeBelow_mono (by omega) hG13)
        (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 1))) fun _ => ?_
      simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
      refine useH (weakHead (weakHead (weakHead assumeHead))) fun hB => ?_
      refine useH (weakHead (weakHead (weakHead (weakHead assumeHead)))) fun hN => ?_
      refine useH (weakHead (weakHead assumeHead)) fun hEx => ?_
      refine useH (weakHead assumeHead) fun hNeg => ?_
      have hRep := andER (andER (andER (andER (andER (andER hB)))))
      have hNfEq := negF_unique (termBelow_exF (tbV8 13) (tbV8 14)) (tbV8 11) (termBelow_allF (tbV8 13) (tbV8 15))
        (negF_congr (tbV8 10) (tbV8 11) (termBelow_exF (tbV8 13) (tbV8 14)) (tbV8 11) (andEL hEx) (eqRefl _) (andEL (andER (andER hB))))
        (negF_ex (tbV8 13) (tbV8 14) (tbV8 15) hNeg)
      have hNA' := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 3)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 16) (tbV8 5)
        hN hRep assumeHead (addLeAddL (.mul (.num 4) (.var 12)) (numLe (m := 1) (n := 2) (by omega)))
      have hLtA'A := repeatOmegaO_zero_lt
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1))
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 2)) (tbV8 16) (tbV8 3) assumeHead hRep
        (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 12)) (.num 1))) (ltSuccSelf _))
      have hV := valid_allLeaf paOracle (tbV8 0) (tbV8 13) (tbV8 15) (termBelow_tagAllId (termBelow_allF (tbV8 13) (tbV8 15)))
        (tbV8 2) (tbV8 16) (tbV8 4) (tbV8 5)
        (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 12)) (termBelow_num 800 1)) (tbV8 16) isCNF_zero assumeHead)
        hNA'
        (memL_congr (tbV8 11) (tbV8 2) (termBelow_allF (tbV8 13) (tbV8 15)) (tbV8 2) hNfEq (eqRefl _) (andEL (andER (andER (andER (andER hB))))))
        (formOk_congr (termBelow_zero 800) (tbV8 11) (termBelow_zero 800) (termBelow_allF (tbV8 13) (tbV8 15)) (eqRefl _) hNfEq
          (negF_formOk (termBelow_zero 800) (tbV8 10) (tbV8 11) (andEL (andER hB)) (andEL (andER (andER hB)))))
        (paOracle_allLeaf_id (tbV8 13) (tbV8 15) (tbV8 14) (tbV8 12) (tbV8 2) (tbV8 16) (negF_symm (tbV8 14) (tbV8 15) hNeg)
          (memL_congr (tbV8 10) (tbV8 2) (termBelow_exF (tbV8 13) (tbV8 14)) (tbV8 2) (andEL hEx) (eqRefl _) (andEL (andER (andER (andER hB)))))
          (rankF_congr (tbV8 11) (tbV8 12) (termBelow_allF (tbV8 13) (tbV8 15)) (tbV8 12) hNfEq (eqRefl _)
            (rankF_negF (tbV8 10) (tbV8 11) (tbV8 12) (andEL (andER (andER hB))) (andEL (andER (andER (andER (andER (andER hB))))))))
          assumeHead)
      exact stepRes_intro paOracle (tbV8 0)
        (termBelow_tagT 6 (termBelow_pair3T (tbV8 13) (tbV8 15) (termBelow_tagAllId (termBelow_allF (tbV8 13) (tbV8 15)))))
        (tbV8 2) (tbV8 3) (tbV8 16) (tbV8 4) (tbV8 5) (tbV8 5)
        hV hLtA'A (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 3) (tbV8 5) hN)
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5] [906, 907, 908, 909, 910, 911]
    [p, tag, Γ, α, r, s] hClosed rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp [hp, htag, hG, hα, hr, hs])
    (allBoundIn_imp (isCNF_boundIn _) (allBoundIn_imp (normLeP_boundIn _ _ _)
      (allBoundIn_imp (paLazyId_boundIn _ _ _ _ _ _) (stepRes_boundIn paOracle _ _ _ _ _))))
  have hSubId : ∀ {z : Nat} (_ : z < 820 ∨ 906 ≤ z) a0 a1 a2 a3 a4 a5 u,
      (paLazyId a0 a1 a2 a3 a4 a5).subst z u = paLazyId (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) := by
    intro z hz a0 a1 a2 a3 a4 a5 u
    have hzH : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
    have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | h <;> omega
    have hNot : z ∉ [ov0, ov1, ov2] := fun hm => by have := ov_ge (by decide) hm; rcases hz with h | h <;> omega
    simp (disch := first | omega | (apply hne; decide; decide)) only [paLazyId, tagLazyId,
      exList_subst_of_not_mem [ov0, ov1, ov2] _ hNot, form_subst_and, Form.subst, tagT_subst,
      formOk_subst hzH, negF_subst hzH, memL_subst hzH, rankF_subst hzH, repeatOmegaO_subst hzH,
      ND.term_subst_num, Term.subst, if_neg]
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms,
    Form.subst, isCNF_subst, normLeP_subst, hSubId, stepRes_subst paOracle,
    Term.subst, ↓reduceIte, if_neg, tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr] at hi
  exact impE (impE (impE hi hcnf) hnorm) hid

/-! ## 3. Five `AllLeaf` Step Lemmas and `paOracle_allLeaf_step` -/

/-- Clause 1 (`paAllId`): instantiate `exF x na` at `n` and close via `paLazyId an`. -/
theorem paOracle_allId_step {Δ : List Form} {p tag x a Γ α r s n an : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hn : TermBelow 800 n) (han : TermBelow 800 an)
    (hnorm : Prov Δ (NormLeP p α s)) (hok : Prov Δ (FormOk nilL (allF x a)))
    (hwb : Prov Δ (WithinBoundP p s n)) (hinst : Prov Δ (InstF x n a an))
    (hleaf : Prov Δ (paAllId p tag x a Γ α r s)) :
    Prov Δ (StepRes paOracle p (consL an Γ) α r s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
      (.imp (NormLeP (.var 0) (.var 5) (.var 7))
      (.imp (FormOk nilL (allF (.var 2) (.var 3)))
      (.imp (WithinBoundP (.var 0) (.var 7) (.var 8))
      (.imp (InstF (.var 2) (.var 8) (.var 3) (.var 9))
      (.imp (paAllId (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))
            (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)))))))) := by
    refine allList_allI_nil _ _ (impI (impI (impI (impI (impI ?_)))))
    have hCtx10 : CtxFreeBelow 10 [InstF (.var 2) (.var 8) (.var 3) (.var 9),
        WithinBoundP (.var 0) (.var 7) (.var 8), FormOk nilL (allF (.var 2) (.var 3)), NormLeP (.var 0) (.var 5) (.var 7)] :=
      ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 7) (.var 8) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (ctxFreeBelow_cons (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_zero 10) (termBelow_allF (termBelow_var (by omega)) (termBelow_var (by omega)))))
        (ctxFreeBelow_cons (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 5) (.var 7) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 10))))
    have hG10 : AllFreeBelow 10 (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
      allFreeBelow_stepRes paOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    have hL10 : AllFreeBelow 10 (paAllId (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) z
        ((mem_freeVars_or _ _).mpr (Or.inl hz)) with h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    -- unpack paAllId: 10=na, 11=k
    refine exE_list_fresh_head [ov0, ov1] [10, 11] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (memL_boundIn _ _)
        (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))
      (fun y hy => ⟨ctxFreeBelow_fresh hCtx10 (by have := ov_ge (by decide) hy; omega), allFreeBelow_not_mem hG10 (by have := ov_ge (by decide) hy; omega)⟩)
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hG10 (by simp at hv; omega),
        allFreeBelow_not_mem hL10 (by simp at hv; omega)⟩) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and,
      Form.subst, tagAllId, tagT_subst, Code.pairT_subst, negF_subst, memL_subst, rankF_subst, repeatOmegaO_subst,
      ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    refine withCtx 12 ?_ fun hCtx12 => ?_
    · exact ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_tagAllId (termBelow_allF (termBelow_var (by omega)) (termBelow_var (by omega)))))
        (allFreeBelow_and (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_exF (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_allF (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))))
          (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_zeroO 12)
            (termBelow_add (termBelow_mul (termBelow_num 12 4) (termBelow_var (by omega))) (termBelow_num 12 1))
            (termBelow_var (by omega))))))))
        (ctxFreeBelow_mono (by omega) hCtx10)
    refine useH (formOk_nil_q_inv 8 (Or.inl rfl) (tbV8 2) (tbV8 3) (weakHead (weakHead (weakHead assumeHead)))) fun hOkA => ?_
    refine useH (negF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 10) hOkA (andEL (andER assumeHead))) fun hOkNa => ?_
    -- 12=nan, 13=k', 14=α'(4k), 15=α0(4k'+2)
    refine exE1_low fb2 12 (instF_total (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 10) (tbV8 2) (tbV8 8) hOkNa)
      (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _) hCtx12 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex fun z hz => by have := (pair4T_vars (.var 2) (.var 8) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl | rfl | rfl <;> (try exact Or.inr (by omega)); exact Or.inl rfl) fun hCtx13 => ?_
    simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx13 ⊢
    refine exE1_low fb2 13 (rankF_total (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (weakHead hOkA))
      (by omega) ⟨by omega, by omega⟩ (rankF_boundIn _ _) hCtx13 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex fun z hz => by have := (pairT_vars (.var 3) (.var fb2) z).mp (hornDerivable_freeVars rankFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl; exact Or.inr (by omega); exact Or.inl rfl) fun hCtx14 => ?_
    simp (disch := omega) only [rankF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx14 ⊢
    refine exE1_low hv0 14 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_mul (termBelow_num 800 4) (tbV8 11)))
      (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx14 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex_repeatOmegaO_zero (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega)))) fun hCtx15 => ?_
    simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx15 ⊢
    refine exE1_low hv0 15 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)))
      (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx15 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun _ => ?_
    simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    -- 0:α0, 1:α', 2:Rk(3,13), 3:InstF(2,8,10,12), 4:AllId, 5:InstF(2,8,3,9), 6:Wb, 7:FormOk, 8:NormLeP
    refine useH (weakHead (weakHead (weakHead (weakHead assumeHead)))) fun hB => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) fun hInstA => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun hWb => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) fun hOkAll => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) fun hN => ?_
    refine useH (weakHead (weakHead (weakHead assumeHead))) fun hInstNa => ?_
    refine useH (weakHead (weakHead assumeHead)) fun hRkA => ?_
    refine useH (weakHead assumeHead) fun hA' => ?_
    refine useH assumeHead fun hA0 => ?_
    have hRep := andER (andER (andER (andER hB)))
    have hRkLt := rankF_q_lt 8 (Or.inl rfl) (tbV8 2) (tbV8 3) (tbV8 11) (tbV8 13) (andEL (andER (andER (andER hB)))) hRkA
    have hOkAn := instF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 2) (tbV8 8) (termBelow_zero 800) (tbV8 9)
      (formOk_nil_q_inv 8 (Or.inl rfl) (tbV8 2) (tbV8 3) hOkAll) (subL_refl (termBelow_consL (tbV8 2) (termBelow_zero 800))) hInstA
    have hNegAn := instF_negF (tbV8 3) (tbV8 10) (tbV8 2) (tbV8 8) (tbV8 9) (tbV8 12) (andEL (andER hB)) hInstA hInstNa
    have hRkAn := instF_rankF (tbV8 3) (tbV8 13) (tbV8 2) (tbV8 8) (tbV8 9) hRkA hInstA
    have hNA' := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 11)) (termBelow_num 800 1)) (tbV8 5)
      (termBelow_mul (termBelow_num 800 4) (tbV8 11)) (tbV8 14) (tbV8 7) hN hRep hA' (leftLeAdd (.mul (.num 4) (.var 11)) (.num 1))
    have hNA0 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 11)) (termBelow_num 800 1)) (tbV8 5)
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)) (tbV8 15) (tbV8 7) hN hRep hA0 (le_4mul_add2_add1_of_lt hRkLt)
    have hLazy := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 9))
      (termBelow_consL (tbV8 12) (termBelow_consL (tbV8 9) (tbV8 4))) (tbV8 15) (tbV8 6) (tbV8 7)
      (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)) (tbV8 15) isCNF_zero hA0)
      hNA0 (paOracle_lazyLeaf_id (tbV8 9) (tbV8 12) (tbV8 13) (termBelow_consL (tbV8 12) (termBelow_consL (tbV8 9) (tbV8 4))) (tbV8 15)
        hOkAn hNegAn (memL_tail (tbV8 9) (tbV8 12) (termBelow_consL (tbV8 9) (tbV8 4)) (memL_head (tbV8 9) (tbV8 4)))
        (memL_head (tbV8 12) (termBelow_consL (tbV8 9) (tbV8 4))) hRkAn hA0)
    have hOkEx := negF_formOk (termBelow_zero 800) (termBelow_allF (tbV8 2) (tbV8 3)) (termBelow_exF (tbV8 2) (tbV8 10))
      hOkAll (negF_all (tbV8 2) (tbV8 3) (tbV8 10) (andEL (andER hB)))
    have hV := valid_ex paOracle (tbV8 0) (tbV8 2) (tbV8 10) (tbV8 8) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 9)))
      (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 14) (tbV8 15) (tbV8 12) (tbV8 6) (tbV8 7)
      (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_mul (termBelow_num 800 4) (tbV8 11)) (tbV8 14) isCNF_zero hA')
      hNA' (memL_tail (termBelow_exF (tbV8 2) (tbV8 10)) (tbV8 9) (tbV8 4) (andEL (andER (andER hB))))
      hOkEx hWb hInstNa
      (addOneLt_rep0 (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2))
        (tbV8 15) (termBelow_mul (termBelow_num 800 4) (tbV8 11)) (tbV8 14) hA0 hA' (lt_succ_4mul_add2 hRkLt))
      hLazy
    have hLtA' := repeatOmegaO_zero_lt (termBelow_mul (termBelow_num 800 4) (tbV8 11))
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 11)) (termBelow_num 800 1)) (tbV8 14) (tbV8 5) hA' hRep
      (ltRwR _ (eqSymm (eqTrans (addSucc _ .zero) (congrSucc (addZero _)))) (ltSuccSelf _))
    exact stepRes_intro paOracle (tbV8 0)
      (termBelow_tagT 4 (termBelow_pair4T (tbV8 2) (tbV8 10) (tbV8 8) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 9)))))
      (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (tbV8 14) (tbV8 6) (tbV8 7) (tbV8 7)
      hV hLtA' (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 5) (tbV8 7) hN)
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [906, 907, 908, 909, 910, 911, 912, 913, 914, 915]
    [p, tag, x, a, Γ, α, r, s, n, an] hClosed rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp [hp, htag, hx, ha, hG, hα, hr, hs, hn, han])
    (allBoundIn_imp (normLeP_boundIn _ _ _) (allBoundIn_imp (formOk_boundIn _ _)
      (allBoundIn_imp (withinBoundP_boundIn _ _ _) (allBoundIn_imp (instF_boundIn _ _ _ _)
        (allBoundIn_imp (paAllId_boundIn _ _ _ _ _ _ _ _) (stepRes_boundIn paOracle _ _ _ _ _))))))
  have hSub : ∀ {z : Nat} (_ : z < 820 ∨ 906 ≤ z) a0 a1 a2 a3 a4 a5 a6 a7 u,
      (paAllId a0 a1 a2 a3 a4 a5 a6 a7).subst z u = paAllId (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) (a6.subst z u) (a7.subst z u) := by
    intro z hz a0 a1 a2 a3 a4 a5 a6 a7 u
    have hzH : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
    have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | h <;> omega
    have hNot : z ∉ [ov0, ov1] := fun hm => by have := ov_ge (by decide) hm; rcases hz with h | h <;> omega
    simp (disch := first | omega | (apply hne; decide; decide)) only [paAllId, tagAllId,
      exList_subst_of_not_mem [ov0, ov1] _ hNot, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      negF_subst hzH, memL_subst hzH, rankF_subst hzH, repeatOmegaO_subst hzH, ND.term_subst_num, Term.subst, if_neg]
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms,
    Form.subst, tagT_subst, Code.pairT_subst, consT_subst, normLeP_subst, formOk_subst, withinBoundP_subst, instF_subst,
    hSub, stepRes_subst paOracle, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs, tb_sub_800 hn] at hi
  exact impE (impE (impE (impE (impE hi hnorm) hok) hwb) hinst) hleaf

/-- Clause 2 (`paAllGen`): extend `env` with `bindVal x n`, bump `s' = s + n`, emit `paLazyRow`. -/
theorem paOracle_allGen_step {Δ : List Form} {p tag x a Γ α r s n an : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hn : TermBelow 800 n) (han : TermBelow 800 an)
    (hnorm : Prov Δ (NormLeP p α s)) (hwb : Prov Δ (WithinBoundP p s n))
    (hinst : Prov Δ (InstF x n a an)) (hleaf : Prov Δ (paAllGen p tag x a Γ α r s)) :
    Prov Δ (StepRes paOracle p (consL an Γ) α r s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
      (.imp (NormLeP (.var 0) (.var 5) (.var 7))
      (.imp (WithinBoundP (.var 0) (.var 7) (.var 8))
      (.imp (InstF (.var 2) (.var 8) (.var 3) (.var 9))
      (.imp (paAllGen (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))
            (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7))))))) := by
    refine allList_allI_nil _ _ (impI (impI (impI (impI ?_))))
    have hCtx10 : CtxFreeBelow 10 [InstF (.var 2) (.var 8) (.var 3) (.var 9),
        WithinBoundP (.var 0) (.var 7) (.var 8), NormLeP (.var 0) (.var 5) (.var 7)] :=
      ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 7) (.var 8) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (ctxFreeBelow_cons (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 5) (.var 7) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 10)))
    have hG10 : AllFreeBelow 10 (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
      allFreeBelow_stepRes paOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    have hL10 : AllFreeBelow 10 (paAllGen (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) z
        ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inl hz)))) with h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    -- unpack paAllGen: 10=j, 11=env, 12=p_o, 13=ωj
    refine exE_list_fresh_head [ov0, ov1, ov2, ov3] [10, 11, 12, 13] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
        (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (addO_boundIn _ _ _)))))))
      (fun y hy => ⟨ctxFreeBelow_fresh hCtx10 (by have := ov_ge (by decide) hy; omega), allFreeBelow_not_mem hG10 (by have := ov_ge (by decide) hy; omega)⟩)
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hG10 (by simp at hv; omega),
        allFreeBelow_not_mem hL10 (by simp at hv; omega)⟩) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and,
      Form.subst, tagAllGen, tagT_subst, pair3T_subst, consT_subst, rowOrdCount_subst,
      ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, repeatOmegaO_subst, addO_subst,
      Term.subst, ↓reduceIte, if_neg]
    -- 0:Gen, 1:InstF, 2:Wb, 3:NormLeP
    let s' : Term := .add (.var 7) (.var 8)
    let env' : Term := consL (bindVal (.var 2) (.var 8)) (.var 11)
    have hs' : TermBelow 800 s' := termBelow_add (tbV8 7) (tbV8 8)
    have henv' : TermBelow 800 env' := termBelow_consL (termBelow_bindVal (tbV8 2) (tbV8 8)) (tbV8 11)
    refine useH assumeHead fun hG => ?_
    refine useH (weakHead assumeHead) fun hInst => ?_
    refine useH (weakHead (weakHead assumeHead)) fun hWb => ?_
    refine useH (weakHead (weakHead (weakHead assumeHead))) fun hN => ?_
    have hRep := andEL (andER (andER (andER (andER (andER hG)))))
    have hAdd := andER (andER (andER (andER (andER (andER hG)))))
    have hCnfW := repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_rowOrdCount (tbV8 10)) (tbV8 13) isCNF_one hRep
    have hNW := normLeP_mono_s (tbV8 0) (tbV8 13) (tbV8 7) hs' (isCNF_to_raw (tbV8 13) hCnfW)
      (leftLeAdd (.var 7) (.var 8))
      (normLeP_repeatOmegaO_one_of_addOne (tbV8 0) (termBelow_rowOrdCount (tbV8 10)) (tbV8 13) (tbV8 5) (tbV8 7)
        hN hRep hAdd)
    have hCl := instF_closeF (termBelow_zero 800) (tbV8 2) (tbV8 11) (tbV8 8) (tbV8 12) (tbV8 3) (tbV8 9)
      (andEL (andER (andER (andER (andER hG))))) hInst
    have hEo := envOk_bindVal (termBelow_zero 800) (tbV8 2) (tbV8 8) (tbV8 11) (andEL (andER (andER hG)))
    have hEb := envBound_bindVal (tbV8 2) (tbV8 8) (tbV8 11) hs' (rightLeAdd (.var 7) (.var 8))
      (envBound_mono (tbV8 11) (tbV8 7) hs' (andEL (andER (andER (andER hG)))) (leftLeAdd (.var 7) (.var 8)))
    have hV := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyRow (tbV8 10) henv' (tbV8 12))
      (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 13) (tbV8 6) hs' hCnfW hNW
      (paOracle_lazyLeaf_row (tbV8 0) (tbV8 10) henv' (tbV8 12) (tbV8 9) (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 13) (tbV8 6) hs'
        (andEL (andER hG)) hEo hEb hCl (memL_head (tbV8 9) (tbV8 4)) hRep)
    exact stepRes_intro paOracle (tbV8 0) (termBelow_tagT 7 (termBelow_tagLazyRow (tbV8 10) henv' (tbV8 12)))
      (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (tbV8 13) (tbV8 6) (tbV8 7) hs'
      hV (ltO_addOneO (tbV8 13) (tbV8 5) (isCNF_to_raw (tbV8 13) hCnfW) hAdd)
      (leftLeAdd (.var 7) (.var 8)) (stepBoundP_add_of_withinBoundP (tbV8 0) (tbV8 7) (tbV8 8) hWb)
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [906, 907, 908, 909, 910, 911, 912, 913, 914, 915]
    [p, tag, x, a, Γ, α, r, s, n, an] hClosed rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp [hp, htag, hx, ha, hG, hα, hr, hs, hn, han])
    (allBoundIn_imp (normLeP_boundIn _ _ _) (allBoundIn_imp (withinBoundP_boundIn _ _ _)
      (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_imp (paAllGen_boundIn _ _ _ _ _ _ _ _) (stepRes_boundIn paOracle _ _ _ _ _)))))
  have hSub : ∀ {z : Nat} (_ : z < 820 ∨ 906 ≤ z) a0 a1 a2 a3 a4 a5 a6 a7 u,
      (paAllGen a0 a1 a2 a3 a4 a5 a6 a7).subst z u = paAllGen (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) (a6.subst z u) (a7.subst z u) := by
    intro z hz a0 a1 a2 a3 a4 a5 a6 a7 u
    have hzH : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
    have hzC : z < 830 ∨ 853 ≤ z := hz.imp (by omega) (by omega)
    have hzFb0 : z ≠ fb0 := by rcases hz with h | h <;> omega
    have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | h <;> omega
    have hNot : z ∉ [ov0, ov1, ov2, ov3] := fun hm => by have := ov_ge (by decide) hm; rcases hz with h | h <;> omega
    simp (disch := first | omega | (apply hne; decide; decide)) only [paAllGen, tagAllGen,
      exList_subst_of_not_mem [ov0, ov1, ov2, ov3] _ hNot, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      consT_subst, rowOrdCount_subst, ctxRowCap_subst hzC, envOk_subst hzFb0 hzH, envBound_subst hzH,
      closeF_subst hzH, repeatOmegaO_subst hzH, addO_subst hzH, Term.subst, if_neg]
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms,
    Form.subst, consT_subst, normLeP_subst, withinBoundP_subst, instF_subst, hSub, stepRes_subst paOracle,
    Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs, tb_sub_800 hn] at hi
  exact impE (impE (impE (impE hi hnorm) hwb) hinst) hleaf

/-- Clause 3 (`paAllDist`): two `pEx`es at `n`, `pAnd`, and two `paLazyId`s. -/
theorem paOracle_allDist_step {Δ : List Form} {p tag x a Γ α r s n an : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hn : TermBelow 800 n) (han : TermBelow 800 an)
    (hnorm : Prov Δ (NormLeP p α s)) (hwb : Prov Δ (WithinBoundP p s n))
    (hinst : Prov Δ (InstF x n a an)) (hleaf : Prov Δ (paAllDist p tag x a Γ α r s)) :
    Prov Δ (StepRes paOracle p (consL an Γ) α r s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
      (.imp (NormLeP (.var 0) (.var 5) (.var 7))
      (.imp (WithinBoundP (.var 0) (.var 7) (.var 8))
      (.imp (InstF (.var 2) (.var 8) (.var 3) (.var 9))
      (.imp (paAllDist (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))
            (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7))))))) := by
    refine allList_allI_nil _ _ (impI (impI (impI (impI ?_))))
    have hCtx10 : CtxFreeBelow 10 [InstF (.var 2) (.var 8) (.var 3) (.var 9),
        WithinBoundP (.var 0) (.var 7) (.var 8), NormLeP (.var 0) (.var 5) (.var 7)] :=
      ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 7) (.var 8) z hz with h | h | h <;> simp [Term.vars] at h <;> omega)
        (ctxFreeBelow_cons (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 5) (.var 7) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 10)))
    have hG10 : AllFreeBelow 10 (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
      allFreeBelow_stepRes paOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    have hL10 : AllFreeBelow 10 (paAllDist (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) z
        ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inl hz)))))) with h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    -- unpack paAllDist: 10=a', 11=na', 12=nb', 13=kp, 14=kq, 15=m
    refine exE_list_fresh_head [ov0, ov1, ov2, ov3, ov4, ov5] [10, 11, 12, 13, 14, 15] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _)
        (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _) (allBoundIn_and (formOk_boundIn _ _)
        (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (negF_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
        (allBoundIn_and (rankF_boundIn _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_and (allBoundIn_lt _ _ _ _) (repeatOmegaO_boundIn _ _ _)))))))))))))
      (fun y hy => ⟨ctxFreeBelow_fresh hCtx10 (by have := ov_ge (by decide) hy; omega), allFreeBelow_not_mem hG10 (by have := ov_ge (by decide) hy; omega)⟩)
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hG10 (by simp at hv; omega),
        allFreeBelow_not_mem hL10 (by simp at hv; omega)⟩) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, subst_le,
      Form.subst, tagAllDist, tagT_subst, Code.pairT_subst, consT_subst,
      memL_subst, formOk_subst, negF_subst, rankF_subst, repeatOmegaO_subst, ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    refine withCtx 16 ?_ fun hCtx16 => ?_
    · exact ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_tagAllDist (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_exF (termBelow_var (by omega)) (termBelow_andF (termBelow_var (by omega)) (termBelow_var (by omega)))) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_exF (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_consL (termBelow_var (by omega)) (termBelow_zero 16)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_consL (termBelow_var (by omega)) (termBelow_zero 16)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn formOkBody_valid (termBelow_pairT (termBelow_consL (termBelow_var (by omega)) (termBelow_zero 16)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn negFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega)))
        (allFreeBelow_and (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega)))
          (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_zeroO 16)
            (termBelow_add (termBelow_mul (termBelow_num 16 4) (termBelow_var (by omega))) (termBelow_num 16 8))
            (termBelow_var (by omega))))))))))))))))
        (ctxFreeBelow_mono (by omega) hCtx10)
    -- 16=an', 17=nan', 18=nbn, 19=α'(4m+7), 20=α1(4m+5), 21=α2(4m+3), 22=βp(4kp+2), 23=βq(4kq+2)
    refine exE1_low fb2 16 (instF_total (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 10) (tbV8 2) (tbV8 8) (andEL (andER (andER (andER assumeHead)))))
      (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _) hCtx16 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex fun z hz => by have := (pair4T_vars (.var 2) (.var 8) (.var 10) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl | rfl | rfl <;> (try exact Or.inr (by omega)); exact Or.inl rfl) fun hCtx17 => ?_
    simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx17 ⊢
    refine exE1_low fb2 17 (instF_total (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 11) (tbV8 2) (tbV8 8) (andEL (andER (andER (andER (andER (weakHead assumeHead)))))))
      (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _) hCtx17 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex fun z hz => by have := (pair4T_vars (.var 2) (.var 8) (.var 11) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl | rfl | rfl <;> (try exact Or.inr (by omega)); exact Or.inl rfl) fun hCtx18 => ?_
    simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx18 ⊢
    refine exE1_low fb2 18 (instF_total (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 12) (tbV8 2) (tbV8 8) (andEL (andER (andER (andER (andER (andER (weakHead (weakHead assumeHead)))))))))
      (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _) hCtx18 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex fun z hz => by have := (pair4T_vars (.var 2) (.var 8) (.var 12) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl | rfl | rfl <;> (try exact Or.inr (by omega)); exact Or.inl rfl) fun hCtx19 => ?_
    simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx19 ⊢
    refine exE1_low hv0 19 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 7)))
      (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx19 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 7))) fun hCtx20 => ?_
    simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx20 ⊢
    refine exE1_low hv0 20 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 5)))
      (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx20 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 5))) fun hCtx21 => ?_
    simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx21 ⊢
    refine exE1_low hv0 21 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 3)))
      (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx21 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 3))) fun hCtx22 => ?_
    simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx22 ⊢
    refine exE1_low hv0 22 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)))
      (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx22 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun hCtx23 => ?_
    simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx23 ⊢
    refine exE1_low hv0 23 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 14)) (termBelow_num 800 2)))
      (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx23 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun _ => ?_
    simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    -- 0:βq, 1:βp, 2:α2, 3:α1, 4:α', 5:nbn, 6:nan', 7:an', 8:Dist, 9:InstA, 10:Wb, 11:NormLeP
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) fun hB => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))) fun hInstA => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) fun hWb => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))))))) fun hN => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))))) fun hI1 => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun hI2 => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) fun hI3 => ?_
    refine useH (weakHead (weakHead (weakHead (weakHead assumeHead)))) fun hA' => ?_
    refine useH (weakHead (weakHead (weakHead assumeHead))) fun hA1 => ?_
    refine useH (weakHead (weakHead assumeHead)) fun hA2 => ?_
    refine useH (weakHead assumeHead) fun hBp => ?_
    refine useH assumeHead fun hBq => ?_
    -- unpack hB fields
    have hM1 := andEL (andER hB)
    have hM2 := andEL (andER (andER hB))
    have hO1 := andEL (andER (andER (andER hB)))
    have hO2 := andEL (andER (andER (andER (andER hB))))
    have hO3 := andEL (andER (andER (andER (andER (andER hB)))))
    have hN1 := andEL (andER (andER (andER (andER (andER (andER hB))))))
    have hN2 := andEL (andER (andER (andER (andER (andER (andER (andER hB)))))))
    have hR1 := andEL (andER (andER (andER (andER (andER (andER (andER (andER hB))))))))
    have hR2 := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER hB)))))))))
    have hL1 := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB))))))))))
    have hL2 := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB)))))))))))
    have hRep := andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB)))))))))))
    -- FormOk / NegF / RankF of instances
    have hOkA := negF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 12) (tbV8 3) hO3 (negF_symm (tbV8 3) (tbV8 12) hN2)
    have hOkAn' := instF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 10) (tbV8 2) (tbV8 8) (termBelow_zero 800) (tbV8 16)
      hO1 (subL_refl (termBelow_consL (tbV8 2) (termBelow_zero 800))) hI1
    have hOkNbn := instF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 12) (tbV8 2) (tbV8 8) (termBelow_zero 800) (tbV8 18)
      hO3 (subL_refl (termBelow_consL (tbV8 2) (termBelow_zero 800))) hI3
    have hOkAn := instF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 2) (tbV8 8) (termBelow_zero 800) (tbV8 9)
      hOkA (subL_refl (termBelow_consL (tbV8 2) (termBelow_zero 800))) hInstA
    -- NormLeP for α', α1, α2, βp, βq
    have hNA' := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 8)) (tbV8 5)
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 7)) (tbV8 19) (tbV8 7)
      hN hRep hA' (addLeAddL (.mul (.num 4) (.var 15)) (numLe (m := 7) (n := 8) (by omega)))
    have hNA1 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 8)) (tbV8 5)
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 5)) (tbV8 20) (tbV8 7)
      hN hRep hA1 (addLeAddL (.mul (.num 4) (.var 15)) (numLe (m := 5) (n := 8) (by omega)))
    have hNA2 := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 8)) (tbV8 5)
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 3)) (tbV8 21) (tbV8 7)
      hN hRep hA2 (addLeAddL (.mul (.num 4) (.var 15)) (numLe (m := 3) (n := 8) (by omega)))
    have hNBp := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 8)) (tbV8 5)
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)) (tbV8 22) (tbV8 7)
      hN hRep hBp (leTransCtx (addLeAddR (.num 2) (mulLeMulL (.num 4) hL1)) (addLeAddL (.mul (.num 4) (.var 15)) (numLe (m := 2) (n := 8) (by omega))))
    have hNBq := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 8)) (tbV8 5)
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 14)) (termBelow_num 800 2)) (tbV8 23) (tbV8 7)
      hN hRep hBq (leTransCtx (addLeAddR (.num 2) (mulLeMulL (.num 4) hL2)) (addLeAddL (.mul (.num 4) (.var 15)) (numLe (m := 2) (n := 8) (by omega))))
    -- Sequents: G1 = consL an Γ, G2 = consL (andF an' nbn) G1, G3 = consL nan' G2
    let G1 : Term := consL (.var 9) (.var 4)
    let G2 : Term := consL (andF (.var 16) (.var 18)) G1
    let G3 : Term := consL (.var 17) G2
    have hG1 : TermBelow 800 G1 := termBelow_consL (tbV8 9) (tbV8 4)
    have hG2 : TermBelow 800 G2 := termBelow_consL (termBelow_andF (tbV8 16) (tbV8 18)) hG1
    have hG3 : TermBelow 800 G3 := termBelow_consL (tbV8 17) hG2
    -- Left lazy: an' & nan' on consL an' G3 at βp
    have hLazy1 := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 16)) (termBelow_consL (tbV8 16) hG3) (tbV8 22) (tbV8 6) (tbV8 7)
      (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)) (tbV8 22) isCNF_zero hBp)
      hNBp (paOracle_lazyLeaf_id (tbV8 16) (tbV8 17) (tbV8 13) (termBelow_consL (tbV8 16) hG3) (tbV8 22)
        hOkAn' (instF_negF (tbV8 10) (tbV8 11) (tbV8 2) (tbV8 8) (tbV8 16) (tbV8 17) hN1 hI1 hI2)
        (memL_head (tbV8 16) hG3) (memL_tail (tbV8 17) (tbV8 16) hG3 (memL_head (tbV8 17) hG2))
        (instF_rankF (tbV8 10) (tbV8 13) (tbV8 2) (tbV8 8) (tbV8 16) hR1 hI1) hBp)
    -- Right lazy: an & nbn on consL nbn G3 at βq
    have hLazy2 := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 9)) (termBelow_consL (tbV8 18) hG3) (tbV8 23) (tbV8 6) (tbV8 7)
      (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 14)) (termBelow_num 800 2)) (tbV8 23) isCNF_zero hBq)
      hNBq (paOracle_lazyLeaf_id (tbV8 9) (tbV8 18) (tbV8 14) (termBelow_consL (tbV8 18) hG3) (tbV8 23)
        hOkAn (instF_negF (tbV8 3) (tbV8 12) (tbV8 2) (tbV8 8) (tbV8 9) (tbV8 18) hN2 hInstA hI3)
        (memL_tail (tbV8 9) (tbV8 18) hG3 (memL_tail (tbV8 9) (tbV8 17) hG2 (memL_tail (tbV8 9) (termBelow_andF (tbV8 16) (tbV8 18)) hG1 (memL_head (tbV8 9) (tbV8 4)))))
        (memL_head (tbV8 18) hG3)
        (instF_rankF (tbV8 3) (tbV8 14) (tbV8 2) (tbV8 8) (tbV8 9) hR2 hInstA) hBq)
    -- pAnd on G3 at α2 = 4m+3
    have hLtBp := repeatOmegaO_zero_lt (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2))
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 3)) (tbV8 22) (tbV8 21) hBp hA2
      (ltOfLeLt (addLeAddR (.num 2) (mulLeMulL (.num 4) hL1)) (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 15)) (.num 2))) (ltSuccSelf _)))
    have hLtBq := repeatOmegaO_zero_lt (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 14)) (termBelow_num 800 2))
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 3)) (tbV8 23) (tbV8 21) hBq hA2
      (ltOfLeLt (addLeAddR (.num 2) (mulLeMulL (.num 4) hL2)) (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 15)) (.num 2))) (ltSuccSelf _)))
    have hVAnd := valid_and paOracle (tbV8 0) (tbV8 16) (tbV8 18)
      (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 16))) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 9)))
      hG3 (tbV8 21) (tbV8 22) (tbV8 23) (tbV8 6) (tbV8 7)
      (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 3)) (tbV8 21) isCNF_zero hA2)
      hNA2 (memL_tail (termBelow_andF (tbV8 16) (tbV8 18)) (tbV8 17) hG2 (memL_head (termBelow_andF (tbV8 16) (tbV8 18)) hG1))
      (formOk_and (termBelow_zero 800) (tbV8 16) (tbV8 18) hOkAn' hOkNbn) hLtBp hLtBq hLazy1 hLazy2
    -- inner pEx (exF x na') on G2 at α1 = 4m+5 (4m+3+1 < 4m+5)
    refine useH (ltRwL _ (addSucc (.mul (.num 4) (.var 15)) (.num 3))
        (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 15)) (.num 4))) (ltSuccSelf _))) fun hLtA2A1 => ?_
    have hVEx1 := valid_ex paOracle (tbV8 0) (tbV8 2) (tbV8 11) (tbV8 8)
      (termBelow_tagT 3 (termBelow_pair4T (tbV8 16) (tbV8 18) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 16))) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 9)))))
      hG2 (tbV8 20) (tbV8 21) (tbV8 17) (tbV8 6) (tbV8 7)
      (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 5)) (tbV8 20) isCNF_zero hA1)
      hNA1 (memL_tail (termBelow_exF (tbV8 2) (tbV8 11)) (termBelow_andF (tbV8 16) (tbV8 18)) hG1 (memL_tail (termBelow_exF (tbV8 2) (tbV8 11)) (tbV8 9) (tbV8 4) hM2))
      (formOk_ex (termBelow_zero 800) (tbV8 2) (tbV8 11) hO2) hWb hI2
      (addOneLt_rep0 (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 3)) (tbV8 21)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 5)) (tbV8 20) hA2 hA1 hLtA2A1)
      hVAnd
    -- outer pEx (exF x (andF a' nb')) on G1 at α' = 4m+7 (4m+5+1 < 4m+7)
    refine useH (ltRwL _ (addSucc (.mul (.num 4) (.var 15)) (.num 5))
        (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 15)) (.num 6))) (ltSuccSelf _))) fun hLtA1A' => ?_
    have hD1 : TermBelow 800 _ := termBelow_tagT 4 (termBelow_pair4T (tbV8 2) (tbV8 11) (tbV8 8)
      (termBelow_tagT 3 (termBelow_pair4T (tbV8 16) (tbV8 18) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 16))) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 9))))))
    have hVEx2 := valid_ex paOracle (tbV8 0) (tbV8 2) (termBelow_andF (tbV8 10) (tbV8 12)) (tbV8 8) hD1
      hG1 (tbV8 19) (tbV8 20) (termBelow_andF (tbV8 16) (tbV8 18)) (tbV8 6) (tbV8 7)
      (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 7)) (tbV8 19) isCNF_zero hA')
      hNA' (memL_tail (termBelow_exF (tbV8 2) (termBelow_andF (tbV8 10) (tbV8 12))) (tbV8 9) (tbV8 4) hM1)
      (formOk_ex (termBelow_zero 800) (tbV8 2) (termBelow_andF (tbV8 10) (tbV8 12))
        (formOk_and (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 10) (tbV8 12) hO1 hO3))
      hWb (instF_and (tbV8 2) (tbV8 8) (tbV8 10) (tbV8 12) (tbV8 16) (tbV8 18) hI1 hI3)
      (addOneLt_rep0 (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 5)) (tbV8 20)
        (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 7)) (tbV8 19) hA1 hA' hLtA1A')
      hVEx1
    have hLtA'A := repeatOmegaO_zero_lt
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 7))
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 15)) (termBelow_num 800 8)) (tbV8 19) (tbV8 5) hA' hRep
      (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 15)) (.num 7))) (ltSuccSelf _))
    exact stepRes_intro paOracle (tbV8 0)
      (termBelow_tagT 4 (termBelow_pair4T (tbV8 2) (termBelow_andF (tbV8 10) (tbV8 12)) (tbV8 8) hD1))
      hG1 (tbV8 5) (tbV8 19) (tbV8 6) (tbV8 7) (tbV8 7)
      hVEx2 hLtA'A (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 5) (tbV8 7) hN)
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [906, 907, 908, 909, 910, 911, 912, 913, 914, 915]
    [p, tag, x, a, Γ, α, r, s, n, an] hClosed rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp [hp, htag, hx, ha, hG, hα, hr, hs, hn, han])
    (allBoundIn_imp (normLeP_boundIn _ _ _) (allBoundIn_imp (withinBoundP_boundIn _ _ _)
      (allBoundIn_imp (instF_boundIn _ _ _ _) (allBoundIn_imp (paAllDist_boundIn _ _ _ _ _ _ _ _) (stepRes_boundIn paOracle _ _ _ _ _)))))
  have hSub : ∀ {z : Nat} (_ : z < 820 ∨ 906 ≤ z) a0 a1 a2 a3 a4 a5 a6 a7 u,
      (paAllDist a0 a1 a2 a3 a4 a5 a6 a7).subst z u = paAllDist (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) (a6.subst z u) (a7.subst z u) := by
    intro z hz a0 a1 a2 a3 a4 a5 a6 a7 u
    have hzH : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
    have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | h <;> omega
    have hNot : z ∉ [ov0, ov1, ov2, ov3, ov4, ov5] := fun hm => by have := ov_ge (by decide) hm; rcases hz with h | h <;> omega
    simp (disch := first | omega | (apply hne; decide; decide)) only [paAllDist, tagAllDist,
      exList_subst_of_not_mem [ov0, ov1, ov2, ov3, ov4, ov5] _ hNot, form_subst_and, subst_le, Form.subst,
      tagT_subst, Code.pairT_subst, consT_subst, memL_subst hzH, formOk_subst hzH, negF_subst hzH,
      rankF_subst hzH, repeatOmegaO_subst hzH, ND.term_subst_num, Term.subst, if_neg]
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms,
    Form.subst, consT_subst, normLeP_subst, withinBoundP_subst, instF_subst, hSub, stepRes_subst paOracle,
    Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs, tb_sub_800 hn] at hi
  exact impE (impE (impE (impE hi hnorm) hwb) hinst) hleaf

/-- Clause 4 (`paAllVac`): `NotFreeFO x p_o` forces `an = a`, closing directly via `paLazyId a`. -/
theorem paOracle_allVac_step {Δ : List Form} {p tag x a Γ α r s n an : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hn : TermBelow 800 n) (han : TermBelow 800 an)
    (hnorm : Prov Δ (NormLeP p α s)) (hinst : Prov Δ (InstF x n a an))
    (hleaf : Prov Δ (paAllVac p tag x a Γ α r s)) :
    Prov Δ (StepRes paOracle p (consL an Γ) α r s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
      (.imp (NormLeP (.var 0) (.var 5) (.var 7))
      (.imp (InstF (.var 2) (.var 8) (.var 3) (.var 9))
      (.imp (paAllVac (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))
            (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)))))) := by
    refine allList_allI_nil _ _ (impI (impI (impI ?_)))
    have hCtx10 : CtxFreeBelow 10 [InstF (.var 2) (.var 8) (.var 3) (.var 9), NormLeP (.var 0) (.var 5) (.var 7)] :=
      ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (fun z hz => by rcases normLeP_freeVars (.var 0) (.var 5) (.var 7) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 10))
    have hG10 : AllFreeBelow 10 (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
      allFreeBelow_stepRes paOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    have hL10 : AllFreeBelow 10 (paAllVac (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) z
        ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inl hz)))))))) with h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    -- unpack paAllVac: 10=env, 11=p_o, 12=na, 13=k
    refine exE_list_fresh_head [ov0, ov1, ov2, ov3] [10, 11, 12, 13] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _) (allBoundIn_and (notFreeFO_boundIn _ _)
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _)
          (allBoundIn_and (rankF_boundIn _ _) (repeatOmegaO_boundIn _ _ _))))))))
      (fun y hy => ⟨ctxFreeBelow_fresh hCtx10 (by have := ov_ge (by decide) hy; omega), allFreeBelow_not_mem hG10 (by have := ov_ge (by decide) hy; omega)⟩)
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hG10 (by simp at hv; omega),
        allFreeBelow_not_mem hL10 (by simp at hv; omega)⟩) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and,
      Form.subst, tagAllVac, tagT_subst, Code.pairT_subst, envOk_subst, notFreeFO_subst, closeF_subst,
      memL_subst, rankF_subst, repeatOmegaO_subst, ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    refine withCtx 14 ?_ fun hCtx14 => ?_
    · exact ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_tagAllVac (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_envOk (termBelow_zero 14) (termBelow_var (by omega)))
        (allFreeBelow_and (allFreeBelow_horn notFreeFOBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_zero 14) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_num 14 1) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
          (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_zeroO 14)
            (termBelow_add (termBelow_mul (termBelow_num 14 4) (termBelow_var (by omega))) (termBelow_num 14 3))
            (termBelow_var (by omega)))))))))))
        (ctxFreeBelow_mono (by omega) hCtx10)
    -- 14 = α' (4k+2)
    refine exE1_low hv0 14 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)))
      (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx14 (allFreeBelow_mono (by omega) hG10)
      (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun _ => ?_
    simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    refine useH (weakHead assumeHead) fun hB => ?_
    refine useH (weakHead (weakHead assumeHead)) fun hInst => ?_
    refine useH (weakHead (weakHead (weakHead assumeHead))) fun hN => ?_
    have hEo := andEL (andER hB)
    have hNf := andEL (andER (andER hB))
    have hC0 := andEL (andER (andER (andER hB)))
    have hC1 := andEL (andER (andER (andER (andER hB))))
    have hMemNa := andEL (andER (andER (andER (andER (andER hB)))))
    have hRk := andEL (andER (andER (andER (andER (andER (andER hB))))))
    have hRep := andER (andER (andER (andER (andER (andER (andER hB))))))
    -- an = a via closeF_notFreeFO + instF_closeF + closeF_notFreeFO + closeF_unique
    have hC0Var := closeF_notFreeFO (tbV8 2) (tbV8 11) (termBelow_zero 800) (tbV8 10)
      (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10)) (tbV8 3)
      hNf (envAgreeExcept_symm (tbV8 2) (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10)) (tbV8 10)
        (envAgreeExcept_of_bindVar (tbV8 2) (tbV8 10))) hC0
    have hC0Val := instF_closeF (termBelow_zero 800) (tbV8 2) (tbV8 10) (tbV8 8) (tbV8 11) (tbV8 3) (tbV8 9) hC0Var hInst
    have hC0An := closeF_notFreeFO (tbV8 2) (tbV8 11) (termBelow_zero 800)
      (termBelow_consL (termBelow_bindVal (tbV8 2) (tbV8 8)) (tbV8 10)) (tbV8 10) (tbV8 9)
      hNf (envAgreeExcept_of_bindVal (tbV8 2) (tbV8 8) (tbV8 10)) hC0Val
    have hAnEq := closeF_unique (termBelow_zero 800) (tbV8 10) (tbV8 11) (tbV8 9) (tbV8 3) hC0An hC0
    have hNA' := normLeP_repeatOmegaO_zero (tbV8 0) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 3)) (tbV8 5)
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)) (tbV8 14) (tbV8 7)
      hN hRep assumeHead (addLeAddL (.mul (.num 4) (.var 13)) (numLe (m := 2) (n := 3) (by omega)))
    have hLtA' := repeatOmegaO_zero_lt
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2))
      (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 3)) (tbV8 14) (tbV8 5) assumeHead hRep
      (ltRwR _ (eqSymm (addSucc (.mul (.num 4) (.var 13)) (.num 2))) (ltSuccSelf _))
    have hV := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 3)) (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 14) (tbV8 6) (tbV8 7)
      (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 13)) (termBelow_num 800 2)) (tbV8 14) isCNF_zero assumeHead)
      hNA' (paOracle_lazyLeaf_id (tbV8 3) (tbV8 12) (tbV8 13) (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 14)
        (closeF_formOk (termBelow_zero 800) (tbV8 10) (tbV8 11) (tbV8 3) (termBelow_zero 800) hC0 hEo)
        (negF_closeF (tbV8 10) (tbV8 11) (tbV8 3) (tbV8 12) hC0 hC1)
        (memL_congr (tbV8 9) (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 3) (termBelow_consL (tbV8 9) (tbV8 4))
          hAnEq (eqRefl _) (memL_head (tbV8 9) (tbV8 4)))
        (memL_tail (tbV8 12) (tbV8 9) (tbV8 4) hMemNa) hRk assumeHead)
    exact stepRes_intro paOracle (tbV8 0) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 3)))
      (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (tbV8 14) (tbV8 6) (tbV8 7) (tbV8 7)
      hV hLtA' (leRefl _) (stepBoundP_refl_of_normLeP (tbV8 0) (tbV8 5) (tbV8 7) hN)
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [906, 907, 908, 909, 910, 911, 912, 913, 914, 915]
    [p, tag, x, a, Γ, α, r, s, n, an] hClosed rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp [hp, htag, hx, ha, hG, hα, hr, hs, hn, han])
    (allBoundIn_imp (normLeP_boundIn _ _ _) (allBoundIn_imp (instF_boundIn _ _ _ _)
      (allBoundIn_imp (paAllVac_boundIn _ _ _ _ _ _ _ _) (stepRes_boundIn paOracle _ _ _ _ _))))
  have hSub : ∀ {z : Nat} (_ : z < 820 ∨ 906 ≤ z) a0 a1 a2 a3 a4 a5 a6 a7 u,
      (paAllVac a0 a1 a2 a3 a4 a5 a6 a7).subst z u = paAllVac (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) (a6.subst z u) (a7.subst z u) := by
    intro z hz a0 a1 a2 a3 a4 a5 a6 a7 u
    have hzH : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
    have hzFb0 : z ≠ fb0 := by rcases hz with h | h <;> omega
    have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | h <;> omega
    have hNot : z ∉ [ov0, ov1, ov2, ov3] := fun hm => by have := ov_ge (by decide) hm; rcases hz with h | h <;> omega
    simp (disch := first | omega | (apply hne; decide; decide)) only [paAllVac, tagAllVac,
      exList_subst_of_not_mem [ov0, ov1, ov2, ov3] _ hNot, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      envOk_subst hzFb0 hzH, notFreeFO_subst hzH, closeF_subst hzH, memL_subst hzH, rankF_subst hzH,
      repeatOmegaO_subst hzH, ND.term_subst_num, Term.subst, if_neg]
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms,
    Form.subst, consT_subst, normLeP_subst, instF_subst, hSub, stepRes_subst paOracle, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs, tb_sub_800 hn] at hi
  exact impE (impE (impE hi hnorm) hinst) hleaf

/-- Clause 5 (`paAllInd`): zero-cut finite induction chain of length `n` at height `3*n + 4*k + 2 < ω`
    with bumped scale `s' = s + 3*n`. -/
theorem paOracle_allInd_step {Δ : List Form} {p tag x a Γ α r s n an : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hn : TermBelow 800 n) (han : TermBelow 800 an)
    (hwb : Prov Δ (WithinBoundP p s n)) (hinst : Prov Δ (InstF x n a an))
    (hleaf : Prov Δ (paAllInd p tag x a Γ α r s)) :
    Prov Δ (StepRes paOracle p (consL an Γ) α r s) := by
  have hClosed : Derives (allList [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
      (.imp (WithinBoundP (.var 0) (.var 7) (.var 8))
      (.imp (InstF (.var 2) (.var 8) (.var 3) (.var 9))
      (.imp (paAllInd (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7))
            (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)))))) := by
    refine allList_allI_nil _ _ (impI (impI (impI ?_)))
    have hCtx10 : CtxFreeBelow 10 [InstF (.var 2) (.var 8) (.var 3) (.var 9), WithinBoundP (.var 0) (.var 7) (.var 8)] :=
      ctxFreeBelow_cons (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (ctxFreeBelow_cons (fun z hz => by rcases withinBoundP_freeVars (.var 0) (.var 7) (.var 8) z hz with h | h | h <;> simp [Term.vars] at h <;> omega) (ctxFreeBelow_nil 10))
    have hG10 : AllFreeBelow 10 (StepRes paOracle (.var 0) (consL (.var 9) (.var 4)) (.var 5) (.var 6) (.var 7)) :=
      allFreeBelow_stepRes paOracle (termBelow_var (by omega)) (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega)))
        (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))
    have hL10 : AllFreeBelow 10 (paAllInd (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)) := fun z hz => by
      rcases paAllLeaf_freeVars (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) z
        ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr ((mem_freeVars_or _ _).mpr (Or.inr hz)))))))) with h | h | h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
    -- unpack paAllInd: 10=env, 11=p_o, 12=r_o, 13=na, 14=nr, 15=na0, 16=k, 17=ctx, 18=cap
    refine exE_list_fresh_head [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8] [10, 11, 12, 13, 14, 15, 16, 17, 18]
      rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
        (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (closeF_boundIn _ _ _ _)
        (allBoundIn_and (safeSubstO_boundIn _ _ _) (allBoundIn_and (substFO_boundIn _ _ _ _) (allBoundIn_and (instF_boundIn _ _ _ _)
        (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (memL_boundIn _ _) (allBoundIn_and (rankF_boundIn _ _)
          (allBoundIn_and (allBoundIn_lt _ _ _ _) (allBoundIn_eq _ _ _ _))))))))))))))
      (fun y hy => ⟨ctxFreeBelow_fresh hCtx10 (by have := ov_ge (by decide) hy; omega), allFreeBelow_not_mem hG10 (by have := ov_ge (by decide) hy; omega)⟩)
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx10 (by simp at hv; omega), allFreeBelow_not_mem hG10 (by simp at hv; omega),
        allFreeBelow_not_mem hL10 (by simp at hv; omega)⟩) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, subst_le,
      Form.subst, tagAllInd, tagT_subst, Code.pairT_subst, consT_subst,
      envOk_subst, closeF_subst, safeSubstO_subst, substFO_subst, instF_subst, memL_subst, rankF_subst,
      ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    -- Context has free vars < 19.
    refine withCtx 19 ?_ fun hCtx19 => ?_
    · exact ctxFreeBelow_cons
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_tagAllInd (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_envOk (termBelow_zero 19) (termBelow_var (by omega)))
        (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_zero 19) (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_num 19 1) (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn closeFBody_valid (termBelow_pair4T (termBelow_num 19 1) (termBelow_consL (termBelow_bindVar (termBelow_var (by omega))) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_tsO (termBelow_tvO (termBelow_var (by omega)))) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn substFOBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_tsO (termBelow_tvO (termBelow_var (by omega)))) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_zero 19) (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn memLBody_valid (termBelow_pairT (termBelow_exF (termBelow_var (by omega)) (termBelow_andF (termBelow_var (by omega)) (termBelow_var (by omega)))) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_horn rankFBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
        (allFreeBelow_and (allFreeBelow_le (termBelow_add (termBelow_mul (termBelow_num 19 4) (termBelow_var (by omega))) (termBelow_num 19 4)) (termBelow_var (by omega)))
          (allFreeBelow_eq (termBelow_var (by omega)) (termBelow_omegaO 19)))))))))))))))
        (ctxFreeBelow_mono (by omega) hCtx10)
    let s' : Term := .add (.var 7) (.mul (.num 3) (.var 8))
    let cnt : Term → Term := fun t => .add (.add (.mul (.num 3) t) (.mul (.num 4) (.var 16))) (.num 2)
    let Qbody : Term → Form := fun t =>
      exList [hv0, hv1, hv2]
        (.and (InstF (.var 2) t (.var 3) (.var hv0))
        (.and (RepeatOmegaO zeroO (cnt t) (.var hv1))
              (Valid paOracle (.var 0) (.var hv2) (consL (.var hv0) (.var 4)) (.var hv1) (.var 6) s')))
    let Q : Form := .imp (.le (.var 20) (.var 8)) (Qbody (.var 20))
    have hQBody_bound : ∀ t, AllBoundIn 800 906 (Qbody t) := fun t =>
      exList_boundIn [hv0, hv1, hv2] (by decide)
        (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (valid_boundIn paOracle _ _ _ _ _ _)))
    have hQBody_free : ∀ {N : Nat} {t : Term}, 19 ≤ N → TermBelow N t → AllFreeBelow N (Qbody t) := fun {N} {t} h19 ht z hz => by
      rcases exList_freeVars_sub [hv0, hv1, hv2] _ z hz with ⟨hb, hnot⟩
      have hne : z ≠ hv0 ∧ z ≠ hv1 ∧ z ≠ hv2 := ⟨fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp), fun h => hnot (h ▸ by simp)⟩
      simp only [Form.and, Form.freeVars, List.mem_append] at hb
      rcases hb with h1 | (h2 | h3)
      · have := (pair4T_vars (.var 2) t (.var 3) (.var hv0) z).mp (hornDerivable_freeVars instFBody_valid _ z h1)
        simp only [Term.vars, List.mem_singleton] at this
        rcases this with rfl | ht' | rfl | h0; omega; exact ht z ht'; omega; exact absurd h0 hne.1
      · have := (pair3T_vars zeroO (cnt t) (.var hv1) z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h2)
        simp only [cnt, Term.vars, List.mem_append, List.mem_singleton, List.not_mem_nil] at this
        rcases this with h0 | (((h0 | ht') | (h0 | rfl)) | h0) | h1 <;>
          (try cases h0); (try exact ht z ht'); (try omega); exact absurd h1 hne.2.1
      · have hsN : TermBelow N s' := termBelow_add (termBelow_var (by omega)) (termBelow_mul (termBelow_num N 3) (termBelow_var (by omega)))
        have := (validTuple_vars (.var 0) (.var hv2) (consL (.var hv0) (.var 4)) (.var hv1) (.var 6) s' z).mp
          (hornDerivable_freeVars (validBody_valid paOracle) _ z h3)
        simp only [consL, consT, pairT_vars, Term.vars, List.mem_singleton] at this
        rcases this with rfl | h2 | (h0 | rfl) | h1 | rfl | hs'
        · omega
        · exact absurd h2 hne.2.2
        · exact absurd h0 hne.1
        · omega
        · exact absurd h1 hne.2.1
        · omega
        · exact hsN z hs'
    have hQSubst : ∀ u, Q.subst 20 u = .imp (.le u (.var 8)) (Qbody u) := fun u => by
      simp (disch := first | omega | decide | (left; omega)) only [Q, Qbody, cnt, s', Form.subst, subst_le,
        exList_subst_of_not_mem (z := 20) [hv0, hv1, hv2] _ (by decide), form_subst_and, consT_subst,
        instF_subst, repeatOmegaO_subst, valid_subst paOracle, ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    -- Helper: for any m ≤ n, cnt m ≤ s' + (cap + 4)
    have hCntBound : ∀ {Δ' : List Form} {t : Term},
        Prov Δ' (.le t (.var 8)) →
        Prov Δ' (.le (.add (.mul (.num 4) (.var 16)) (.num 4)) (.var 18)) →
        Prov Δ' (.le (cnt t) (.add s' (.add (.var 18) (.num 4)))) := fun {Δ'} {t} htle hkle => by
      have h1 := addLeAddR (.mul (.num 4) (.var 16)) (mulLeMulL (.num 3) htle)
      have h2 := addLeAddR (.num 2) h1
      have h3 : Prov Δ' _ := leTransCtx (addLeAddL (.add (.mul (.num 3) (.var 8)) (.mul (.num 4) (.var 16))) (numLe (m := 2) (n := 4) (by omega)))
        (leOfEq (addAssoc (.mul (.num 3) (.var 8)) (.mul (.num 4) (.var 16)) (.num 4)))
      have h4 := addLeAddL (.mul (.num 3) (.var 8)) hkle
      have h5 := leTransCtx h4 (addLeAddR (.var 18) (rightLeAdd (.var 7) (.mul (.num 3) (.var 8))))
      have h6 := leTransCtx h5 (addLeAddL s' (leftLeAdd (.var 18) (.num 4)))
      exact leTransCtx (leTransCtx h2 h3) h6
    -- Run indOnTerm 20 (.var 8) Q
    refine useH (a := Q.subst 20 (.var 8)) ?_ fun hAtN => ?_
    · refine indOnTerm 20 (.var 8) Q (ctxFreeBelow_fresh hCtx19 (by omega))
        (safe_of_boundIn_below (allBoundIn_imp (allBoundIn_lt _ _ _ _) (hQBody_bound _)) (tbV8 8)) ?_ ?_
      · -- Base case m = 0
        rw [hQSubst .zero]; refine impI ?_
        refine withCtx 20 ?_ fun hCtx20 => ?_
        · exact ctxFreeBelow_cons (allFreeBelow_le (termBelow_zero 20) (termBelow_var (by omega))) (ctxFreeBelow_mono (by omega) hCtx19)
        refine useH (weakHead assumeHead) fun hB => ?_
        have hEo := andEL (andER (andER hB))
        have hC0 := andEL (andER (andER (andER hB)))
        have hOkA := closeF_formOk (termBelow_zero 800) (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10))
          (tbV8 11) (tbV8 3) (termBelow_consL (tbV8 2) (termBelow_zero 800)) hC0
          (envOk_bindVar (termBelow_zero 800) (tbV8 2) (tbV8 10) hEo)
        -- 21 = a0, 22 = β0 (cnt 0)
        refine exE1_low fb2 21 (instF_total (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 2) (termBelow_zero 800) hOkA)
          (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _)
          (ctxFreeBelow_mono (by omega) hCtx20) (hQBody_free (by omega) (termBelow_zero 21))
          (allFreeBelow_ex fun z hz => by have := (pair4T_vars (.var 2) .zero (.var 3) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl | rfl <;> (try exact Or.inr (by omega)); exact Or.inl rfl) fun hCtx22 => ?_
        simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx22 ⊢
        refine exE1_low hv0 22 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (termBelow_zero 800)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2)))
          (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx22 (hQBody_free (by omega) (termBelow_zero 22))
          (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_add (termBelow_mul (termBelow_num _ 3) (termBelow_zero _)) (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega)))) (termBelow_num _ 2))) fun _ => ?_
        simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
        -- 0:β0, 1:a0, 2:0≤n, 3:AllInd
        refine useH (weakHead (weakHead (weakHead assumeHead))) fun hB => ?_
        refine useH (weakHead assumeHead) fun hI0 => ?_
        refine useH assumeHead fun hRep0 => ?_
        have hEp := andEL (andER hB)
        have hEo := andEL (andER (andER hB))
        have hC0 := andEL (andER (andER (andER hB)))
        have hC1 := andEL (andER (andER (andER (andER hB))))
        have hINa0 := andEL (andER (andER (andER (andER (andER (andER (andER (andER hB))))))))
        have hMNa0 := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER hB)))))))))
        have hRk := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB)))))))))))
        have hKle := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB))))))))))))
        refine useH (congrAddL (.num 2) (eqTrans (congrAddL (.mul (.num 4) (.var 16)) (mulZero (.num 3))) (zeroAdd _))) fun hCnt0Eq => ?_
        have hRep0' := repeatOmegaO_congr (termBelow_zeroO 800)
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (termBelow_zero 800)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2))
          (tbV8 22) (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 16)) (termBelow_num 800 2)) (tbV8 22)
          (eqRefl _) hCnt0Eq (eqRefl _) hRep0
        have hN0 := normLeP_repeatOmegaO_zero_of_pair (tbV8 0) (tbV8 17) (tbV8 18)
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (termBelow_zero 800)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2))
          (tbV8 22) (termBelow_add (tbV8 7) (termBelow_mul (termBelow_num 800 3) (tbV8 8)))
          hEp hRep0 (hCntBound (zeroLe (.var 8)) hKle)
        have hOkA0 := instF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 2) (termBelow_zero 800) (termBelow_zero 800) (tbV8 21)
          (closeF_formOk (termBelow_zero 800) (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10))
            (tbV8 11) (tbV8 3) (termBelow_consL (tbV8 2) (termBelow_zero 800)) hC0
            (envOk_bindVar (termBelow_zero 800) (tbV8 2) (tbV8 10) hEo))
          (subL_refl (termBelow_consL (tbV8 2) (termBelow_zero 800))) hI0
        have hNegA0 := instF_negF (tbV8 3) (tbV8 13) (tbV8 2) (termBelow_zero 800) (tbV8 21) (tbV8 15)
          (negF_closeF (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10)) (tbV8 11) (tbV8 3) (tbV8 13) hC0 hC1) hI0 hINa0
        have hRkA0 := instF_rankF (tbV8 3) (tbV8 16) (tbV8 2) (termBelow_zero 800) (tbV8 21) hRk hI0
        have hV0 := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 21)) (termBelow_consL (tbV8 21) (tbV8 4))
          (tbV8 22) (tbV8 6) (termBelow_add (tbV8 7) (termBelow_mul (termBelow_num 800 3) (tbV8 8)))
          (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 16)) (termBelow_num 800 2)) (tbV8 22) isCNF_zero hRep0')
          hN0 (paOracle_lazyLeaf_id (tbV8 21) (tbV8 15) (tbV8 16) (termBelow_consL (tbV8 21) (tbV8 4)) (tbV8 22)
            hOkA0 hNegA0 (memL_head (tbV8 21) (tbV8 4)) (memL_tail (tbV8 15) (tbV8 21) (tbV8 4) hMNa0) hRkA0 hRep0')
        refine exI_list_b [hv0, hv1, hv2] [.var 21, .var 22, pLazy (tagLazyId (.var 21))] _ rfl (by decide) (by decide)
          (by simp [tbV8, termBelow_tagT, termBelow_tagLazyId])
          (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (valid_boundIn paOracle _ _ _ _ _ _))) ?_
        simp (disch := first | omega | (left; omega)) only [substTerms, form_subst_and, consT_subst,
          instF_subst, repeatOmegaO_subst, valid_subst paOracle, Term.subst, ↓reduceIte, if_neg]
        exact andI hI0 (andI hRep0 hV0)
      · -- Step case m → succ m (var 20 = m)
        rw [hQSubst (.succ (.var 20))]; refine impI ?_
        -- Context: 0:(succ m ≤ n), 1:Q(m), 2:AllInd, 3:InstA, 4:Wb
        refine withCtx 21 ?_ fun hCtx21 => ?_
        · exact ctxFreeBelow_cons (allFreeBelow_le (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)))
            (ctxFreeBelow_cons (allFreeBelow_imp (allFreeBelow_le (termBelow_var (by omega)) (termBelow_var (by omega)))
              (hQBody_free (by omega) (termBelow_var (by omega)))) (ctxFreeBelow_mono (by omega) hCtx19))
        have hGoal21 : AllFreeBelow 21 (Qbody (.succ (.var 20))) := hQBody_free (by omega) (termBelow_succ (termBelow_var (by omega)))
        -- Apply IH Q(m) using m ≤ succ m ≤ n, unpack [hv0,hv1,hv2] → [21=am, 22=βm, 23=hm]
        refine cut (impE (weakHead assumeHead) (leTransCtx (leOfLt (ltSuccSelf (.var 20))) assumeHead)) ?_
        refine exE_list_fresh_head [hv0, hv1, hv2] [21, 22, 23] rfl (by decide) (by decide) (by decide) (by decide)
          (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (valid_boundIn paOracle _ _ _ _ _ _)))
          (fun y hy => ⟨ctxFreeBelow_fresh hCtx21 (by have := hv_ge (by decide) hy; omega), allFreeBelow_not_mem hGoal21 (by have := hv_ge (by decide) hy; omega)⟩)
          (fun v hv => ⟨ctxFreeBelow_fresh hCtx21 (by simp at hv; omega), allFreeBelow_not_mem hGoal21 (by simp at hv; omega),
            allFreeBelow_not_mem (hQBody_free (N := 21) (by omega) (termBelow_var (by omega))) (by simp at hv; omega)⟩) ?_
        simp (disch := first | omega | (left; omega)) only [substVars, cnt, s', form_subst_and, consT_subst,
          instF_subst, repeatOmegaO_subst, valid_subst paOracle, ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
        refine withCtx 24 ?_ fun hCtx24 => ?_
        · exact ctxFreeBelow_cons
            (allFreeBelow_and (allFreeBelow_horn instFBody_valid (termBelow_pair4T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega))))
            (allFreeBelow_and (allFreeBelow_horn repeatOmegaBody_valid (termBelow_pair3T (termBelow_zeroO 24)
              (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 24 3) (termBelow_var (by omega))) (termBelow_mul (termBelow_num 24 4) (termBelow_var (by omega)))) (termBelow_num 24 2))
              (termBelow_var (by omega))))
              (allFreeBelow_horn (validBody_valid paOracle) (termBelow_validTuple (termBelow_var (by omega)) (termBelow_var (by omega))
                (termBelow_consL (termBelow_var (by omega)) (termBelow_var (by omega))) (termBelow_var (by omega)) (termBelow_var (by omega))
                (termBelow_add (termBelow_var (by omega)) (termBelow_mul (termBelow_num 24 3) (termBelow_var (by omega))))))))
            (ctxFreeBelow_mono (by omega) hCtx21)
        -- Allocate: 24=a1 (InstF x (succ m) a), 25=nr_m (InstF x m nr), 26=βmid (3m+4k+3), 27=βid (4k+2), 28=βnext (cnt (succ m))
        refine useH (weakHead (weakHead (weakHead assumeHead))) fun hB => ?_
        have hEo := andEL (andER (andER hB))
        have hC0 := andEL (andER (andER (andER hB)))
        have hC2 := andEL (andER (andER (andER (andER (andER hB)))))
        have hOkA := closeF_formOk (termBelow_zero 800) (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10))
          (tbV8 11) (tbV8 3) (termBelow_consL (tbV8 2) (termBelow_zero 800)) hC0 (envOk_bindVar (termBelow_zero 800) (tbV8 2) (tbV8 10) hEo)
        have hOkNr := closeF_formOk (termBelow_num 800 1) (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10))
          (tbV8 12) (tbV8 14) (termBelow_consL (tbV8 2) (termBelow_zero 800)) hC2 (envOk_bindVar (termBelow_zero 800) (tbV8 2) (tbV8 10) hEo)
        refine exE1_low fb2 24 (instF_total (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 2) (termBelow_succ (tbV8 20)) hOkA)
          (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _) hCtx24 (allFreeBelow_mono (by omega) hGoal21)
          (allFreeBelow_ex fun z hz => by have := (pair4T_vars (.var 2) (.succ (.var 20)) (.var 3) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl | rfl | rfl <;> (try exact Or.inr (by omega)); exact Or.inl rfl) fun hCtx25 => ?_
        simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx25 ⊢
        refine exE1_low fb2 25 (instF_total (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 14) (tbV8 2) (tbV8 20) (weakHead hOkNr))
          (by omega) ⟨by omega, by omega⟩ (instF_boundIn _ _ _ _) hCtx25 (allFreeBelow_mono (by omega) hGoal21)
          (allFreeBelow_ex fun z hz => by have := (pair4T_vars (.var 2) (.var 20) (.var 14) (.var fb2) z).mp (hornDerivable_freeVars instFBody_valid _ z hz); simp [Term.vars] at this; rcases this with rfl | rfl | rfl | rfl <;> (try exact Or.inr (by omega)); exact Or.inl rfl) fun hCtx26 => ?_
        simp (disch := omega) only [instF_subst (z := fb2) (Or.inl (by omega)), Term.subst, ↓reduceIte, if_neg] at hCtx26 ⊢
        refine exE1_low hv0 26 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 20)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 3)))
          (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx26 (allFreeBelow_mono (by omega) hGoal21)
          (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_add (termBelow_mul (termBelow_num _ 3) (termBelow_var (by omega))) (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega)))) (termBelow_num _ 3))) fun hCtx27 => ?_
        simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx27 ⊢
        refine exE1_low hv0 27 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 16)) (termBelow_num 800 2)))
          (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx27 (allFreeBelow_mono (by omega) hGoal21)
          (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega))) (termBelow_num _ 2))) fun hCtx28 => ?_
        simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg] at hCtx28 ⊢
        refine exE1_low hv0 28 (repeatOmegaO_total (termBelow_zeroO 800) (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (termBelow_succ (tbV8 20))) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2)))
          (by omega) ⟨by omega, by omega⟩ (repeatOmegaO_boundIn _ _ _) hCtx28 (allFreeBelow_mono (by omega) hGoal21)
          (allFreeBelow_ex_repeatOmegaO_zero (termBelow_add (termBelow_add (termBelow_mul (termBelow_num _ 3) (termBelow_succ (termBelow_var (by omega)))) (termBelow_mul (termBelow_num _ 4) (termBelow_var (by omega)))) (termBelow_num _ 2))) fun _ => ?_
        simp (disch := omega) only [repeatOmegaO_subst (x := hv0) (Or.inl (by omega)), ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
        -- Context stack: 0:βnext, 1:βid, 2:βmid, 3:nr_m, 4:a1, 5:IH-tuple, 6:succ m ≤ n, 7:Q(m), 8:AllInd, 9:InstA, 10:Wb
        refine useH (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead))))) fun hIH => ?_
        refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))) fun hSmLe => ?_
        refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))) fun hB => ?_
        refine useH (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead (weakHead assumeHead)))))))))) fun hWb => ?_
        refine useH (weakHead (weakHead (weakHead (weakHead assumeHead)))) fun hIa1 => ?_
        refine useH (weakHead (weakHead (weakHead assumeHead))) fun hInrm => ?_
        refine useH (weakHead (weakHead assumeHead)) fun hBmid => ?_
        refine useH (weakHead assumeHead) fun hBid => ?_
        refine useH assumeHead fun hBnext => ?_
        have hIam := andEL hIH
        have hBm := andEL (andER hIH)
        have hVm := andER (andER hIH)
        have hEp := andEL (andER hB)
        have hEo := andEL (andER (andER hB))
        have hC0 := andEL (andER (andER (andER hB)))
        have hC2 := andEL (andER (andER (andER (andER (andER hB)))))
        have hSS := andEL (andER (andER (andER (andER (andER (andER hB))))))
        have hSF := andEL (andER (andER (andER (andER (andER (andER (andER hB)))))))
        have hMEx := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB))))))))))
        have hRk := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB)))))))))))
        have hKle := andEL (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB))))))))))))
        -- Key fact: NegF a1 nr_m via closeF_substFO + envEq_shadow_val_val + negF_closeF
        have hClA1 := instF_closeF (termBelow_zero 800) (tbV8 2) (tbV8 10) (termBelow_succ (tbV8 20)) (tbV8 11) (tbV8 3) (tbV8 24) hC0 hIa1
        have hClNrm := instF_closeF (termBelow_num 800 1) (tbV8 2) (tbV8 10) (tbV8 20) (tbV8 12) (tbV8 14) (tbV8 25) hC2 hInrm
        have hClPSh := impE (andER (closeF_substFO (tbV8 2) (termBelow_tsO (termBelow_tvO (tbV8 2))) (tbV8 11) (tbV8 12)
          (termBelow_num 800 1) (termBelow_consL (termBelow_bindVal (tbV8 2) (tbV8 20)) (tbV8 10))
          (termBelow_succ (tbV8 20)) (tbV8 25) hSF hSS
          (closeT_ts (termBelow_consL (termBelow_bindVal (tbV8 2) (tbV8 20)) (tbV8 10))
            (termBelow_tvO (tbV8 2)) (termBelow_constF (tbV8 20)) (termBelow_constF (termBelow_succ (tbV8 20)))
            (foldSucc_const (tbV8 20))
            (closeT_tv_val (termBelow_consL (termBelow_bindVal (tbV8 2) (tbV8 20)) (tbV8 10)) (tbV8 2) (tbV8 20)
              (lookupEnv_bindVal_eq (tbV8 2) (tbV8 20) (tbV8 10)))))) hClNrm
        have hClP1 := closeF_envEq (termBelow_num 800 1)
          (termBelow_consL (termBelow_bindVal (tbV8 2) (termBelow_succ (tbV8 20))) (termBelow_consL (termBelow_bindVal (tbV8 2) (tbV8 20)) (tbV8 10)))
          (termBelow_consL (termBelow_bindVal (tbV8 2) (termBelow_succ (tbV8 20))) (tbV8 10))
          (tbV8 11) (tbV8 25) (envEq_shadow_val_val (tbV8 2) (termBelow_succ (tbV8 20)) (tbV8 20) (tbV8 10)) hClPSh
        have hNegA1 := negF_closeF (termBelow_consL (termBelow_bindVal (tbV8 2) (termBelow_succ (tbV8 20))) (tbV8 10))
          (tbV8 11) (tbV8 24) (tbV8 25) hClA1 hClP1
        -- FormOk and RankF
        have hOkA := closeF_formOk (termBelow_zero 800) (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10))
          (tbV8 11) (tbV8 3) (termBelow_consL (tbV8 2) (termBelow_zero 800)) hC0 (envOk_bindVar (termBelow_zero 800) (tbV8 2) (tbV8 10) hEo)
        have hOkNr := closeF_formOk (termBelow_num 800 1) (termBelow_consL (termBelow_bindVar (tbV8 2)) (tbV8 10))
          (tbV8 12) (tbV8 14) (termBelow_consL (tbV8 2) (termBelow_zero 800)) hC2 (envOk_bindVar (termBelow_zero 800) (tbV8 2) (tbV8 10) hEo)
        have hOkAm := instF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 2) (tbV8 20) (termBelow_zero 800) (tbV8 21)
          hOkA (subL_refl (termBelow_consL (tbV8 2) (termBelow_zero 800))) hIam
        have hOkA1 := instF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 2) (termBelow_succ (tbV8 20)) (termBelow_zero 800) (tbV8 24)
          hOkA (subL_refl (termBelow_consL (tbV8 2) (termBelow_zero 800))) hIa1
        have hOkNrm := instF_formOk (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 14) (tbV8 2) (tbV8 20) (termBelow_zero 800) (tbV8 25)
          hOkNr (subL_refl (termBelow_consL (tbV8 2) (termBelow_zero 800))) hInrm
        -- NormLeP for βnext, βmid, βid at s'
        have hs' : TermBelow 800 s' := termBelow_add (tbV8 7) (termBelow_mul (termBelow_num 800 3) (tbV8 8))
        have hNnext := normLeP_repeatOmegaO_zero_of_pair (tbV8 0) (tbV8 17) (tbV8 18)
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (termBelow_succ (tbV8 20))) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2))
          (tbV8 28) hs' hEp hBnext (hCntBound hSmLe hKle)
        have hMidLtNext : ∀ {Δ' : List Form}, Prov Δ' (.lt (.succ (.add (.add (.mul (.num 3) (.var 20)) (.mul (.num 4) (.var 16))) (.num 3))) (cnt (.succ (.var 20)))) :=
          ltRwR _ (eqSymm (ind_ord_step_eq (.var 20) (.var 16))) (ltSuccSelf _)
        have hNmid := normLeP_repeatOmegaO_zero (tbV8 0)
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (termBelow_succ (tbV8 20))) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2))
          (tbV8 28)
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 20)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 3))
          (tbV8 26) hs' hNnext hBnext hBmid (leOfLt (ltTransCtx (ltSuccSelf _) hMidLtNext))
        have hIdLtMid : ∀ {Δ' : List Form}, Prov Δ' (.lt (.add (.mul (.num 4) (.var 16)) (.num 2))
            (.add (.add (.mul (.num 3) (.var 20)) (.mul (.num 4) (.var 16))) (.num 3))) :=
          ltOfLeLt (addLeAddR (.num 2) (rightLeAdd (.mul (.num 3) (.var 20)) (.mul (.num 4) (.var 16))))
            (ltRwR _ (eqSymm (addSucc (.add (.mul (.num 3) (.var 20)) (.mul (.num 4) (.var 16))) (.num 2))) (ltSuccSelf _))
        have hNid := normLeP_repeatOmegaO_zero (tbV8 0)
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 20)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 3))
          (tbV8 26) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 16)) (termBelow_num 800 2)) (tbV8 27) hs'
          hNmid hBmid hBid (leOfLt hIdLtMid)
        -- Sequents: G1 = consL a1 Γ, G2 = consL (andF am nr_m) G1
        let G1 : Term := consL (.var 24) (.var 4)
        let G2 : Term := consL (andF (.var 21) (.var 25)) G1
        have hG1 : TermBelow 800 G1 := termBelow_consL (tbV8 24) (tbV8 4)
        have hG2 : TermBelow 800 G2 := termBelow_consL (termBelow_andF (tbV8 21) (tbV8 25)) hG1
        -- Weakening IH hm from (consL am Γ) to (consL am G2)
        have hSubG : ∀ {Δ' : List Form}, Prov Δ' (SubL (consL (.var 21) (.var 4)) (consL (.var 21) G2)) :=
          subL_cons (tbV8 21) (tbV8 4) (termBelow_consL (tbV8 21) hG2) (memL_head (tbV8 21) hG2)
            (subL_cons_right (tbV8 21) (tbV8 4) hG2
              (subL_cons_right (termBelow_andF (tbV8 21) (tbV8 25)) (tbV8 4) hG1
                (subL_cons_right (tbV8 24) (tbV8 4) (tbV8 4) (subL_refl (tbV8 4)))))
        have hVmW := valid_weak paOracle (tbV8 0) (tbV8 23) (termBelow_consL (tbV8 21) (tbV8 4))
          (termBelow_consL (tbV8 21) hG2) (tbV8 22) (tbV8 6) hs' hSubG hVm
        -- Right premise: pLazy (tagLazyId a1) on consL nr_m G2 at βid
        have hVId := valid_lazy paOracle (tbV8 0) (termBelow_tagLazyId (tbV8 24)) (termBelow_consL (tbV8 25) hG2) (tbV8 27) (tbV8 6) hs'
          (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 16)) (termBelow_num 800 2)) (tbV8 27) isCNF_zero hBid)
          hNid (paOracle_lazyLeaf_id (tbV8 24) (tbV8 25) (tbV8 16) (termBelow_consL (tbV8 25) hG2) (tbV8 27)
            hOkA1 hNegA1
            (memL_tail (tbV8 24) (tbV8 25) hG2 (memL_tail (tbV8 24) (termBelow_andF (tbV8 21) (tbV8 25)) hG1 (memL_head (tbV8 24) (tbV8 4))))
            (memL_head (tbV8 25) hG2) (instF_rankF (tbV8 3) (tbV8 16) (tbV8 2) (termBelow_succ (tbV8 20)) (tbV8 24) hRk hIa1) hBid)
        -- Combine with pAnd at βmid
        have hLtBmMid := repeatOmegaO_zero_lt
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 20)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2))
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 20)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 3))
          (tbV8 22) (tbV8 26) hBm hBmid
          (ltRwR _ (eqSymm (addSucc (.add (.mul (.num 3) (.var 20)) (.mul (.num 4) (.var 16))) (.num 2))) (ltSuccSelf _))
        have hLtIdMid := repeatOmegaO_zero_lt
          (termBelow_add (termBelow_mul (termBelow_num 800 4) (tbV8 16)) (termBelow_num 800 2))
          (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 20)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 3))
          (tbV8 27) (tbV8 26) hBid hBmid hIdLtMid
        have hVAnd := valid_and paOracle (tbV8 0) (tbV8 21) (tbV8 25) (tbV8 23) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 24)))
          hG2 (tbV8 26) (tbV8 22) (tbV8 27) (tbV8 6) hs'
          (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 20)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 3)) (tbV8 26) isCNF_zero hBmid)
          hNmid (memL_head (termBelow_andF (tbV8 21) (tbV8 25)) hG1)
          (formOk_and (termBelow_zero 800) (tbV8 21) (tbV8 25) hOkAm hOkNrm) hLtBmMid hLtIdMid hVmW hVId
        -- Wrap with pEx at βnext
        have hWbM : Prov _ (WithinBoundP (.var 0) s' (.var 20)) :=
          withinBoundP_mono_s (tbV8 0) (tbV8 7) hs' (tbV8 20) (leftLeAdd (.var 7) (.mul (.num 3) (.var 8)))
            (withinBoundP_of_le (tbV8 0) (tbV8 7) (tbV8 20) (tbV8 8) (leTransCtx (leOfLt (ltSuccSelf (.var 20))) hSmLe) hWb)
        have hVEx := valid_ex paOracle (tbV8 0) (tbV8 2) (termBelow_andF (tbV8 3) (tbV8 14)) (tbV8 20)
          (termBelow_tagT 3 (termBelow_pair4T (tbV8 21) (tbV8 25) (tbV8 23) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 24)))))
          hG1 (tbV8 28) (tbV8 26) (termBelow_andF (tbV8 21) (tbV8 25)) (tbV8 6) hs'
          (repeatOmegaO_isCNF (termBelow_zeroO 800) (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (termBelow_succ (tbV8 20))) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2)) (tbV8 28) isCNF_zero hBnext)
          hNnext (memL_tail (termBelow_exF (tbV8 2) (termBelow_andF (tbV8 3) (tbV8 14))) (tbV8 24) (tbV8 4) hMEx)
          (formOk_ex (termBelow_zero 800) (tbV8 2) (termBelow_andF (tbV8 3) (tbV8 14))
            (formOk_and (termBelow_consL (tbV8 2) (termBelow_zero 800)) (tbV8 3) (tbV8 14) hOkA hOkNr))
          hWbM (instF_and (tbV8 2) (tbV8 20) (tbV8 3) (tbV8 14) (tbV8 21) (tbV8 25) hIam hInrm)
          (addOneLt_rep0
            (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 20)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 3))
            (tbV8 26)
            (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (termBelow_succ (tbV8 20))) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2))
            (tbV8 28) hBmid hBnext hMidLtNext)
          hVAnd
        let hNext : Term := pEx (.var 2) (andF (.var 3) (.var 14)) (.var 20) (pAnd (.var 21) (.var 25) (.var 23) (pLazy (tagLazyId (.var 24))))
        have hNextB : TermBelow 800 hNext := termBelow_tagT 4 (termBelow_pair4T (tbV8 2) (termBelow_andF (tbV8 3) (tbV8 14)) (tbV8 20)
          (termBelow_tagT 3 (termBelow_pair4T (tbV8 21) (tbV8 25) (tbV8 23) (termBelow_tagT 7 (termBelow_tagLazyId (tbV8 24))))))
        refine exI_list_b [hv0, hv1, hv2] [.var 24, .var 28, hNext] _ rfl (by decide) (by decide)
          (by simp [tbV8, hNextB])
          (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (valid_boundIn paOracle _ _ _ _ _ _))) ?_
        simp (disch := first | omega | (left; omega)) only [substTerms, cnt, s', form_subst_and, consT_subst,
          instF_subst, repeatOmegaO_subst, valid_subst paOracle, ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
        exact andI hIa1 (andI hBnext hVEx)
    -- Unpack Q(n) at leRefl n → [hv0, hv1, hv2] → [21=an', 22=β, 23=h]
    rw [hQSubst (.var 8)] at hAtN
    refine cut (impE hAtN (leRefl (.var 8))) ?_
    refine exE_list_fresh_head [hv0, hv1, hv2] [21, 22, 23] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (instF_boundIn _ _ _ _) (allBoundIn_and (repeatOmegaO_boundIn _ _ _) (valid_boundIn paOracle _ _ _ _ _ _)))
      (fun y hy => ⟨ctxFreeBelow_fresh hCtx19 (by have := hv_ge (by decide) hy; omega), allFreeBelow_not_mem hG10 (by have := hv_ge (by decide) hy; omega)⟩)
      (fun v hv => ⟨ctxFreeBelow_fresh hCtx19 (by simp at hv; omega), allFreeBelow_not_mem hG10 (by simp at hv; omega),
        allFreeBelow_not_mem (hQBody_free (N := 19) (by omega) (termBelow_var (by omega))) (by simp at hv; omega)⟩) ?_
    simp (disch := first | omega | (left; omega)) only [substVars, cnt, s', form_subst_and, consT_subst,
      instF_subst, repeatOmegaO_subst, valid_subst paOracle, ND.term_subst_num, Term.subst, ↓reduceIte, if_neg]
    -- 0:tuple, 1:AllInd, 2:InstA, 3:Wb
    refine useH assumeHead fun hTup => ?_
    refine useH (weakHead assumeHead) fun hB => ?_
    refine useH (weakHead (weakHead assumeHead)) fun hIA => ?_
    refine useH (weakHead (weakHead (weakHead assumeHead))) fun hWb => ?_
    have hAnEq := instF_unique (tbV8 2) (tbV8 8) (tbV8 3) (tbV8 21) (tbV8 9) (andEL hTup) hIA
    have hs' : TermBelow 800 s' := termBelow_add (tbV8 7) (termBelow_mul (termBelow_num 800 3) (tbV8 8))
    have hV := valid_congr paOracle (tbV8 0) (tbV8 23) (termBelow_consL (tbV8 21) (tbV8 4)) (tbV8 22) (tbV8 6) hs'
      (tbV8 0) (tbV8 23) (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 22) (tbV8 6) hs'
      (eqRefl _) (eqRefl _) (cons_congr hAnEq (eqRefl _)) (eqRefl _) (eqRefl _) (eqRefl _) (andER (andER hTup))
    have hAlphaEq := andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER (andER hB))))))))))))
    have hLt := cmpO_congr (tbV8 22) (termBelow_omegaO 800) (termBelow_zero 800) (tbV8 22) (tbV8 5) (termBelow_zero 800)
      (eqRefl _) (eqSymm hAlphaEq) (eqRefl _)
      (repeatOmegaO_zero_lt_omegaO (termBelow_add (termBelow_add (termBelow_mul (termBelow_num 800 3) (tbV8 8)) (termBelow_mul (termBelow_num 800 4) (tbV8 16))) (termBelow_num 800 2))
        (tbV8 22) (andEL (andER hTup)))
    exact stepRes_intro paOracle (tbV8 0) (tbV8 23) (termBelow_consL (tbV8 9) (tbV8 4)) (tbV8 5) (tbV8 22) (tbV8 6) (tbV8 7) hs'
      hV hLt (leftLeAdd (.var 7) (.mul (.num 3) (.var 8)))
      (stepBoundP_add3_of_withinBoundP (tbV8 0) (tbV8 7) (tbV8 8) hWb)
  have hi := instList (Γ := Δ) [0, 1, 2, 3, 4, 5, 6, 7, 8, 9] [906, 907, 908, 909, 910, 911, 912, 913, 914, 915]
    [p, tag, x, a, Γ, α, r, s, n, an] hClosed rfl rfl (by decide) (by decide) (by decide) (by decide)
    (by simp [hp, htag, hx, ha, hG, hα, hr, hs, hn, han])
    (allBoundIn_imp (withinBoundP_boundIn _ _ _) (allBoundIn_imp (instF_boundIn _ _ _ _)
      (allBoundIn_imp (paAllInd_boundIn _ _ _ _ _ _ _ _) (stepRes_boundIn paOracle _ _ _ _ _))))
  have hSub : ∀ {z : Nat} (_ : z < 820 ∨ 906 ≤ z) a0 a1 a2 a3 a4 a5 a6 a7 u,
      (paAllInd a0 a1 a2 a3 a4 a5 a6 a7).subst z u = paAllInd (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) (a6.subst z u) (a7.subst z u) := by
    intro z hz a0 a1 a2 a3 a4 a5 a6 a7 u
    have hzH : z < 900 ∨ 906 ≤ z := hz.imp (by omega) id
    have hzFb0 : z ≠ fb0 := by rcases hz with h | h <;> omega
    have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | h <;> omega
    have hNot : z ∉ [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8] := fun hm => by have := ov_ge (by decide) hm; rcases hz with h | h <;> omega
    simp (disch := first | omega | (apply hne; decide; decide)) only [paAllInd, tagAllInd,
      exList_subst_of_not_mem [ov0, ov1, ov2, ov3, ov4, ov5, ov6, ov7, ov8] _ hNot, form_subst_and, subst_le,
      Form.subst, tagT_subst, Code.pairT_subst, consT_subst, envOk_subst hzFb0 hzH, closeF_subst hzH,
      safeSubstO_subst hzH, substFO_subst hzH, instF_subst hzH, memL_subst hzH, rankF_subst hzH,
      ND.term_subst_num, Term.subst, if_neg]
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms,
    Form.subst, consT_subst, withinBoundP_subst, instF_subst, hSub, stepRes_subst paOracle, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hx, tb_sub_800 ha, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr, tb_sub_800 hs, tb_sub_800 hn] at hi
  exact impE (impE (impE hi hwb) hinst) hleaf

/-- Headline Track 2 export: single-step reduction for `paOracle.AllLeaf`. -/
theorem paOracle_allLeaf_step {Δ : List Form} {p tag x a Γ α r s n an : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hx : TermBelow 800 x) (ha : TermBelow 800 a)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hn : TermBelow 800 n) (han : TermBelow 800 an)
    (_hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s))
    (_hmem : Prov Δ (MemL (allF x a) Γ)) (hok : Prov Δ (FormOk nilL (allF x a)))
    (hleaf : Prov Δ (paOracle.AllLeaf p tag x a Γ α r s))
    (hwb : Prov Δ (WithinBoundP p s n)) (hinst : Prov Δ (InstF x n a an)) :
    Prov Δ (StepRes paOracle p (consL an Γ) α r s) :=
  cut hleaf (orE5_head
    (paOracle_allId_step hp htag hx ha hG hα hr hs hn han (weakHead hnorm) (weakHead hok) (weakHead hwb) (weakHead hinst) assumeHead)
    (paOracle_allGen_step hp htag hx ha hG hα hr hs hn han (weakHead hnorm) (weakHead hwb) (weakHead hinst) assumeHead)
    (paOracle_allDist_step hp htag hx ha hG hα hr hs hn han (weakHead hnorm) (weakHead hwb) (weakHead hinst) assumeHead)
    (paOracle_allVac_step hp htag hx ha hG hα hr hs hn han (weakHead hnorm) (weakHead hinst) assumeHead)
    (paOracle_allInd_step hp htag hx ha hG hα hr hs hn han (weakHead hwb) (weakHead hinst) assumeHead))

end PAKit.Buchholz

import PAKit.ObjectConEmbed2a

/-!
# Concrete `paOracle` Lazy-Row Step — Cases 11–19 & Headline `paOracle_lazyLeaf_step` (`ObjectConEmbed2b`)

Exports inside `PAKit.Buchholz` (zero custom axioms):
1. Hilbert Cases 11–18 (PA arithmetic axioms `SuccNeZero` .. `LtSucc`).
2. Hilbert Case 19 (`Ind`: concrete `ω + 8 → ω + 6 → ω + 4 → ω + 2 → ω` unwinding into `tagAllInd`).
3. `paOracle_lazyRow_step` (unpacking `CtxRowCap` into `[0..10, 29]` and dispatching all 19 branches
   via `gPRow_hilbert_cases` at `u = 40`).
4. Headline export `paOracle_lazyLeaf_step` matching `BuchholzStepOracle.lazyLeaf_step`.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.Spec.TraceEncoding
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel
open StairCore.ObjectCon (allRows)
open StairCore.ObjectConPA (capTerm)

set_option autoImplicit false

private theorem tb8 {N : Nat} (hN : N ≤ 800) {t : Term} (ht : TermBelow N t) : TermBelow 800 t :=
  termBelow_mono hN ht

private theorem tbV (v : Nat) {N : Nat} (hv : v < N) : TermBelow N (.var v) := termBelow_var hv

private theorem ov_ge {y : Nat} (hy : y ∈ [ov0, ov1, ov2, ov3]) : 860 ≤ y ∧ y < 870 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl <;> (simp only [ov0, ov1, ov2, ov3]; omega)

/-! ## 1. Closed-True Axiom & `ω + m` Helpers -/

theorem stepRes_of_closeF_true {Δ : List Form} {p ctx cap rb i env p_o q f Γ α r s : Term}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap)
    (hi : TermBelow 800 i) (henv : TermBelow 800 env) (hpo : TermBelow 800 p_o)
    (hq : TermBelow 800 q) (hf : TermBelow 800 f) (hG : TermBelow 800 Γ)
    (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o q)) (hClTrue : Prov Δ (CloseF .zero env q trueF)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hFEq := closeF_unique (termBelow_zero 800) henv hq hf (termBelow_trueF 800)
    (closeF_congr (termBelow_zero 800) henv hpo hf (termBelow_zero 800) henv hq hf
      (eqRefl _) (eqRefl _) hpoEq (eqRefl _) hcl) hClTrue
  have hV := valid_true paOracle hp hG (termBelow_finiteNum 800 0) hr hs
    (isCNF_finiteNum 0) (normLeP_finiteNum_of_cap hp hctx hcap hs hep hcapEq (by omega))
    (memL_congr hf hG (termBelow_trueF 800) hG hFEq (eqRefl _) hmem)
  exact stepRes_of_finiteNum hp (termBelow_tagT 0 (termBelow_zero 800)) hG hi hα hr hs hV hrepα hnormα

theorem isCNF_omega_add {Γ : List Form} (m : Nat) : Prov Γ (IsCNF (consO oneO (finiteNum m))) :=
  isCNF_cons_of_le_omegaPow (termBelow_oneO 800) (termBelow_finiteNum 800 m) isCNF_one (isCNF_finiteNum m)
    (orIL (repeatOmegaO_zero_lt_omegaO (termBelow_num 800 m) (termBelow_finiteNum 800 m) (repeatOmegaO_zero_finiteNum m)))

theorem normLeP_omega_add_of_cap {Γ : List Form} {p ctx cap rb s : Term} {m : Nat}
    (hp : TermBelow 800 p) (hctx : TermBelow 800 ctx) (hcap : TermBelow 800 cap) (hs : TermBelow 800 s)
    (hep : Prov Γ (.eq p (pairT ctx cap))) (hcapEq : Prov Γ (.eq cap (capOf rb))) (hm : m ≤ 32) :
    Prov Γ (NormLeP p (consO oneO (finiteNum m)) s) :=
  normLeP_consO_of_le hp (termBelow_oneO 800) (termBelow_finiteNum 800 m) hs isRawE0_one
    (isCNF_to_raw (termBelow_finiteNum 800 m) (isCNF_finiteNum m))
    (orIL (repeatOmegaO_zero_lt_omegaO (termBelow_num 800 m) (termBelow_finiteNum 800 m) (repeatOmegaO_zero_finiteNum m)))
    (normLeP_finiteNum_of_cap (n := 1) hp hctx hcap hs hep hcapEq (by omega))
    (normLeP_finiteNum_of_cap (n := m) hp hctx hcap hs hep hcapEq hm)

theorem addOneLt_omega_add {Γ : List Form} (m : Nat) :
    Prov Γ (AddOneLt (consO oneO (finiteNum m)) (consO oneO (finiteNum (m + 2)))) :=
  addOneLt_intro (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 m))
    (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 (m + 1)))
    (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 (m + 2)))
    (addO_cons_one (termBelow_oneO 800) (termBelow_finiteNum 800 m) (termBelow_finiteNum 800 (m + 1)) isRawE0_one
      (repeatOmegaO_zero_addOne (termBelow_num 800 m) (termBelow_finiteNum 800 m) (repeatOmegaO_zero_finiteNum m)))
    (ltO_cons_intro_tail (termBelow_oneO 800) (termBelow_finiteNum 800 (m + 1)) (termBelow_finiteNum 800 (m + 2))
      isRawE0_one (ltO_finiteNum (m := m + 1) (n := m + 2) (by omega)))

theorem omega_add_lt_rowOrd {Γ : List Form} {i α : Term} (m : Nat)
    (hi : TermBelow 800 i) (hα : TermBelow 800 α)
    (hrep : Prov Γ (RepeatOmegaO oneO (rowOrdCount i) α)) :
    Prov Γ (LtO (consO oneO (finiteNum m)) α) := by
  have hRep1 : Prov Γ (RepeatOmegaO oneO (.num 1) omegaO) :=
    repeatOmegaO_succ (termBelow_oneO 800) (termBelow_zero 800) (termBelow_zeroO 800) (repeatOmegaO_zero (termBelow_oneO 800))
  have hRep2 : Prov Γ (RepeatOmegaO oneO (.num 2) (consO oneO omegaO)) :=
    repeatOmegaO_succ (termBelow_oneO 800) (termBelow_num 800 1) (termBelow_omegaO 800) hRep1
  have hAdd : Prov Γ (AddO omegaO (finiteNum m) (consO oneO (finiteNum m))) :=
    addO_omegaPow_of_le (termBelow_oneO 800) (termBelow_finiteNum 800 m) isRawE0_one
      (isCNF_to_raw (termBelow_finiteNum 800 m) (isCNF_finiteNum m))
      (orIL (repeatOmegaO_zero_lt_omegaO (termBelow_num 800 m) (termBelow_finiteNum 800 m) (repeatOmegaO_zero_finiteNum m)))
  have hLtW2 : Prov Γ (LtO (consO oneO (finiteNum m)) (consO oneO omegaO)) :=
    repeatOmegaO_one_add_lt_succ (termBelow_num 800 1) (termBelow_omegaO 800) (termBelow_num 800 m)
      (termBelow_finiteNum 800 m) (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 m))
      (termBelow_consO (termBelow_oneO 800) (termBelow_omegaO 800))
      hRep1 (repeatOmegaO_zero_finiteNum m) hAdd hRep2
  have hLe : Prov Γ (LeO (consO oneO omegaO) α) :=
    repeatOmegaO_le_of_le (termBelow_oneO 800) (termBelow_num 800 2) (termBelow_rowOrdCount hi)
      (termBelow_consO (termBelow_oneO 800) (termBelow_omegaO 800)) hα
      isRawE0_one (rightLeAdd (.add i i) (.num 2)) hRep2 hrep
  exact orE hLe
    (ltO_trans (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 m))
      (termBelow_consO (termBelow_oneO 800) (termBelow_omegaO 800)) hα (weakHead hLtW2) assumeHead)
    (ltO_congr (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 m))
      (termBelow_consO (termBelow_oneO 800) (termBelow_omegaO 800))
      (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 m)) hα (eqRefl _) assumeHead (weakHead hLtW2))

/-! ## 2. Hilbert Cases 11–18 (PA Arithmetic Axioms) -/

/-- Case 11 (`SuccNeZero`): `p_o = negO (eqnO (tsO t) tzO)`. -/
theorem lazyRow_case11_succNeZero {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t : Term}
    (hN : N + 2 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht : TermBelow N t)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (negO (eqnO (tsO t) tzO)))) (hT : Prov Δ (IsTermO t)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht (tb8 (by omega) hs) hT heo heb fun _ => ?_
  refine useH assumeHead fun hCt => ?_
  have hClTrue := closeF_neg_pos (tb8 (by omega) henv) (termBelow_eqnO (termBelow_tsO (tb8 (by omega) ht)) (termBelow_tzO 800)) (termBelow_trueF 800)
    (closeF_eqn_neg (tb8 (by omega) henv) (termBelow_tsO (tb8 (by omega) ht)) (termBelow_tzO 800)
      (termBelow_constF (termBelow_succ (tbV N (by omega)))) (termBelow_constF (termBelow_zero 800)) (termBelow_trueF 800)
      (closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV N (by omega)))) (foldSucc_const (tbV N (by omega))) hCt)
      (closeT_tz (tb8 (by omega) henv))
      (foldBinR_const_neg 3 false true (termBelow_succ (tbV N (by omega))) (termBelow_zero 800) (succNeZero (.var N))))
  exact stepRes_of_closeF_true (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (tb8 (by omega) hi) (tb8 (by omega) henv) (tb8 (by omega) hpo)
    (termBelow_negO (termBelow_eqnO (termBelow_tsO (tb8 (by omega) ht)) (termBelow_tzO 800)))
    (tb8 (by omega) hf) (tb8 (by omega) hG) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (weakHead hep) (weakHead hcapEq) (weakHead hcl) (weakHead hmem) (weakHead hrepα) (weakHead hnormα)
    (weakHead hpoEq) hClTrue

/-- Case 12 (`SuccInj`): `p_o = impO (eqnO (tsO t1) (tsO t2)) (eqnO t1 t2)`. -/
theorem lazyRow_case12_succInj {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t1 t2 : Term}
    (hN : N + 4 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht1 : TermBelow N t1) (ht2 : TermBelow N t2)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO (eqnO (tsO t1) (tsO t2)) (eqnO t1 t2))))
    (hT1 : Prov Δ (IsTermO t1)) (hT2 : Prov Δ (IsTermO t2)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht1 (tb8 (by omega) hs) hT1 heo heb fun hΔ => ?_
  refine withCloseTConst (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ht2) (tb8 (by omega) hs) (weakHead hT2) (weakHead heo) (weakHead heb) fun _ => ?_
  refine orE (em (.eq (.var N) (.var (N + 1)))) ?_ ?_
  · refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
    refine memG (a := Form.eq (.var N) (.var (N + 1))) (by simp) fun hEq => ?_
    refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
    refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
    have hClExp := closeF_imp_pos (tb8 (by omega) henv)
      (termBelow_eqnO (termBelow_tsO (tb8 (by omega) ht1)) (termBelow_tsO (tb8 (by omega) ht2)))
      (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_falseF 800) (termBelow_trueF 800)
      (closeF_eqn_neg (tb8 (by omega) henv) (termBelow_tsO (tb8 (by omega) ht1)) (termBelow_tsO (tb8 (by omega) ht2))
        (termBelow_constF (termBelow_succ (tbV N (by omega)))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (termBelow_falseF 800)
        (closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV N (by omega)))) (foldSucc_const (tbV N (by omega))) hCt1)
        (closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (foldSucc_const (tbV (N + 1) (by omega))) hCt2)
        (foldBinR_const_pos 3 false true (termBelow_succ (tbV N (by omega))) (termBelow_succ (tbV (N + 1) (by omega))) (congrSucc hEq)))
      (closeF_eqn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2)
        (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_trueF 800)
        hCt1 hCt2 (foldBinR_const_pos 2 false false (tbV N (by omega)) (tbV (N + 1) (by omega)) hEq))
    have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv)
      (termBelow_impO (termBelow_eqnO (termBelow_tsO (tb8 (by omega) ht1)) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)))
      (tb8 (by omega) hf) (termBelow_orF (termBelow_falseF 800) (termBelow_trueF 800))
      (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
        (termBelow_zero 800) (tb8 (by omega) henv)
        (termBelow_impO (termBelow_eqnO (termBelow_tsO (tb8 (by omega) ht1)) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)))
        (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
    have hV0 := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) (tb8 (by omega) hG)) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 0) (normLeP_finiteNum_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
      (memL_head (termBelow_trueF 800) (tb8 (by omega) hG))
    have hV1 := valid_or2 paOracle (tb8 (by omega) hp) (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800))
      (tb8 (by omega) hG) (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 2) (normLeP_finiteNum_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
      (memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) (termBelow_orF (termBelow_falseF 800) (termBelow_trueF 800)) (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem))
      (formOk_or (termBelow_nilL 800) (termBelow_falseF 800) (termBelow_trueF 800) (formOk_false (termBelow_nilL 800)) (formOk_true (termBelow_nilL 800)))
      (addOneLt_finiteNum (m := 0) (n := 2) (by omega)) hV0
    exact stepRes_of_finiteNum (tb8 (by omega) hp) (termBelow_tagT 2 (termBelow_pair3T (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800))))
      (tb8 (by omega) hG) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs) hV1 (w hrepα) (w hnormα)
  · refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
    refine memG (a := Form.neg (.eq (.var N) (.var (N + 1)))) (by simp) fun hNe => ?_
    refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
    refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
    have hNeS := negI (negE (weakHead hNe) (succInj assumeHead))
    have hClExp := closeF_imp_pos (tb8 (by omega) henv)
      (termBelow_eqnO (termBelow_tsO (tb8 (by omega) ht1)) (termBelow_tsO (tb8 (by omega) ht2)))
      (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_trueF 800) (termBelow_falseF 800)
      (closeF_eqn_neg (tb8 (by omega) henv) (termBelow_tsO (tb8 (by omega) ht1)) (termBelow_tsO (tb8 (by omega) ht2))
        (termBelow_constF (termBelow_succ (tbV N (by omega)))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (termBelow_trueF 800)
        (closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV N (by omega)))) (foldSucc_const (tbV N (by omega))) hCt1)
        (closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (foldSucc_const (tbV (N + 1) (by omega))) hCt2)
        (foldBinR_const_neg 3 false true (termBelow_succ (tbV N (by omega))) (termBelow_succ (tbV (N + 1) (by omega))) hNeS))
      (closeF_eqn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2)
        (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_falseF 800)
        hCt1 hCt2 (foldBinR_const_neg 2 false false (tbV N (by omega)) (tbV (N + 1) (by omega)) hNe))
    have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv)
      (termBelow_impO (termBelow_eqnO (termBelow_tsO (tb8 (by omega) ht1)) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)))
      (tb8 (by omega) hf) (termBelow_orF (termBelow_trueF 800) (termBelow_falseF 800))
      (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
        (termBelow_zero 800) (tb8 (by omega) henv)
        (termBelow_impO (termBelow_eqnO (termBelow_tsO (tb8 (by omega) ht1)) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)))
        (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
    have hV0 := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) (tb8 (by omega) hG)) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 0) (normLeP_finiteNum_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
      (memL_head (termBelow_trueF 800) (tb8 (by omega) hG))
    have hV1 := valid_or1 paOracle (tb8 (by omega) hp) (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_tagT 0 (termBelow_zero 800))
      (tb8 (by omega) hG) (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 2) (normLeP_finiteNum_of_cap (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
      (memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) (termBelow_orF (termBelow_trueF 800) (termBelow_falseF 800)) (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem))
      (formOk_or (termBelow_nilL 800) (termBelow_trueF 800) (termBelow_falseF 800) (formOk_true (termBelow_nilL 800)) (formOk_false (termBelow_nilL 800)))
      (addOneLt_finiteNum (m := 0) (n := 2) (by omega)) hV0
    exact stepRes_of_finiteNum (tb8 (by omega) hp) (termBelow_tagT 1 (termBelow_pair3T (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_tagT 0 (termBelow_zero 800))))
      (tb8 (by omega) hG) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs) hV1 (w hrepα) (w hnormα)

/-- Case 13 (`AddZero`): `p_o = eqnO (taO t tzO) t`. -/
theorem lazyRow_case13_addZero {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t : Term}
    (hN : N + 2 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht : TermBelow N t)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (eqnO (taO t tzO) t))) (hT : Prov Δ (IsTermO t)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht (tb8 (by omega) hs) hT heo heb fun _ => ?_
  refine useH assumeHead fun hCt => ?_
  have hClTrue := closeF_eqn_pos (tb8 (by omega) henv) (termBelow_taO (tb8 (by omega) ht) (termBelow_tzO 800)) (tb8 (by omega) ht)
    (termBelow_constF (termBelow_add (tbV N (by omega)) (termBelow_zero 800))) (termBelow_constF (tbV N (by omega))) (termBelow_trueF 800)
    (closeT_ta (tb8 (by omega) henv) (tb8 (by omega) ht) (termBelow_tzO 800) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_zero 800))
      (termBelow_constF (termBelow_add (tbV N (by omega)) (termBelow_zero 800))) (foldBinT_const 3 false (tbV N (by omega)) (termBelow_zero 800)) hCt (closeT_tz (tb8 (by omega) henv)))
    hCt (foldBinR_const_pos 2 false false (termBelow_add (tbV N (by omega)) (termBelow_zero 800)) (tbV N (by omega)) (addZero (.var N)))
  exact stepRes_of_closeF_true (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (tb8 (by omega) hi) (tb8 (by omega) henv) (tb8 (by omega) hpo)
    (termBelow_eqnO (termBelow_taO (tb8 (by omega) ht) (termBelow_tzO 800)) (tb8 (by omega) ht))
    (tb8 (by omega) hf) (tb8 (by omega) hG) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (weakHead hep) (weakHead hcapEq) (weakHead hcl) (weakHead hmem) (weakHead hrepα) (weakHead hnormα) (weakHead hpoEq) hClTrue

/-- Case 14 (`AddSucc`): `p_o = eqnO (taO t1 (tsO t2)) (tsO (taO t1 t2))`. -/
theorem lazyRow_case14_addSucc {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t1 t2 : Term}
    (hN : N + 4 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht1 : TermBelow N t1) (ht2 : TermBelow N t2)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (eqnO (taO t1 (tsO t2)) (tsO (taO t1 t2)))))
    (hT1 : Prov Δ (IsTermO t1)) (hT2 : Prov Δ (IsTermO t2)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht1 (tb8 (by omega) hs) hT1 heo heb fun hΔ => ?_
  refine withCloseTConst (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ht2) (tb8 (by omega) hs) (weakHead hT2) (weakHead heo) (weakHead heb) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
  refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
  have hL := closeT_ta (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2))
    (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega))))
    (termBelow_constF (termBelow_add (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega)))))
    (foldBinT_const 3 false (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))))
    hCt1 (closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (foldSucc_const (tbV (N + 1) (by omega))) hCt2)
  have hR := closeT_ts (tb8 (by omega) henv) (termBelow_taO (tb8 (by omega) ht1) (tb8 (by omega) ht2))
    (termBelow_constF (termBelow_add (tbV N (by omega)) (tbV (N + 1) (by omega))))
    (termBelow_constF (termBelow_succ (termBelow_add (tbV N (by omega)) (tbV (N + 1) (by omega)))))
    (foldSucc_const (termBelow_add (tbV N (by omega)) (tbV (N + 1) (by omega))))
    (closeT_ta (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega)))
      (termBelow_constF (termBelow_add (tbV N (by omega)) (tbV (N + 1) (by omega)))) (foldBinT_const 3 false (tbV N (by omega)) (tbV (N + 1) (by omega))) hCt1 hCt2)
  have hClTrue := closeF_eqn_pos (tb8 (by omega) henv) (termBelow_taO (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)))
    (termBelow_tsO (termBelow_taO (tb8 (by omega) ht1) (tb8 (by omega) ht2)))
    (termBelow_constF (termBelow_add (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega)))))
    (termBelow_constF (termBelow_succ (termBelow_add (tbV N (by omega)) (tbV (N + 1) (by omega))))) (termBelow_trueF 800)
    hL hR (foldBinR_const_pos 2 false false (termBelow_add (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))))
      (termBelow_succ (termBelow_add (tbV N (by omega)) (tbV (N + 1) (by omega)))) (addSucc (.var N) (.var (N + 1))))
  exact stepRes_of_closeF_true (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (tb8 (by omega) hi) (tb8 (by omega) henv) (tb8 (by omega) hpo)
    (termBelow_eqnO (termBelow_taO (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_tsO (termBelow_taO (tb8 (by omega) ht1) (tb8 (by omega) ht2))))
    (tb8 (by omega) hf) (tb8 (by omega) hG) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) (w hcl) (w hmem) (w hrepα) (w hnormα) (w hpoEq) hClTrue

/-- Case 15 (`MulZero`): `p_o = eqnO (tmO t tzO) tzO`. -/
theorem lazyRow_case15_mulZero {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t : Term}
    (hN : N + 2 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht : TermBelow N t)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (eqnO (tmO t tzO) tzO))) (hT : Prov Δ (IsTermO t)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht (tb8 (by omega) hs) hT heo heb fun _ => ?_
  refine useH assumeHead fun hCt => ?_
  have hClTrue := closeF_eqn_pos (tb8 (by omega) henv) (termBelow_tmO (tb8 (by omega) ht) (termBelow_tzO 800)) (termBelow_tzO 800)
    (termBelow_constF (termBelow_mul (tbV N (by omega)) (termBelow_zero 800))) (termBelow_constF (termBelow_zero 800)) (termBelow_trueF 800)
    (closeT_tm (tb8 (by omega) henv) (tb8 (by omega) ht) (termBelow_tzO 800) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_zero 800))
      (termBelow_constF (termBelow_mul (tbV N (by omega)) (termBelow_zero 800))) (foldBinT_const 4 true (tbV N (by omega)) (termBelow_zero 800)) hCt (closeT_tz (tb8 (by omega) henv)))
    (closeT_tz (tb8 (by omega) henv))
    (foldBinR_const_pos 2 false false (termBelow_mul (tbV N (by omega)) (termBelow_zero 800)) (termBelow_zero 800) (mulZero (.var N)))
  exact stepRes_of_closeF_true (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (tb8 (by omega) hi) (tb8 (by omega) henv) (tb8 (by omega) hpo)
    (termBelow_eqnO (termBelow_tmO (tb8 (by omega) ht) (termBelow_tzO 800)) (termBelow_tzO 800))
    (tb8 (by omega) hf) (tb8 (by omega) hG) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (weakHead hep) (weakHead hcapEq) (weakHead hcl) (weakHead hmem) (weakHead hrepα) (weakHead hnormα) (weakHead hpoEq) hClTrue

/-- Case 16 (`MulSucc`): `p_o = eqnO (tmO t1 (tsO t2)) (taO (tmO t1 t2) t1)`. -/
theorem lazyRow_case16_mulSucc {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t1 t2 : Term}
    (hN : N + 4 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht1 : TermBelow N t1) (ht2 : TermBelow N t2)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (eqnO (tmO t1 (tsO t2)) (taO (tmO t1 t2) t1))))
    (hT1 : Prov Δ (IsTermO t1)) (hT2 : Prov Δ (IsTermO t2)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht1 (tb8 (by omega) hs) hT1 heo heb fun hΔ => ?_
  refine withCloseTConst (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ht2) (tb8 (by omega) hs) (weakHead hT2) (weakHead heo) (weakHead heb) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
  refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
  have hL := closeT_tm (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2))
    (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega))))
    (termBelow_constF (termBelow_mul (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega)))))
    (foldBinT_const 4 true (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))))
    hCt1 (closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (foldSucc_const (tbV (N + 1) (by omega))) hCt2)
  have hR := closeT_ta (tb8 (by omega) henv) (termBelow_tmO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (tb8 (by omega) ht1)
    (termBelow_constF (termBelow_mul (tbV N (by omega)) (tbV (N + 1) (by omega)))) (termBelow_constF (tbV N (by omega)))
    (termBelow_constF (termBelow_add (termBelow_mul (tbV N (by omega)) (tbV (N + 1) (by omega))) (tbV N (by omega))))
    (foldBinT_const 3 false (termBelow_mul (tbV N (by omega)) (tbV (N + 1) (by omega))) (tbV N (by omega)))
    (closeT_tm (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega)))
      (termBelow_constF (termBelow_mul (tbV N (by omega)) (tbV (N + 1) (by omega)))) (foldBinT_const 4 true (tbV N (by omega)) (tbV (N + 1) (by omega))) hCt1 hCt2)
    hCt1
  have hClTrue := closeF_eqn_pos (tb8 (by omega) henv) (termBelow_tmO (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)))
    (termBelow_taO (termBelow_tmO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (tb8 (by omega) ht1))
    (termBelow_constF (termBelow_mul (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega)))))
    (termBelow_constF (termBelow_add (termBelow_mul (tbV N (by omega)) (tbV (N + 1) (by omega))) (tbV N (by omega)))) (termBelow_trueF 800)
    hL hR (foldBinR_const_pos 2 false false (termBelow_mul (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))))
      (termBelow_add (termBelow_mul (tbV N (by omega)) (tbV (N + 1) (by omega))) (tbV N (by omega))) (mulSucc (.var N) (.var (N + 1))))
  exact stepRes_of_closeF_true (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (tb8 (by omega) hi) (tb8 (by omega) henv) (tb8 (by omega) hpo)
    (termBelow_eqnO (termBelow_tmO (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_taO (termBelow_tmO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (tb8 (by omega) ht1)))
    (tb8 (by omega) hf) (tb8 (by omega) hG) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (w hep) (w hcapEq) (w hcl) (w hmem) (w hrepα) (w hnormα) (w hpoEq) hClTrue

/-- Case 17 (`LtZero`): `p_o = negO (ltnO t tzO)`. -/
theorem lazyRow_case17_ltZero {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t : Term}
    (hN : N + 2 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht : TermBelow N t)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (negO (ltnO t tzO)))) (hT : Prov Δ (IsTermO t)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht (tb8 (by omega) hs) hT heo heb fun _ => ?_
  refine useH assumeHead fun hCt => ?_
  have hClTrue := closeF_neg_pos (tb8 (by omega) henv) (termBelow_ltnO (tb8 (by omega) ht) (termBelow_tzO 800)) (termBelow_trueF 800)
    (closeF_ltn_neg (tb8 (by omega) henv) (tb8 (by omega) ht) (termBelow_tzO 800)
      (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_zero 800)) (termBelow_trueF 800)
      hCt (closeT_tz (tb8 (by omega) henv))
      (foldBinR_const_neg 5 true true (tbV N (by omega)) (termBelow_zero 800) (ltZeroCtx (.var N))))
  exact stepRes_of_closeF_true (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap)
    (tb8 (by omega) hi) (tb8 (by omega) henv) (tb8 (by omega) hpo)
    (termBelow_negO (termBelow_ltnO (tb8 (by omega) ht) (termBelow_tzO 800)))
    (tb8 (by omega) hf) (tb8 (by omega) hG) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (weakHead hep) (weakHead hcapEq) (weakHead hcl) (weakHead hmem) (weakHead hrepα) (weakHead hnormα) (weakHead hpoEq) hClTrue

/-- Helper for closing `iffO L (orO A B)` forward given both polarities of `L, A, B`. -/
private theorem closeF_iff_or {Δ : List Form} {env l a b l0 l1 a0 a1 b0 b1 : Term}
    (henv : TermBelow 800 env) (hl : TermBelow 800 l) (ha : TermBelow 800 a) (hb : TermBelow 800 b)
    (hl0 : TermBelow 800 l0) (hl1 : TermBelow 800 l1) (ha0 : TermBelow 800 a0) (ha1 : TermBelow 800 a1)
    (hb0 : TermBelow 800 b0) (hb1 : TermBelow 800 b1)
    (hL0 : Prov Δ (CloseF .zero env l l0)) (hL1 : Prov Δ (CloseF (.succ .zero) env l l1))
    (hA0 : Prov Δ (CloseF .zero env a a0)) (hA1 : Prov Δ (CloseF (.succ .zero) env a a1))
    (hB0 : Prov Δ (CloseF .zero env b b0)) (hB1 : Prov Δ (CloseF (.succ .zero) env b b1)) :
    Prov Δ (CloseF .zero env (iffO l (orO a b)) (andF (orF l1 (orF a0 b0)) (orF (andF a1 b1) l0))) := by
  have hR0 := closeF_imp_pos henv (termBelow_negO ha) hb ha0 hb0 (closeF_neg_neg henv ha ha0 hA0) hB0
  have hR1 := closeF_imp_neg henv (termBelow_negO ha) hb ha1 hb1 (closeF_neg_pos henv ha ha1 hA1) hB1
  have hImp1 := closeF_imp_pos henv hl (termBelow_orO ha hb) hl1 (termBelow_orF ha0 hb0) hL1 hR0
  have hImp2 := closeF_imp_pos henv (termBelow_orO ha hb) hl (termBelow_andF ha1 hb1) hl0 hR1 hL0
  exact closeF_neg_pos henv (termBelow_impO (termBelow_impO hl (termBelow_orO ha hb)) (termBelow_negO (termBelow_impO (termBelow_orO ha hb) hl)))
    (termBelow_andF (termBelow_orF hl1 (termBelow_orF ha0 hb0)) (termBelow_orF (termBelow_andF ha1 hb1) hl0))
    (closeF_imp_neg henv (termBelow_impO hl (termBelow_orO ha hb)) (termBelow_negO (termBelow_impO (termBelow_orO ha hb) hl))
      (termBelow_orF hl1 (termBelow_orF ha0 hb0)) (termBelow_orF (termBelow_andF ha1 hb1) hl0)
      hImp1 (closeF_neg_neg henv (termBelow_impO (termBelow_orO ha hb) hl) (termBelow_orF (termBelow_andF ha1 hb1) hl0) hImp2))

/-- Case 18 (`LtSucc`): `p_o = iffO (ltnO t1 (tsO t2)) (orO (ltnO t1 t2) (eqnO t1 t2))`. -/
theorem lazyRow_case18_ltSucc {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s t1 t2 : Term}
    (hN : N + 4 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (ht1 : TermBelow N t1) (ht2 : TermBelow N t2)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb)))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (iffO (ltnO t1 (tsO t2)) (orO (ltnO t1 t2) (eqnO t1 t2)))))
    (hT1 : Prov Δ (IsTermO t1)) (hT2 : Prov Δ (IsTermO t2)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  refine withCloseTConst (by omega) hΔ hQ henv ht1 (tb8 (by omega) hs) hT1 heo heb fun hΔ => ?_
  refine withCloseTConst (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) ht2) (tb8 (by omega) hs) (weakHead hT2) (weakHead heo) (weakHead heb) fun _ => ?_
  let qO := iffO (ltnO t1 (tsO t2)) (orO (ltnO t1 t2) (eqnO t1 t2))
  have hqO : TermBelow 800 qO := termBelow_iffO (termBelow_ltnO (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)))
    (termBelow_orO (termBelow_ltnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)))
  refine orE (em (.lt (.var N) (.var (N + 1)))) ?_ ?_
  · -- Subcase 1: m1 < m2 (hence m1 < succ m2, m1 ≠ m2)
    refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
    refine memG (a := Form.lt (.var N) (.var (N + 1))) (by simp) fun hLt => ?_
    refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
    refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
    have hLtS := iffER (ltSuccIff (.var N) (.var (N + 1))) (orIL hLt)
    have hNe := negI (negE (ltIrrefl (.var (N + 1))) (ltRwL (.var (N + 1)) assumeHead (weakHead hLt)))
    have hCt2S := closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (foldSucc_const (tbV (N + 1) (by omega))) hCt2
    have hClExp := closeF_iff_or (tb8 (by omega) henv)
      (termBelow_ltnO (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_ltnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2))
      (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_falseF 800) (termBelow_trueF 800)
      (closeF_ltn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (termBelow_trueF 800) hCt1 hCt2S (foldBinR_const_pos 4 true false (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))) hLtS))
      (closeF_ltn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (termBelow_falseF 800) hCt1 hCt2S (foldBinR_const_pos 5 true true (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))) hLtS))
      (closeF_ltn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_trueF 800) hCt1 hCt2 (foldBinR_const_pos 4 true false (tbV N (by omega)) (tbV (N + 1) (by omega)) hLt))
      (closeF_ltn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_falseF 800) hCt1 hCt2 (foldBinR_const_pos 5 true true (tbV N (by omega)) (tbV (N + 1) (by omega)) hLt))
      (closeF_eqn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_falseF 800) hCt1 hCt2 (foldBinR_const_neg 2 false false (tbV N (by omega)) (tbV (N + 1) (by omega)) hNe))
      (closeF_eqn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_trueF 800) hCt1 hCt2 (foldBinR_const_neg 3 false true (tbV N (by omega)) (tbV (N + 1) (by omega)) hNe))
    let fL := orF falseF (orF trueF falseF); let fR := orF (andF falseF trueF) trueF; let fExp := andF fL fR
    have hfL : TermBelow 800 fL := termBelow_orF (termBelow_falseF 800) (termBelow_orF (termBelow_trueF 800) (termBelow_falseF 800))
    have hfR : TermBelow 800 fR := termBelow_orF (termBelow_andF (termBelow_falseF 800) (termBelow_trueF 800)) (termBelow_trueF 800)
    have hfExp : TermBelow 800 fExp := termBelow_andF hfL hfR
    have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv) hqO (tb8 (by omega) hf) hfExp
      (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
        (termBelow_zero 800) (tb8 (by omega) henv) hqO (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
    have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
    have hN0 := normLeP_finiteNum_of_cap (n := 0) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
    have hN2 := normLeP_finiteNum_of_cap (n := 2) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
    have hN4 := normLeP_finiteNum_of_cap (n := 4) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
    have hN5 := normLeP_finiteNum_of_cap (n := 5) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
    have hOkOr {Δ' : List Form} : Prov Δ' _ := formOk_or (termBelow_nilL 800) (termBelow_trueF 800) (termBelow_falseF 800) (formOk_true (termBelow_nilL 800)) (formOk_false (termBelow_nilL 800))
    have hOkL {Δ' : List Form} : Prov Δ' _ := formOk_or (termBelow_nilL 800) (termBelow_falseF 800) (termBelow_orF (termBelow_trueF 800) (termBelow_falseF 800)) (formOk_false (termBelow_nilL 800)) hOkOr
    have hOkR {Δ' : List Form} : Prov Δ' _ := formOk_or (termBelow_nilL 800) (termBelow_andF (termBelow_falseF 800) (termBelow_trueF 800)) (termBelow_trueF 800)
      (formOk_and (termBelow_nilL 800) (termBelow_falseF 800) (termBelow_trueF 800) (formOk_false (termBelow_nilL 800)) (formOk_true (termBelow_nilL 800))) (formOk_true (termBelow_nilL 800))
    let GL1 := consL fL Γ; let GL2 := consL (orF trueF falseF) GL1; let GL3 := consL trueF GL2
    have hGL1 : TermBelow 800 GL1 := termBelow_consL hfL (tb8 (by omega) hG)
    have hGL2 : TermBelow 800 GL2 := termBelow_consL (termBelow_orF (termBelow_trueF 800) (termBelow_falseF 800)) hGL1
    have hVL0 := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) hGL2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 0) hN0 (memL_head (termBelow_trueF 800) hGL2)
    have hVL1 := valid_or1 paOracle (tb8 (by omega) hp) (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_tagT 0 (termBelow_zero 800)) hGL2
      (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_finiteNum 2) hN2
      (memL_head (termBelow_orF (termBelow_trueF 800) (termBelow_falseF 800)) hGL1) hOkOr (addOneLt_finiteNum (m := 0) (n := 2) (by omega)) hVL0
    have hVL2 := valid_or2 paOracle (tb8 (by omega) hp) (termBelow_falseF 800) (termBelow_orF (termBelow_trueF 800) (termBelow_falseF 800))
      (termBelow_tagT 1 (termBelow_pair3T (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_tagT 0 (termBelow_zero 800)))) hGL1
      (termBelow_finiteNum 800 4) (termBelow_finiteNum 800 2) (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_finiteNum 4) hN4
      (memL_head hfL (tb8 (by omega) hG)) hOkL (addOneLt_finiteNum (m := 2) (n := 4) (by omega)) hVL1
    let GR1 := consL fR Γ
    have hGR1 : TermBelow 800 GR1 := termBelow_consL hfR (tb8 (by omega) hG)
    have hVR0 := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) hGR1) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 0) hN0 (memL_head (termBelow_trueF 800) hGR1)
    have hVR1 := valid_or2 paOracle (tb8 (by omega) hp) (termBelow_andF (termBelow_falseF 800) (termBelow_trueF 800)) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)) hGR1
      (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_finiteNum 2) hN2
      (memL_head hfR (tb8 (by omega) hG)) hOkR (addOneLt_finiteNum (m := 0) (n := 2) (by omega)) hVR0
    let dL := pOr2 falseF (orF trueF falseF) (pOr1 trueF falseF pTrue)
    let dR := pOr2 (andF falseF trueF) trueF pTrue
    have hdL : TermBelow 800 dL := termBelow_tagT 2 (termBelow_pair3T (termBelow_falseF 800) (termBelow_orF (termBelow_trueF 800) (termBelow_falseF 800)) (termBelow_tagT 1 (termBelow_pair3T (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_tagT 0 (termBelow_zero 800)))))
    have hdR : TermBelow 800 dR := termBelow_tagT 2 (termBelow_pair3T (termBelow_andF (termBelow_falseF 800) (termBelow_trueF 800)) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)))
    have hVA := valid_and paOracle (tb8 (by omega) hp) hfL hfR hdL hdR (tb8 (by omega) hG)
      (termBelow_finiteNum 800 5) (termBelow_finiteNum 800 4) (termBelow_finiteNum 800 2) (tb8 (by omega) hr) (tb8 (by omega) hs)
      (isCNF_finiteNum 5) hN5 hMemExp (formOk_and (termBelow_nilL 800) hfL hfR hOkL hOkR)
      (ltO_finiteNum (m := 4) (n := 5) (by omega)) (ltO_finiteNum (m := 2) (n := 5) (by omega)) hVL2 hVR1
    exact stepRes_of_finiteNum (tb8 (by omega) hp) (termBelow_tagT 3 (termBelow_pair4T hfL hfR hdL hdR))
      (tb8 (by omega) hG) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs) hVA (w hrepα) (w hnormα)
  · refine orE (em (.eq (.var N) (.var (N + 1)))) ?_ ?_
    · -- Subcase 2: ¬(m1 < m2) ∧ m1 = m2 (hence m1 < succ m2)
      refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
      refine memG (a := Form.eq (.var N) (.var (N + 1))) (by simp) fun hEq => ?_
      refine memG (a := Form.neg (.lt (.var N) (.var (N + 1)))) (by simp) fun hNLt => ?_
      refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
      refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
      have hLtS := iffER (ltSuccIff (.var N) (.var (N + 1))) (orIR hEq)
      have hCt2S := closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (foldSucc_const (tbV (N + 1) (by omega))) hCt2
      have hClExp := closeF_iff_or (tb8 (by omega) henv)
        (termBelow_ltnO (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_ltnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2))
        (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_trueF 800) (termBelow_falseF 800)
        (closeF_ltn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (termBelow_trueF 800) hCt1 hCt2S (foldBinR_const_pos 4 true false (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))) hLtS))
        (closeF_ltn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (termBelow_falseF 800) hCt1 hCt2S (foldBinR_const_pos 5 true true (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))) hLtS))
        (closeF_ltn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_falseF 800) hCt1 hCt2 (foldBinR_const_neg 4 true false (tbV N (by omega)) (tbV (N + 1) (by omega)) hNLt))
        (closeF_ltn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_trueF 800) hCt1 hCt2 (foldBinR_const_neg 5 true true (tbV N (by omega)) (tbV (N + 1) (by omega)) hNLt))
        (closeF_eqn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_trueF 800) hCt1 hCt2 (foldBinR_const_pos 2 false false (tbV N (by omega)) (tbV (N + 1) (by omega)) hEq))
        (closeF_eqn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_falseF 800) hCt1 hCt2 (foldBinR_const_pos 3 false true (tbV N (by omega)) (tbV (N + 1) (by omega)) hEq))
      let fL := orF falseF (orF falseF trueF); let fR := orF (andF trueF falseF) trueF; let fExp := andF fL fR
      have hfL : TermBelow 800 fL := termBelow_orF (termBelow_falseF 800) (termBelow_orF (termBelow_falseF 800) (termBelow_trueF 800))
      have hfR : TermBelow 800 fR := termBelow_orF (termBelow_andF (termBelow_trueF 800) (termBelow_falseF 800)) (termBelow_trueF 800)
      have hfExp : TermBelow 800 fExp := termBelow_andF hfL hfR
      have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv) hqO (tb8 (by omega) hf) hfExp
        (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
          (termBelow_zero 800) (tb8 (by omega) henv) hqO (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
      have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
      have hN0 := normLeP_finiteNum_of_cap (n := 0) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hN2 := normLeP_finiteNum_of_cap (n := 2) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hN4 := normLeP_finiteNum_of_cap (n := 4) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hN5 := normLeP_finiteNum_of_cap (n := 5) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hOkOr {Δ' : List Form} : Prov Δ' _ := formOk_or (termBelow_nilL 800) (termBelow_falseF 800) (termBelow_trueF 800) (formOk_false (termBelow_nilL 800)) (formOk_true (termBelow_nilL 800))
      have hOkL {Δ' : List Form} : Prov Δ' _ := formOk_or (termBelow_nilL 800) (termBelow_falseF 800) (termBelow_orF (termBelow_falseF 800) (termBelow_trueF 800)) (formOk_false (termBelow_nilL 800)) hOkOr
      have hOkR {Δ' : List Form} : Prov Δ' _ := formOk_or (termBelow_nilL 800) (termBelow_andF (termBelow_trueF 800) (termBelow_falseF 800)) (termBelow_trueF 800)
        (formOk_and (termBelow_nilL 800) (termBelow_trueF 800) (termBelow_falseF 800) (formOk_true (termBelow_nilL 800)) (formOk_false (termBelow_nilL 800))) (formOk_true (termBelow_nilL 800))
      let GL1 := consL fL Γ; let GL2 := consL (orF falseF trueF) GL1
      have hGL1 : TermBelow 800 GL1 := termBelow_consL hfL (tb8 (by omega) hG)
      have hGL2 : TermBelow 800 GL2 := termBelow_consL (termBelow_orF (termBelow_falseF 800) (termBelow_trueF 800)) hGL1
      have hVL0 := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) hGL2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 0) hN0 (memL_head (termBelow_trueF 800) hGL2)
      have hVL1 := valid_or2 paOracle (tb8 (by omega) hp) (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)) hGL2
        (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_finiteNum 2) hN2
        (memL_head (termBelow_orF (termBelow_falseF 800) (termBelow_trueF 800)) hGL1) hOkOr (addOneLt_finiteNum (m := 0) (n := 2) (by omega)) hVL0
      have hVL2 := valid_or2 paOracle (tb8 (by omega) hp) (termBelow_falseF 800) (termBelow_orF (termBelow_falseF 800) (termBelow_trueF 800))
        (termBelow_tagT 2 (termBelow_pair3T (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)))) hGL1
        (termBelow_finiteNum 800 4) (termBelow_finiteNum 800 2) (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_finiteNum 4) hN4
        (memL_head hfL (tb8 (by omega) hG)) hOkL (addOneLt_finiteNum (m := 2) (n := 4) (by omega)) hVL1
      let GR1 := consL fR Γ
      have hGR1 : TermBelow 800 GR1 := termBelow_consL hfR (tb8 (by omega) hG)
      have hVR0 := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) hGR1) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 0) hN0 (memL_head (termBelow_trueF 800) hGR1)
      have hVR1 := valid_or2 paOracle (tb8 (by omega) hp) (termBelow_andF (termBelow_trueF 800) (termBelow_falseF 800)) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)) hGR1
        (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_finiteNum 2) hN2
        (memL_head hfR (tb8 (by omega) hG)) hOkR (addOneLt_finiteNum (m := 0) (n := 2) (by omega)) hVR0
      let dL := pOr2 falseF (orF falseF trueF) (pOr2 falseF trueF pTrue)
      let dR := pOr2 (andF trueF falseF) trueF pTrue
      have hdL : TermBelow 800 dL := termBelow_tagT 2 (termBelow_pair3T (termBelow_falseF 800) (termBelow_orF (termBelow_falseF 800) (termBelow_trueF 800)) (termBelow_tagT 2 (termBelow_pair3T (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)))))
      have hdR : TermBelow 800 dR := termBelow_tagT 2 (termBelow_pair3T (termBelow_andF (termBelow_trueF 800) (termBelow_falseF 800)) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)))
      have hVA := valid_and paOracle (tb8 (by omega) hp) hfL hfR hdL hdR (tb8 (by omega) hG)
        (termBelow_finiteNum 800 5) (termBelow_finiteNum 800 4) (termBelow_finiteNum 800 2) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 5) hN5 hMemExp (formOk_and (termBelow_nilL 800) hfL hfR hOkL hOkR)
        (ltO_finiteNum (m := 4) (n := 5) (by omega)) (ltO_finiteNum (m := 2) (n := 5) (by omega)) hVL2 hVR1
      exact stepRes_of_finiteNum (tb8 (by omega) hp) (termBelow_tagT 3 (termBelow_pair4T hfL hfR hdL hdR))
        (tb8 (by omega) hG) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs) hVA (w hrepα) (w hnormα)
    · -- Subcase 3: ¬(m1 < m2) ∧ m1 ≠ m2 (hence ¬(m1 < succ m2))
      refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
      refine memG (a := Form.neg (.eq (.var N) (.var (N + 1)))) (by simp) fun hNe => ?_
      refine memG (a := Form.neg (.lt (.var N) (.var (N + 1)))) (by simp) fun hNLt => ?_
      refine memG (a := CloseT env t1 (constF (.var N))) (by simp) fun hCt1 => ?_
      refine memG (a := CloseT env t2 (constF (.var (N + 1)))) (by simp) fun hCt2 => ?_
      have hNLtS := negI (ltSuccE assumeHead (negE (weakHead (weakHead hNLt)) assumeHead) (negE (weakHead (weakHead hNe)) assumeHead))
      have hCt2S := closeT_ts (tb8 (by omega) henv) (tb8 (by omega) ht2) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (foldSucc_const (tbV (N + 1) (by omega))) hCt2
      have hClExp := closeF_iff_or (tb8 (by omega) henv)
        (termBelow_ltnO (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2))) (termBelow_ltnO (tb8 (by omega) ht1) (tb8 (by omega) ht2)) (termBelow_eqnO (tb8 (by omega) ht1) (tb8 (by omega) ht2))
        (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_trueF 800) (termBelow_falseF 800) (termBelow_trueF 800)
        (closeF_ltn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (termBelow_falseF 800) hCt1 hCt2S (foldBinR_const_neg 4 true false (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))) hNLtS))
        (closeF_ltn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (termBelow_tsO (tb8 (by omega) ht2)) (termBelow_constF (tbV N (by omega))) (termBelow_constF (termBelow_succ (tbV (N + 1) (by omega)))) (termBelow_trueF 800) hCt1 hCt2S (foldBinR_const_neg 5 true true (tbV N (by omega)) (termBelow_succ (tbV (N + 1) (by omega))) hNLtS))
        (closeF_ltn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_falseF 800) hCt1 hCt2 (foldBinR_const_neg 4 true false (tbV N (by omega)) (tbV (N + 1) (by omega)) hNLt))
        (closeF_ltn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_trueF 800) hCt1 hCt2 (foldBinR_const_neg 5 true true (tbV N (by omega)) (tbV (N + 1) (by omega)) hNLt))
        (closeF_eqn_pos (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_falseF 800) hCt1 hCt2 (foldBinR_const_neg 2 false false (tbV N (by omega)) (tbV (N + 1) (by omega)) hNe))
        (closeF_eqn_neg (tb8 (by omega) henv) (tb8 (by omega) ht1) (tb8 (by omega) ht2) (termBelow_constF (tbV N (by omega))) (termBelow_constF (tbV (N + 1) (by omega))) (termBelow_trueF 800) hCt1 hCt2 (foldBinR_const_neg 3 false true (tbV N (by omega)) (tbV (N + 1) (by omega)) hNe))
      let fL := orF trueF (orF falseF falseF); let fR := orF (andF trueF trueF) falseF; let fExp := andF fL fR
      have hfL : TermBelow 800 fL := termBelow_orF (termBelow_trueF 800) (termBelow_orF (termBelow_falseF 800) (termBelow_falseF 800))
      have hfR : TermBelow 800 fR := termBelow_orF (termBelow_andF (termBelow_trueF 800) (termBelow_trueF 800)) (termBelow_falseF 800)
      have hfExp : TermBelow 800 fExp := termBelow_andF hfL hfR
      have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv) hqO (tb8 (by omega) hf) hfExp
        (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
          (termBelow_zero 800) (tb8 (by omega) henv) hqO (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
      have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
      have hN0 := normLeP_finiteNum_of_cap (n := 0) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hN1 := normLeP_finiteNum_of_cap (n := 1) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hN2 := normLeP_finiteNum_of_cap (n := 2) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hN3 := normLeP_finiteNum_of_cap (n := 3) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hN4 := normLeP_finiteNum_of_cap (n := 4) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega)
      have hOkAnd {Δ' : List Form} : Prov Δ' _ := formOk_and (termBelow_nilL 800) (termBelow_trueF 800) (termBelow_trueF 800) (formOk_true (termBelow_nilL 800)) (formOk_true (termBelow_nilL 800))
      have hOkL {Δ' : List Form} : Prov Δ' _ := formOk_or (termBelow_nilL 800) (termBelow_trueF 800) (termBelow_orF (termBelow_falseF 800) (termBelow_falseF 800))
        (formOk_true (termBelow_nilL 800)) (formOk_or (termBelow_nilL 800) (termBelow_falseF 800) (termBelow_falseF 800) (formOk_false (termBelow_nilL 800)) (formOk_false (termBelow_nilL 800)))
      have hOkR {Δ' : List Form} : Prov Δ' _ := formOk_or (termBelow_nilL 800) (termBelow_andF (termBelow_trueF 800) (termBelow_trueF 800)) (termBelow_falseF 800) hOkAnd (formOk_false (termBelow_nilL 800))
      let GL1 := consL fL Γ
      have hGL1 : TermBelow 800 GL1 := termBelow_consL hfL (tb8 (by omega) hG)
      have hVL0 := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) hGL1) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 0) hN0 (memL_head (termBelow_trueF 800) hGL1)
      have hVL1 := valid_or1 paOracle (tb8 (by omega) hp) (termBelow_trueF 800) (termBelow_orF (termBelow_falseF 800) (termBelow_falseF 800))
        (termBelow_tagT 0 (termBelow_zero 800)) hGL1 (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 2) hN2 (memL_head hfL (tb8 (by omega) hG)) hOkL (addOneLt_finiteNum (m := 0) (n := 2) (by omega)) hVL0
      let GR1 := consL fR Γ; let GR2 := consL (andF trueF trueF) GR1
      have hGR1 : TermBelow 800 GR1 := termBelow_consL hfR (tb8 (by omega) hG)
      have hGR2 : TermBelow 800 GR2 := termBelow_consL (termBelow_andF (termBelow_trueF 800) (termBelow_trueF 800)) hGR1
      have hVT := valid_true paOracle (tb8 (by omega) hp) (termBelow_consL (termBelow_trueF 800) hGR2) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 0) hN0 (memL_head (termBelow_trueF 800) hGR2)
      have hVR1 := valid_and paOracle (tb8 (by omega) hp) (termBelow_trueF 800) (termBelow_trueF 800)
        (termBelow_tagT 0 (termBelow_zero 800)) (termBelow_tagT 0 (termBelow_zero 800)) hGR2
        (termBelow_finiteNum 800 1) (termBelow_finiteNum 800 0) (termBelow_finiteNum 800 0) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 1) hN1 (memL_head (termBelow_andF (termBelow_trueF 800) (termBelow_trueF 800)) hGR1) hOkAnd
        (ltO_finiteNum (m := 0) (n := 1) (by omega)) (ltO_finiteNum (m := 0) (n := 1) (by omega)) hVT hVT
      have hVR2 := valid_or1 paOracle (tb8 (by omega) hp) (termBelow_andF (termBelow_trueF 800) (termBelow_trueF 800)) (termBelow_falseF 800)
        (termBelow_tagT 3 (termBelow_pair4T (termBelow_trueF 800) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)) (termBelow_tagT 0 (termBelow_zero 800))))
        hGR1 (termBelow_finiteNum 800 3) (termBelow_finiteNum 800 1) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 3) hN3 (memL_head hfR (tb8 (by omega) hG)) hOkR (addOneLt_finiteNum (m := 1) (n := 3) (by omega)) hVR1
      let dL := pOr1 trueF (orF falseF falseF) pTrue
      let dR := pOr1 (andF trueF trueF) falseF (pAnd trueF trueF pTrue pTrue)
      have hdL : TermBelow 800 dL := termBelow_tagT 1 (termBelow_pair3T (termBelow_trueF 800) (termBelow_orF (termBelow_falseF 800) (termBelow_falseF 800)) (termBelow_tagT 0 (termBelow_zero 800)))
      have hdR : TermBelow 800 dR := termBelow_tagT 1 (termBelow_pair3T (termBelow_andF (termBelow_trueF 800) (termBelow_trueF 800)) (termBelow_falseF 800) (termBelow_tagT 3 (termBelow_pair4T (termBelow_trueF 800) (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800)) (termBelow_tagT 0 (termBelow_zero 800)))))
      have hVA := valid_and paOracle (tb8 (by omega) hp) hfL hfR hdL hdR (tb8 (by omega) hG)
        (termBelow_finiteNum 800 4) (termBelow_finiteNum 800 2) (termBelow_finiteNum 800 3) (tb8 (by omega) hr) (tb8 (by omega) hs)
        (isCNF_finiteNum 4) hN4 hMemExp (formOk_and (termBelow_nilL 800) hfL hfR hOkL hOkR)
        (ltO_finiteNum (m := 2) (n := 4) (by omega)) (ltO_finiteNum (m := 3) (n := 4) (by omega)) hVL1 hVR2
      exact stepRes_of_finiteNum (tb8 (by omega) hp) (termBelow_tagT 3 (termBelow_pair4T hfL hfR hdL hdR))
        (tb8 (by omega) hG) (tb8 (by omega) hi) (tb8 (by omega) hα) (tb8 (by omega) hr) (tb8 (by omega) hs) hVA (w hrepα) (w hnormα)

/-! ## 3. Hilbert Case 19 (`Ind`) -/

/-- Case 19 (`Ind`): `p_o = impO q0 (impO (allO x (impO a_o r_o)) (allO x a_o))`. -/
theorem lazyRow_case19_ind {Δ : List Form} {N : Nat}
    {p ctx cap rb i env p_o f Γ α r s x a_o q0 r_o : Term}
    (hN : N + 8 ≤ 800) (hΔ : CtxFreeBelow N Δ)
    (hp : TermBelow N p) (hctx : TermBelow N ctx) (hcap : TermBelow N cap)
    (hi : TermBelow N i) (henv : TermBelow N env) (hpo : TermBelow N p_o)
    (hf : TermBelow N f) (hG : TermBelow N Γ) (hα : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hx : TermBelow N x) (hao : TermBelow N a_o) (hq0 : TermBelow N q0) (hro : TermBelow N r_o)
    (hep : Prov Δ (.eq p (pairT ctx cap))) (hcapEq : Prov Δ (.eq cap (capOf rb))) (hpoLe : Prov Δ (.le p_o rb))
    (heo : Prov Δ (EnvOk nilL env)) (heb : Prov Δ (EnvBound env s))
    (hcl : Prov Δ (CloseF .zero env p_o f)) (hmem : Prov Δ (MemL f Γ))
    (hrepα : Prov Δ (RepeatOmegaO oneO (rowOrdCount i) α)) (hnormα : Prov Δ (NormLeP p α s))
    (hpoEq : Prov Δ (.eq p_o (impO q0 (impO (allO x (impO a_o r_o)) (allO x a_o)))))
    (hSS0 : Prov Δ (SafeSubstO x tzO a_o)) (hSS1 : Prov Δ (SafeSubstO x (tsO (tvO x)) a_o))
    (hSF0 : Prov Δ (SubstFO x tzO a_o q0)) (hSF1 : Prov Δ (SubstFO x (tsO (tvO x)) a_o r_o))
    (hFA : Prov Δ (IsFormO a_o)) (hFQ0 : Prov Δ (IsFormO q0)) (hFR : Prov Δ (IsFormO r_o)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hQ : AllFreeBelow N (StepRes paOracle p Γ α r s) := allFreeBelow_stepRes paOracle hp hG hα hr hs
  let env1 := consL (bindVar x) env
  have henv1 : TermBelow N env1 := termBelow_consL (termBelow_bindVar hx) henv
  have hEb1 : Prov Δ (EnvBound env1 s) := envBound_bindVar (tb8 (by omega) hx) (tb8 (by omega) henv) (tb8 (by omega) hs) heb
  -- N: a, N+1: na, N+2: nr, N+3: nq0, N+4: an0 (InstF x 0 na), N+5: k (RankF a)
  refine withCloseFPos (by omega) hΔ hQ henv1 hao (tb8 (by omega) hs) hFA hEb1 fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv1) (termBelow_mono (by omega) hao) (tb8 (by omega) hs) (weakHead hFA) (weakHead hEb1) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv1) (termBelow_mono (by omega) hro) (tb8 (by omega) hs) (weakHead (weakHead hFR)) (weakHead (weakHead hEb1)) fun hΔ => ?_
  refine withCloseFNeg (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_mono (by omega) henv) (termBelow_mono (by omega) hq0) (tb8 (by omega) hs) (weakHead (weakHead (weakHead hFQ0))) (weakHead (weakHead (weakHead heb))) fun hΔ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w4 => ?_
  have hEo1 := envOk_bindVar (termBelow_nilL 800) (tb8 (by omega) hx) (tb8 (by omega) henv) (w4 heo)
  refine useH (closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv1) (tb8 (by omega) hao) (tbV N (by omega)) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (assume (by simp)) hEo1) fun hOkA4 => ?_
  refine useH (closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv1) (tb8 (by omega) hao) (tbV (N + 1) (by omega)) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (assume (by simp [Term.num])) hEo1) fun hOkNa4 => ?_
  refine withInstF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800))
    (tbV (N + 1) (by omega)) (termBelow_mono (by omega) hx) (termBelow_zero _) hOkNa4 fun hΔ => ?_
  refine withRankF (by omega) hΔ (allFreeBelow_mono (by omega) hQ) (termBelow_consL (tb8 (by omega) hx) (termBelow_nilL 800)) (tbV N (by omega)) (weakHead hOkA4) fun _ => ?_
  refine liftG Δ (by intro g hg; repeat (first | exact hg | apply List.mem_cons_of_mem)) fun w => ?_
  refine memG (a := CloseF .zero env1 a_o (.var N)) (by simp) fun hClA => ?_
  refine memG (a := CloseF (.succ .zero) env1 a_o (.var (N + 1))) (by simp) fun hClNa => ?_
  refine memG (a := CloseF (.succ .zero) env1 r_o (.var (N + 2))) (by simp) fun hClNr => ?_
  refine memG (a := CloseF (.succ .zero) env q0 (.var (N + 3))) (by simp) fun hClNq0 => ?_
  refine memG (a := InstF x .zero (.var (N + 1)) (.var (N + 4))) (by simp) fun hInst0 => ?_
  refine memG (a := RankF (.var N) (.var (N + 5))) (by simp) fun hRk => ?_
  -- Show an0 = nq0 → InstF x 0 na nq0
  have hClAn0 := instF_closeF (termBelow_num 800 1) (tb8 (by omega) hx) (tb8 (by omega) henv) (termBelow_zero 800)
    (tb8 (by omega) hao) (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega)) hClNa hInst0
  have hClNq01 := impE (andER (closeF_substFO (tb8 (by omega) hx) (termBelow_tzO 800) (tb8 (by omega) hao) (tb8 (by omega) hq0)
    (termBelow_num 800 1) (tb8 (by omega) henv) (termBelow_zero 800) (tbV (N + 3) (by omega)) (w hSF0) (w hSS0) (closeT_tz (tb8 (by omega) henv)))) hClNq0
  have hAn0Eq := closeF_unique (termBelow_num 800 1) (termBelow_consL (termBelow_bindVal (tb8 (by omega) hx) (termBelow_zero 800)) (tb8 (by omega) henv))
    (tb8 (by omega) hao) (tbV (N + 4) (by omega)) (tbV (N + 3) (by omega)) hClAn0 hClNq01
  have hInstNq0 := instF_congr (tb8 (by omega) hx) (termBelow_zero 800) (tbV (N + 1) (by omega)) (tbV (N + 4) (by omega))
    (tb8 (by omega) hx) (termBelow_zero 800) (tbV (N + 1) (by omega)) (tbV (N + 3) (by omega)) (eqRefl _) (eqRefl _) (eqRefl _) hAn0Eq hInst0
  -- Forward CloseF & MemL
  let F2 := exF x (andF (.var N) (.var (N + 2))); let F3 := allF x (.var N)
  let R1 := orF F2 F3; let fExp := orF (.var (N + 3)) R1
  have hF2 : TermBelow 800 F2 := termBelow_exF (tb8 (by omega) hx) (termBelow_andF (tbV N (by omega)) (tbV (N + 2) (by omega)))
  have hF3 : TermBelow 800 F3 := termBelow_allF (tb8 (by omega) hx) (tbV N (by omega))
  have hR1 : TermBelow 800 R1 := termBelow_orF hF2 hF3
  have hfExp : TermBelow 800 fExp := termBelow_orF (tbV (N + 3) (by omega)) hR1
  have hClF2 := closeF_all_neg (tb8 (by omega) henv) (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) hao) (tb8 (by omega) hro))
    (termBelow_andF (tbV N (by omega)) (tbV (N + 2) (by omega)))
    (closeF_imp_neg (tb8 (by omega) henv1) (tb8 (by omega) hao) (tb8 (by omega) hro) (tbV N (by omega)) (tbV (N + 2) (by omega)) hClA hClNr)
  have hClF3 := closeF_all_pos (tb8 (by omega) henv) (tb8 (by omega) hx) (tb8 (by omega) hao) (tbV N (by omega)) hClA
  have hClExp := closeF_imp_pos (tb8 (by omega) henv) (tb8 (by omega) hq0)
    (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) hao) (tb8 (by omega) hro))) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hao)))
    (tbV (N + 3) (by omega)) hR1 hClNq0
    (closeF_imp_pos (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) hao) (tb8 (by omega) hro))) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hao)) hF2 hF3 hClF2 hClF3)
  have hFEq := closeF_unique (termBelow_zero 800) (tb8 (by omega) henv)
    (termBelow_impO (tb8 (by omega) hq0) (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) hao) (tb8 (by omega) hro))) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hao))))
    (tb8 (by omega) hf) hfExp
    (closeF_congr (termBelow_zero 800) (tb8 (by omega) henv) (tb8 (by omega) hpo) (tb8 (by omega) hf)
      (termBelow_zero 800) (tb8 (by omega) henv)
      (termBelow_impO (tb8 (by omega) hq0) (termBelow_impO (termBelow_allO (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) hao) (tb8 (by omega) hro))) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hao))))
      (tb8 (by omega) hf) (eqRefl _) (eqRefl _) (w hpoEq) (eqRefl _) (w hcl)) hClExp
  have hMemExp := memL_congr (tb8 (by omega) hf) (tb8 (by omega) hG) hfExp (tb8 (by omega) hG) hFEq (eqRefl _) (w hmem)
  have hOkNq0 := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (tb8 (by omega) hq0) (tbV (N + 3) (by omega)) (termBelow_nilL 800) hClNq0 (w heo)
  have hOkF2 := closeF_formOk (termBelow_num 800 1) (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (termBelow_impO (tb8 (by omega) hao) (tb8 (by omega) hro))) hF2 (termBelow_nilL 800) hClF2 (w heo)
  have hOkF3 := closeF_formOk (termBelow_zero 800) (tb8 (by omega) henv) (termBelow_allO (tb8 (by omega) hx) (tb8 (by omega) hao)) hF3 (termBelow_nilL 800) hClF3 (w heo)
  have hOkR1 := formOk_or (termBelow_nilL 800) hF2 hF3 hOkF2 hOkF3
  have hOkExp := formOk_or (termBelow_nilL 800) (tbV (N + 3) (by omega)) hR1 hOkNq0 hOkR1
  -- Rank bound: 4*k + 4 ≤ cap
  have hKLe := leTransCtx (closeF_rankF_le (termBelow_zero 800) (tb8 (by omega) henv1) (tb8 (by omega) hao) (tbV N (by omega)) (tbV (N + 5) (by omega)) hClA hRk)
    (leTransCtx (le_allO_body x a_o) (leTransCtx (le_impO_right _ _) (leTransCtx (leRwR _ (eqSymm (w hpoEq)) (le_impO_right _ _)) (w hpoLe))))
  have h4kCap := leRwR _ (eqSymm (w hcapEq)) (mul4_add_le_capOf (c := 4) hKLe (by omega))
  -- Build leaf at omegaO = consO oneO (finiteNum 0) + 4 pOrs up to consO oneO (finiteNum 8)
  let G1 := consL (.var (N + 3)) Γ; let G2 := consL R1 G1; let G3 := consL F2 G2; let G4 := consL F3 G3
  have hG1 : TermBelow 800 G1 := termBelow_consL (tbV (N + 3) (by omega)) (tb8 (by omega) hG)
  have hG2 : TermBelow 800 G2 := termBelow_consL hR1 hG1
  have hG3 : TermBelow 800 G3 := termBelow_consL hF2 hG2
  have hG4 : TermBelow 800 G4 := termBelow_consL hF3 hG3
  have hLeaf := valid_allLeaf paOracle (tb8 (by omega) hp) (tb8 (by omega) hx) (tbV N (by omega))
    (termBelow_tagAllInd (tb8 (by omega) henv) (tb8 (by omega) hao) (tb8 (by omega) hro))
    hG4 (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 0)) (tb8 (by omega) hr) (tb8 (by omega) hs)
    (isCNF_omega_add 0)
    (normLeP_omega_add_of_cap (m := 0) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
    (memL_head hF3 hG3) hOkF3
    (paOracle_allLeaf_ind (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) henv)
      (tb8 (by omega) hao) (tb8 (by omega) hro) (tb8 (by omega) hx) (tbV N (by omega)) (tbV (N + 1) (by omega))
      (tbV (N + 2) (by omega)) (tbV (N + 3) (by omega)) (tbV (N + 5) (by omega)) hG4 (termBelow_omegaO 800)
      (w hep) (w heo) hClA hClNa hClNr (w hSS1) (w hSF1) hInstNq0
      (memL_tail (tbV (N + 3) (by omega)) hF3 hG3 (memL_tail (tbV (N + 3) (by omega)) hF2 hG2 (memL_tail (tbV (N + 3) (by omega)) hR1 hG1 (memL_head (tbV (N + 3) (by omega)) (tb8 (by omega) hG)))))
      (memL_tail hF2 hF3 hG3 (memL_head hF2 hG2)) hRk h4kCap (eqRefl _))
  let d0 := pAllLeaf x (.var N) (tagAllInd env a_o r_o)
  let d1 := pOr2 F2 F3 d0; let d2 := pOr1 F2 F3 d1; let d3 := pOr2 (.var (N + 3)) R1 d2
  have hd0 : TermBelow 800 d0 := termBelow_tagT 6 (termBelow_pair3T (tb8 (by omega) hx) (tbV N (by omega)) (termBelow_tagAllInd (tb8 (by omega) henv) (tb8 (by omega) hao) (tb8 (by omega) hro)))
  have hd1 : TermBelow 800 d1 := termBelow_tagT 2 (termBelow_pair3T hF2 hF3 hd0)
  have hd2 : TermBelow 800 d2 := termBelow_tagT 1 (termBelow_pair3T hF2 hF3 hd1)
  have hd3 : TermBelow 800 d3 := termBelow_tagT 2 (termBelow_pair3T (tbV (N + 3) (by omega)) hR1 hd2)
  have hO1 := valid_or2 paOracle (tb8 (by omega) hp) hF2 hF3 hd0 hG3
    (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 2)) (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 0))
    (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_omega_add 2)
    (normLeP_omega_add_of_cap (m := 2) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
    (memL_tail hR1 hF2 hG2 (memL_head hR1 hG1)) hOkR1 (addOneLt_omega_add 0) hLeaf
  have hO2 := valid_or1 paOracle (tb8 (by omega) hp) hF2 hF3 hd1 hG2
    (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 4)) (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 2))
    (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_omega_add 4)
    (normLeP_omega_add_of_cap (m := 4) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
    (memL_head hR1 hG1) hOkR1 (addOneLt_omega_add 2) hO1
  have hO3 := valid_or2 paOracle (tb8 (by omega) hp) (tbV (N + 3) (by omega)) hR1 hd2 hG1
    (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 6)) (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 4))
    (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_omega_add 6)
    (normLeP_omega_add_of_cap (m := 6) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
    (memL_tail hfExp (tbV (N + 3) (by omega)) (tb8 (by omega) hG) hMemExp) hOkExp (addOneLt_omega_add 4) hO2
  have hO4 := valid_or1 paOracle (tb8 (by omega) hp) (tbV (N + 3) (by omega)) hR1 hd3 (tb8 (by omega) hG)
    (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 8)) (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 6))
    (tb8 (by omega) hr) (tb8 (by omega) hs) (isCNF_omega_add 8)
    (normLeP_omega_add_of_cap (m := 8) (tb8 (by omega) hp) (tb8 (by omega) hctx) (tb8 (by omega) hcap) (tb8 (by omega) hs) (w hep) (w hcapEq) (by omega))
    hMemExp hOkExp (addOneLt_omega_add 6) hO3
  exact stepRes_intro paOracle (tb8 (by omega) hp) (termBelow_tagT 1 (termBelow_pair3T (tbV (N + 3) (by omega)) hR1 hd3))
    (tb8 (by omega) hG) (tb8 (by omega) hα) (termBelow_consO (termBelow_oneO 800) (termBelow_finiteNum 800 8))
    (tb8 (by omega) hr) (tb8 (by omega) hs) (tb8 (by omega) hs)
    hO4 (omega_add_lt_rowOrd 8 (tb8 (by omega) hi) (tb8 (by omega) hα) (w hrepα))
    (leRefl s) (stepBoundP_self_of_normLeP (tb8 (by omega) hp) (tb8 (by omega) hα) (tb8 (by omega) hs) (w hnormα))

/-! ## 4. Full Lazy-Row Dispatch (`paOracle_lazyRow_step`) & Headline `paOracle_lazyLeaf_step` -/

private theorem tbTuple11 (N : Nat) (hN : 11 ≤ N) :
    TermBelow N (tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)) :=
  termBelow_tuple11T (tbV 0 (by omega)) (tbV 1 (by omega)) (tbV 2 (by omega)) (tbV 3 (by omega)) (tbV 4 (by omega))
    (tbV 5 (by omega)) (tbV 6 (by omega)) (tbV 7 (by omega)) (tbV 8 (by omega)) (tbV 9 (by omega)) (tbV 10 (by omega))

theorem paOracle_lazyRow_step {Δ : List Form} {p tag Γ α r s : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hG : TermBelow 800 Γ)
    (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hnorm : Prov Δ (NormLeP p α s)) (hrow : Prov Δ (paLazyRow p tag Γ α r s)) :
    Prov Δ (StepRes paOracle p Γ α r s) := by
  have hClosed : Derives (allList [30, 31, 32, 33, 34, 35]
      (.imp (NormLeP (.var 30) (.var 33) (.var 35))
      (.imp (paLazyRow (.var 30) (.var 31) (.var 32) (.var 33) (.var 34) (.var 35))
        (StepRes paOracle (.var 30) (.var 32) (.var 33) (.var 34) (.var 35))))) := by
    refine allList_allI_nil _ _ (impI (impI ?_))
    have hFrOut : ∀ z, (z < 30 ∨ 36 ≤ z) →
        FreshInCtx z [NormLeP (.var 30) (.var 33) (.var 35)] ∧
        z ∉ (StepRes paOracle (.var 30) (.var 32) (.var 33) (.var 34) (.var 35)).freeVars ∧
        z ∉ (paLazyRow (.var 30) (.var 31) (.var 32) (.var 33) (.var 34) (.var 35)).freeVars := fun z hz => by
      refine ⟨freshInCtx_cons (fun hm => by rcases normLeP_freeVars (.var 30) (.var 33) (.var 35) z hm with h | h | h <;> (simp [Term.vars] at h; omega)) (freshInCtx_nil _),
        fun hm => by rcases stepRes_freeVars paOracle (.var 30) (.var 32) (.var 33) (.var 34) (.var 35) z hm with h | h | h | h | h <;> (simp [Term.vars] at h; omega),
        fun hm => by rcases paOracle.lazyLeaf_freeVars (.var 30) (.var 31) (.var 32) (.var 33) (.var 34) (.var 35) z (by simp [paOracle, paLazyLeaf, Form.or, Form.freeVars, hm]) with h | h | h | h | h | h <;> (simp [Term.vars] at h; omega)⟩
    -- Unpack paLazyRow [ov0..ov3] → [36=i, 37=env, 38=p_o, 39=f]
    refine exE_list_fresh_head [ov0, ov1, ov2, ov3] [36, 37, 38, 39] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (ctxRowCap_boundIn _ _ _ _) (allBoundIn_and (envOk_boundIn _ _)
        (allBoundIn_and (envBound_boundIn _ _) (allBoundIn_and (closeF_boundIn _ _ _ _) (allBoundIn_and (memL_boundIn _ _) (repeatOmegaO_boundIn _ _ _)))))))
      (fun y hy => ⟨(hFrOut y (by have := ov_ge hy; omega)).1, (hFrOut y (by have := ov_ge hy; omega)).2.1⟩)
      (fun v hv => hFrOut v (by simp at hv; omega)) ?_
    simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, Form.subst,
      tagLazyRow, tagT_subst, pair3T_subst, consO_subst, rowOrdCount_subst,
      ctxRowCap_subst, envOk_subst, envBound_subst, closeF_subst, memL_subst, repeatOmegaO_subst, Term.subst, ↓reduceIte, if_neg]
    -- Push CtxRowCap to head and unpack into [0..10, 29]
    refine cut (andEL (andER assumeHead)) ?_
    have hFrIn : ∀ z, (z < 30 ∨ 40 ≤ z) →
        FreshInCtx z
          [(.and (.eq (.var 31) (tagLazyRow (.var 36) (.var 37) (.var 38)))
           (.and (CtxRowCap (.var 30) (.var 36) (.var 38) (.var 34))
           (.and (EnvOk nilL (.var 37))
           (.and (EnvBound (.var 37) (.var 35))
           (.and (CloseF .zero (.var 37) (.var 38) (.var 39))
           (.and (MemL (.var 39) (.var 32))
                 (RepeatOmegaO oneO (rowOrdCount (.var 36)) (.var 33)))))))),
           NormLeP (.var 30) (.var 33) (.var 35)] ∧
        z ∉ (StepRes paOracle (.var 30) (.var 32) (.var 33) (.var 34) (.var 35)).freeVars := fun z hz => by
      refine ⟨freshInCtx_cons (fun hm => by
          simp only [Form.and, Form.freeVars, List.mem_append, tagLazyRow, tagT_vars, pair3T_vars, Term.vars, List.mem_singleton] at hm
          rcases hm with (rfl | rfl | rfl | rfl) | h1 | h2 | h3 | h4 | h5 | h6
          · omega
          · omega
          · omega
          · omega
          · rcases ctxRowCap_freeVars (.var 30) (.var 36) (.var 38) (.var 34) z h1 with h | h | h | h <;> (simp [Term.vars] at h; omega)
          · rcases envOk_freeVars nilL (.var 37) z h2 with h | h
            · simp [Term.vars] at h
            · simp [Term.vars] at h; omega
          · have h := (pairT_vars (.var 37) (.var 35) z).mp (hornDerivable_freeVars envBoundBody_valid _ z h3); simp [Term.vars] at h; omega
          · have h := (pair4T_vars .zero (.var 37) (.var 38) (.var 39) z).mp (hornDerivable_freeVars closeFBody_valid _ z h4); simp [Term.vars] at h; omega
          · have h := (pairT_vars (.var 39) (.var 32) z).mp (hornDerivable_freeVars memLBody_valid _ z h5); simp [Term.vars] at h; omega
          · have h := (pair3T_vars oneO (rowOrdCount (.var 36)) (.var 33) z).mp (hornDerivable_freeVars repeatOmegaBody_valid _ z h6)
            simp [consO_vars, rowOrdCount, Term.vars, Term.num] at h; omega)
        (freshInCtx_cons (fun hm => by rcases normLeP_freeVars (.var 30) (.var 33) (.var 35) z hm with h | h | h <;> (simp [Term.vars] at h; omega)) (freshInCtx_nil _)),
        fun hm => by rcases stepRes_freeVars paOracle (.var 30) (.var 32) (.var 33) (.var 34) (.var 35) z hm with h | h | h | h | h <;> (simp [Term.vars] at h; omega)⟩
    refine ctxRowCap_unpack (tbV 30 (by omega)) (tbV 36 (by omega)) (tbV 38 (by omega)) (tbV 34 (by omega))
      (by simp [Term.vars]) (by simp [Term.vars])
      (fun y hy => hFrIn y (by simp [ctxVars] at hy; omega))
      (fun v hv => ⟨(hFrIn v (by simp at hv; omega)).1, (hFrIn v (by simp at hv; omega)).2,
        by simp [Term.vars]; simp at hv; omega, by simp [Term.vars]; simp at hv; omega,
        by simp [Term.vars]; simp at hv; omega, by simp [Term.vars]; simp at hv; omega⟩) ?_
    -- Now stack is: 0:CtxUnpacked, 1:LazyRowBody, 2:NormLeP
    have hCtx40 : CtxFreeBelow 40 _ := ctxFreeBelow_cons
      (allFreeBelow_and (allFreeBelow_eq (tbV 30 (by omega)) (termBelow_pairT (tbTuple11 40 (by omega)) (tbV 29 (by omega))))
      (allFreeBelow_and (allFreeBelow_eq (tbV 29 (by omega)) (termBelow_add (termBelow_mul (termBelow_num 40 16) (termBelow_mono (by omega) termBelow_railBound)) (termBelow_num 40 32)))
      (allFreeBelow_and (allFreeBelow_le (tbV 29 (by omega)) (tbV 34 (by omega)))
      (allFreeBelow_and (allFreeBelow_lt (tbV 36 (by omega)) (termBelow_succ (tbV 0 (by omega))))
      (allFreeBelow_and (gPRow_freeBelow (by omega) (tbV 36 (by omega)) (tbV 38 (by omega)))
        (allFreeBelow_mono (by omega) allRows_freeBelow))))))
      (ctxFreeBelow_cons (fun z hz => Classical.byContradiction fun hlt => (hFrIn z (Or.inr (Nat.le_of_not_lt hlt))).1 _ List.mem_cons_self hz)
        (ctxFreeBelow_cons (fun z hz => Classical.byContradiction fun hlt => (hFrIn z (Or.inr (Nat.le_of_not_lt hlt))).1 _ (List.mem_cons_of_mem _ List.mem_cons_self) hz)
          (ctxFreeBelow_nil 40)))
    have hGoal40 : AllFreeBelow 40 (StepRes paOracle (.var 30) (.var 32) (.var 33) (.var 34) (.var 35)) :=
      allFreeBelow_stepRes paOracle (tbV 30 (by omega)) (tbV 32 (by omega)) (tbV 33 (by omega)) (tbV 34 (by omega)) (tbV 35 (by omega))
    -- Shared projections inside any Hilbert branch (where hCase :: CtxUnpacked :: LazyRowBody :: NormLeP)
    let ctx11 := tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)
    have hCtx11 : TermBelow 46 ctx11 := tbTuple11 46 (by omega)
    have hT46 : ∀ v, v < 46 → TermBelow 46 (.var v) := fun v hv => tbV v hv
    have hFB_T : ∀ v, v < 46 → AllFreeBelow 46 (IsTermO (.var v)) := fun v hv => allFreeBelow_horn isTermOBody_valid (tbV v hv)
    have hFB_F : ∀ v, v < 46 → AllFreeBelow 46 (IsFormO (.var v)) := fun v hv => allFreeBelow_horn isFormOBody_valid (tbV v hv)
    have hFB_NF : ∀ x f, TermBelow 46 x → TermBelow 46 f → AllFreeBelow 46 (NotFreeFO x f) := fun _ _ hx hf => allFreeBelow_horn notFreeFOBody_valid (termBelow_pairT hx hf)
    have hFB_SS : ∀ x w f, TermBelow 46 x → TermBelow 46 w → TermBelow 46 f → AllFreeBelow 46 (SafeSubstO x w f) := fun _ _ _ hx hw hf => allFreeBelow_horn safeSubstOBody_valid (termBelow_pair3T hx hw hf)
    have hFB_SF : ∀ x w a b, TermBelow 46 x → TermBelow 46 w → TermBelow 46 a → TermBelow 46 b → AllFreeBelow 46 (SubstFO x w a b) := fun _ _ _ _ hx hw ha hb => allFreeBelow_horn substFOBody_valid (termBelow_pair4T hx hw ha hb)
    have hCtxSub {Γ' : List Form} (h40 : CtxFreeBelow 40 Γ') {hC : Form} (hfb : AllFreeBelow 46 hC) :
        CtxFreeBelow 46 (hC :: Γ') :=
      ctxFreeBelow_cons hfb (ctxFreeBelow_mono (by omega) h40)
    refine gPRow_hilbert_cases (u := 40) (by omega) (by omega) hCtx40 hGoal40
      (tbV 36 (by omega)) (by simp [Term.vars]) (tbV 38 (by omega)) (by simp [Term.vars])
      (andER (andER (andER (andER (andER assumeHead)))))
      (andEL (andER (andER (andER assumeHead))))
      (andEL (andER (andER (andER (andER assumeHead)))))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · -- 1. MP (40=a, 41=b, 42=j1, 43=j2)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (tbV 41 (by omega)))
        (allFreeBelow_and (allFreeBelow_lt (tbV 42 (by omega)) (tbV 36 (by omega))) (allFreeBelow_and (gPRow_freeBelow (by omega) (tbV 42 (by omega)) (termBelow_impO (tbV 40 (by omega)) (tbV 41 (by omega))))
        (allFreeBelow_and (allFreeBelow_lt (tbV 43 (by omega)) (tbV 36 (by omega))) (allFreeBelow_and (gPRow_freeBelow (by omega) (tbV 43 (by omega)) (tbV 40 (by omega)))
        (allFreeBelow_and (hFB_F 40 (by omega)) (hFB_F 41 (by omega))))))))
      have hGp1 : Prov _ (gPRow (.var 42) (impO (.var 40) (.var 38))) :=
        gPRow_congr (by simp [Term.vars]) (by simp [tagT_vars, pairT_vars, Term.vars]) (by simp [Term.vars]) (by simp [tagT_vars, pairT_vars, Term.vars])
          (eqRefl _) (tag_congr 2 (pair_congr (eqRefl _) (eqSymm (andEL hH)))) (andEL (andER (andER hH)))
      have hGp2 := andEL (andER (andER (andER (andER hH))))
      have hAll := andER (andER (andER (andER (andER hU))))
      have hLtI := andEL (andER (andER (andER hU)))
      have hCtx1 := ctxRowCap_intro (tbV 30 (by omega)) (tbV 42 (by omega)) (termBelow_impO (tbV 40 (by omega)) (tbV 38 (by omega))) (tbV 34 (by omega)) (tbV 29 (by omega))
        (by simp [Term.vars]) (by simp [tagT_vars, pairT_vars, Term.vars])
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hU))) (ltTransCtx (andEL (andER hH)) hLtI) hGp1 hAll
      have hCtx2 := ctxRowCap_intro (tbV 30 (by omega)) (tbV 43 (by omega)) (tbV 40 (by omega)) (tbV 34 (by omega)) (tbV 29 (by omega))
        (by simp [Term.vars]) (by simp [Term.vars])
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hU))) (ltTransCtx (andEL (andER (andER (andER hH)))) hLtI) hGp2 hAll
      exact lazyRow_case1_mp (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 42 (by omega)) (hT46 43 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hU)))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL (andER hH)) (andEL (andER (andER (andER hH)))) hCtx1 hCtx2
        (gPRow_le_railBound (by simp [tagT_vars, pairT_vars, Term.vars]) hGp1)
        (andEL (andER (andER (andER (andER (andER hH))))))
        (isFormO_congr (tbV 41 (by omega)) (tbV 38 (by omega)) (eqSymm (andEL hH)) (andER (andER (andER (andER (andER (andER hH)))))))
    · -- 2. Gen (40=x, 41=a, 42=j)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_allO (tbV 40 (by omega)) (tbV 41 (by omega))))
        (allFreeBelow_and (allFreeBelow_lt (tbV 42 (by omega)) (tbV 36 (by omega))) (allFreeBelow_and (gPRow_freeBelow (by omega) (tbV 42 (by omega)) (tbV 41 (by omega))) (hFB_F 41 (by omega)))))
      have hCtxJ := ctxRowCap_intro (tbV 30 (by omega)) (tbV 42 (by omega)) (tbV 41 (by omega)) (tbV 34 (by omega)) (tbV 29 (by omega))
        (by simp [Term.vars]) (by simp [Term.vars])
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hU))) (ltTransCtx (andEL (andER hH)) (andEL (andER (andER (andER hU)))))
        (andEL (andER (andER hH))) (andER (andER (andER (andER (andER hU)))))
      exact lazyRow_case2_gen (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega)) (hT46 42 (by omega))
        (andEL hU) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) hCtxJ (andER (andER (andER hH)))
    · -- 3. K (40=a, 41=b)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_impO (tbV 40 (by omega)) (termBelow_impO (tbV 41 (by omega)) (tbV 40 (by omega)))))
        (allFreeBelow_and (hFB_F 40 (by omega)) (hFB_F 41 (by omega))))
      exact lazyRow_case3_k (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega))
        (andEL hU) (andEL (andER hU)) (gPRow_le_railBound (by simp [Term.vars]) (andEL (andER (andER (andER (andER hU))))))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) (andER (andER hH))
    · -- 4. S (40=a, 41=b, 42=c)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_impO (termBelow_impO (tbV 40 (by omega)) (termBelow_impO (tbV 41 (by omega)) (tbV 42 (by omega))))
            (termBelow_impO (termBelow_impO (tbV 40 (by omega)) (tbV 41 (by omega))) (termBelow_impO (tbV 40 (by omega)) (tbV 42 (by omega))))))
        (allFreeBelow_and (hFB_F 40 (by omega)) (allFreeBelow_and (hFB_F 41 (by omega)) (hFB_F 42 (by omega)))))
      exact lazyRow_case4_s (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega)) (hT46 42 (by omega))
        (andEL hU) (andEL (andER hU)) (gPRow_le_railBound (by simp [Term.vars]) (andEL (andER (andER (andER (andER hU))))))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) (andEL (andER (andER hH))) (andER (andER (andER hH)))
    · -- 5. Contra (40=a, 41=b)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_impO (termBelow_impO (termBelow_negO (tbV 41 (by omega))) (termBelow_negO (tbV 40 (by omega)))) (termBelow_impO (tbV 40 (by omega)) (tbV 41 (by omega)))))
        (allFreeBelow_and (hFB_F 40 (by omega)) (hFB_F 41 (by omega))))
      exact lazyRow_case5_contra (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega))
        (andEL hU) (andEL (andER hU)) (gPRow_le_railBound (by simp [Term.vars]) (andEL (andER (andER (andER (andER hU))))))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) (andER (andER hH))
    · -- 6. AllDist (40=x, 41=a, 42=b)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_impO (termBelow_allO (tbV 40 (by omega)) (termBelow_impO (tbV 41 (by omega)) (tbV 42 (by omega))))
            (termBelow_impO (termBelow_allO (tbV 40 (by omega)) (tbV 41 (by omega))) (termBelow_allO (tbV 40 (by omega)) (tbV 42 (by omega))))))
        (allFreeBelow_and (hFB_F 41 (by omega)) (hFB_F 42 (by omega))))
      exact lazyRow_case6_allDist (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega)) (hT46 42 (by omega))
        (andEL hU) (andEL (andER hU)) (gPRow_le_railBound (by simp [Term.vars]) (andEL (andER (andER (andER (andER hU))))))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) (andER (andER hH))
    · -- 7. AllVac (40=x, 41=a)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_impO (tbV 41 (by omega)) (termBelow_allO (tbV 40 (by omega)) (tbV 41 (by omega)))))
        (allFreeBelow_and (hFB_NF _ _ (tbV 40 (by omega)) (tbV 41 (by omega))) (hFB_F 41 (by omega))))
      exact lazyRow_case7_allVac (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega))
        (andEL hU) (andEL (andER hU)) (gPRow_le_railBound (by simp [Term.vars]) (andEL (andER (andER (andER (andER hU))))))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) (andER (andER hH))
    · -- 8. UI (40=x, 41=w, 42=a, 43=q)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_impO (termBelow_allO (tbV 40 (by omega)) (tbV 42 (by omega))) (tbV 43 (by omega))))
        (allFreeBelow_and (hFB_SS _ _ _ (tbV 40 (by omega)) (tbV 41 (by omega)) (tbV 42 (by omega)))
        (allFreeBelow_and (hFB_SF _ _ _ _ (tbV 40 (by omega)) (tbV 41 (by omega)) (tbV 42 (by omega)) (tbV 43 (by omega)))
        (allFreeBelow_and (hFB_T 41 (by omega)) (allFreeBelow_and (hFB_F 42 (by omega)) (allFreeBelow_and (hFB_F 43 (by omega))
          (allFreeBelow_le (tbV 41 (by omega)) (termBelow_mono (by omega) termBelow_capTerm))))))))
      exact lazyRow_case8_ui (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega)) (hT46 42 (by omega)) (hT46 43 (by omega))
        (andEL hU) (andEL (andER hU)) (gPRow_le_railBound (by simp [Term.vars]) (andEL (andER (andER (andER (andER hU))))))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) (andEL (andER (andER hH))) (andEL (andER (andER (andER hH))))
        (andEL (andER (andER (andER (andER hH))))) (andEL (andER (andER (andER (andER (andER hH))))))
        (leTransCtx (andER (andER (andER (andER (andER (andER hH)))))) capTerm_le_railBound)
    · -- 9. EqRefl (40=t)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_eqnO (tbV 40 (by omega)) (tbV 40 (by omega)))) (hFB_T 40 (by omega)))
      exact lazyRow_case9_eqRefl (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andER hH)
    · -- 10. EqSubst (40=x, 41=t1, 42=t2, 43=a, 44=q1, 45=q2)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_impO (termBelow_eqnO (tbV 41 (by omega)) (tbV 42 (by omega))) (termBelow_impO (tbV 44 (by omega)) (tbV 45 (by omega)))))
        (allFreeBelow_and (hFB_SS _ _ _ (tbV 40 (by omega)) (tbV 41 (by omega)) (tbV 43 (by omega)))
        (allFreeBelow_and (hFB_SS _ _ _ (tbV 40 (by omega)) (tbV 42 (by omega)) (tbV 43 (by omega)))
        (allFreeBelow_and (hFB_SF _ _ _ _ (tbV 40 (by omega)) (tbV 41 (by omega)) (tbV 43 (by omega)) (tbV 44 (by omega)))
        (allFreeBelow_and (hFB_SF _ _ _ _ (tbV 40 (by omega)) (tbV 42 (by omega)) (tbV 43 (by omega)) (tbV 45 (by omega)))
        (allFreeBelow_and (hFB_T 41 (by omega)) (allFreeBelow_and (hFB_T 42 (by omega))
        (allFreeBelow_and (hFB_F 43 (by omega)) (allFreeBelow_and (hFB_F 44 (by omega)) (hFB_F 45 (by omega)))))))))))
      exact lazyRow_case10_eqSubst (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega))
        (hT46 40 (by omega)) (hT46 41 (by omega)) (hT46 42 (by omega)) (hT46 43 (by omega)) (hT46 44 (by omega)) (hT46 45 (by omega))
        (andEL hU) (andEL (andER hU)) (gPRow_le_railBound (by simp [Term.vars]) (andEL (andER (andER (andER (andER hU))))))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) (andEL (andER (andER hH))) (andEL (andER (andER (andER hH)))) (andEL (andER (andER (andER (andER hH)))))
        (andEL (andER (andER (andER (andER (andER hH)))))) (andEL (andER (andER (andER (andER (andER (andER hH)))))))
        (andEL (andER (andER (andER (andER (andER (andER (andER (andER hH))))))))) (andER (andER (andER (andER (andER (andER (andER (andER (andER hH)))))))))
    · -- 11. SuccNeZero (40=t)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_negO (termBelow_eqnO (termBelow_tsO (tbV 40 (by omega))) (termBelow_tzO 46)))) (hFB_T 40 (by omega)))
      exact lazyRow_case11_succNeZero (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm (andEL hH) (andER hH)
    · -- 12. SuccInj (40=t1, 41=t2)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_impO (termBelow_eqnO (termBelow_tsO (tbV 40 (by omega))) (termBelow_tsO (tbV 41 (by omega)))) (termBelow_eqnO (tbV 40 (by omega)) (tbV 41 (by omega)))))
        (allFreeBelow_and (hFB_T 40 (by omega)) (hFB_T 41 (by omega))))
      exact lazyRow_case12_succInj (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm (andEL hH) (andEL (andER hH)) (andER (andER hH))
    · -- 13. AddZero (40=t)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_eqnO (termBelow_taO (tbV 40 (by omega)) (termBelow_tzO 46)) (tbV 40 (by omega)))) (hFB_T 40 (by omega)))
      exact lazyRow_case13_addZero (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm (andEL hH) (andER hH)
    · -- 14. AddSucc (40=t1, 41=t2)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_eqnO (termBelow_taO (tbV 40 (by omega)) (termBelow_tsO (tbV 41 (by omega)))) (termBelow_tsO (termBelow_taO (tbV 40 (by omega)) (tbV 41 (by omega))))))
        (allFreeBelow_and (hFB_T 40 (by omega)) (hFB_T 41 (by omega))))
      exact lazyRow_case14_addSucc (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm (andEL hH) (andEL (andER hH)) (andER (andER hH))
    · -- 15. MulZero (40=t)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_eqnO (termBelow_tmO (tbV 40 (by omega)) (termBelow_tzO 46)) (termBelow_tzO 46))) (hFB_T 40 (by omega)))
      exact lazyRow_case15_mulZero (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm (andEL hH) (andER hH)
    · -- 16. MulSucc (40=t1, 41=t2)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_eqnO (termBelow_tmO (tbV 40 (by omega)) (termBelow_tsO (tbV 41 (by omega)))) (termBelow_taO (termBelow_tmO (tbV 40 (by omega)) (tbV 41 (by omega))) (tbV 40 (by omega)))))
        (allFreeBelow_and (hFB_T 40 (by omega)) (hFB_T 41 (by omega))))
      exact lazyRow_case16_mulSucc (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm (andEL hH) (andEL (andER hH)) (andER (andER hH))
    · -- 17. LtZero (40=t)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega)) (termBelow_negO (termBelow_ltnO (tbV 40 (by omega)) (termBelow_tzO 46)))) (hFB_T 40 (by omega)))
      exact lazyRow_case17_ltZero (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm (andEL hH) (andER hH)
    · -- 18. LtSucc (40=t1, 41=t2)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_iffO (termBelow_ltnO (tbV 40 (by omega)) (termBelow_tsO (tbV 41 (by omega)))) (termBelow_orO (termBelow_ltnO (tbV 40 (by omega)) (tbV 41 (by omega))) (termBelow_eqnO (tbV 40 (by omega)) (tbV 41 (by omega))))))
        (allFreeBelow_and (hFB_T 40 (by omega)) (hFB_T 41 (by omega))))
      exact lazyRow_case18_ltSucc (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega)) (hT46 40 (by omega)) (hT46 41 (by omega))
        (andEL hU) (andEL (andER hU)) (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm (andEL hH) (andEL (andER hH)) (andER (andER hH))
    · -- 19. Ind (40=x, 41=a_o, 42=q0, 43=r_o)
      refine useH assumeHead fun hH => useH (weakHead assumeHead) fun hU => useH (weakHead (weakHead assumeHead)) fun hR => useH (weakHead (weakHead (weakHead assumeHead))) fun hNrm => ?_
      have hC46 : CtxFreeBelow 46 _ := hCtxSub hCtx40 (allFreeBelow_and (allFreeBelow_eq (tbV 38 (by omega))
          (termBelow_impO (tbV 42 (by omega)) (termBelow_impO (termBelow_allO (tbV 40 (by omega)) (termBelow_impO (tbV 41 (by omega)) (tbV 43 (by omega)))) (termBelow_allO (tbV 40 (by omega)) (tbV 41 (by omega))))))
        (allFreeBelow_and (hFB_SS _ _ _ (tbV 40 (by omega)) (termBelow_tzO 46) (tbV 41 (by omega)))
        (allFreeBelow_and (hFB_SS _ _ _ (tbV 40 (by omega)) (termBelow_tsO (termBelow_tvO (tbV 40 (by omega)))) (tbV 41 (by omega)))
        (allFreeBelow_and (hFB_SF _ _ _ _ (tbV 40 (by omega)) (termBelow_tzO 46) (tbV 41 (by omega)) (tbV 42 (by omega)))
        (allFreeBelow_and (hFB_SF _ _ _ _ (tbV 40 (by omega)) (termBelow_tsO (termBelow_tvO (tbV 40 (by omega)))) (tbV 41 (by omega)) (tbV 43 (by omega)))
        (allFreeBelow_and (hFB_F 41 (by omega)) (allFreeBelow_and (hFB_F 42 (by omega)) (hFB_F 43 (by omega)))))))))
      exact lazyRow_case19_ind (N := 46) (by omega) hC46 (hT46 30 (by omega)) hCtx11 (hT46 29 (by omega)) (hT46 36 (by omega)) (hT46 37 (by omega)) (hT46 38 (by omega))
        (hT46 39 (by omega)) (hT46 32 (by omega)) (hT46 33 (by omega)) (hT46 34 (by omega)) (hT46 35 (by omega))
        (hT46 40 (by omega)) (hT46 41 (by omega)) (hT46 42 (by omega)) (hT46 43 (by omega))
        (andEL hU) (andEL (andER hU)) (gPRow_le_railBound (by simp [Term.vars]) (andEL (andER (andER (andER (andER hU))))))
        (andEL (andER (andER hR))) (andEL (andER (andER (andER hR)))) (andEL (andER (andER (andER (andER hR)))))
        (andEL (andER (andER (andER (andER (andER hR)))))) (andER (andER (andER (andER (andER (andER hR)))))) hNrm
        (andEL hH) (andEL (andER hH)) (andEL (andER (andER hH))) (andEL (andER (andER (andER hH)))) (andEL (andER (andER (andER (andER hH)))))
        (andEL (andER (andER (andER (andER (andER hH)))))) (andEL (andER (andER (andER (andER (andER (andER hH))))))) (andER (andER (andER (andER (andER (andER (andER hH)))))))
  have hi := instList (Γ := Δ) [30, 31, 32, 33, 34, 35] [906, 907, 908, 909, 910, 911] [p, tag, Γ, α, r, s]
    hClosed rfl rfl (by decide) (by decide) (by decide) (by decide) (by simp [hp, htag, hG, hα, hr, hs])
    (allBoundIn_imp (normLeP_boundIn _ _ _) (allBoundIn_imp (paLazyRow_boundIn _ _ _ _ _ _) (stepRes_boundIn paOracle _ _ _ _ _)))
  have hSub : ∀ {z : Nat} (_ : z < 820 ∨ 906 ≤ z) a0 a1 a2 a3 a4 a5 u,
      (paLazyRow a0 a1 a2 a3 a4 a5).subst z u = paLazyRow (a0.subst z u) (a1.subst z u) (a2.subst z u) (a3.subst z u) (a4.subst z u) (a5.subst z u) := by
    intro z hz a0 a1 a2 a3 a4 a5 u
    have hne : ∀ w, 860 ≤ w → w < 870 → ¬ (w = z) := fun w h1 h2 => by rcases hz with h | h <;> omega
    have hNot : z ∉ [ov0, ov1, ov2, ov3] := fun hm => by have := ov_ge hm; rcases hz with h | h <;> omega
    simp (disch := first | omega | (apply hne; decide; decide)) only [paLazyRow, exList_subst_of_not_mem _ _ hNot,
      form_subst_and, Form.subst, tagLazyRow, tagT_subst, pair3T_subst, consO_subst, rowOrdCount_subst,
      ctxRowCap_subst (z := z) (by rcases hz with h | h <;> omega), envOk_subst (z := z) (by rcases hz with h | h <;> omega) (by rcases hz with h | h <;> omega),
      envBound_subst (z := z) (by rcases hz with h | h <;> omega), closeF_subst (z := z) (by rcases hz with h | h <;> omega),
      memL_subst (z := z) (by rcases hz with h | h <;> omega), repeatOmegaO_subst (x := z) (by rcases hz with h | h <;> omega),
      Term.subst, if_neg]
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, substTerms, Form.subst,
    normLeP_subst, hSub, stepRes_subst paOracle, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp, tb_sub_800 htag, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hr] at hi
  exact impE (impE hi hnorm) hrow

/-- Headline export matching `BuchholzStepOracle.lazyLeaf_step`: dispatches `paLazyId ∨ paLazyRow`. -/
theorem paOracle_lazyLeaf_step {Δ : List Form} {p tag Γ α r s : Term}
    (hp : TermBelow 800 p) (htag : TermBelow 800 tag) (hG : TermBelow 800 Γ)
    (hα : TermBelow 800 α) (hr : TermBelow 800 r) (hs : TermBelow 800 s)
    (hcnf : Prov Δ (IsCNF α)) (hnorm : Prov Δ (NormLeP p α s))
    (hleaf : Prov Δ (paOracle.LazyLeaf p tag Γ α r s)) :
    Prov Δ (StepRes paOracle p Γ α r s) :=
  orE hleaf
    (paOracle_lazyId_step hp htag hG hα hr hs (weakHead hcnf) (weakHead hnorm) assumeHead)
    (paOracle_lazyRow_step hp htag hG hα hr hs (weakHead hnorm) assumeHead)

end PAKit.Buchholz

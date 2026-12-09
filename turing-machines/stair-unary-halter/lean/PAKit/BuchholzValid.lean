import PAKit.BuchholzValidInd

/-!
# Buchholz Proof-Code Calculus: Case Splits & Iterated Cut-Elimination (`BuchholzValid`)

Builds on `PAKit.BuchholzValidInd` to export:
- Unpacked 13-branch case split `valid_cases` and 6-branch `isAll_cases`,
- Iterated cut-elimination `valid_elim_iter` and `valid_elim_from_omega2`.
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel

set_option autoImplicit false

/-! ## 3. Generic Unpacked Case Splits (`valid_cases` and `isAll_cases`) -/

private theorem vc_and (O : BuchholzOracle) {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 11 ≤ 700) {p h Γ α r s : Term} {q : Form}
    (hp8 : TermBelow 800 p) (hh8 : TermBelow 800 h) (hG8 : TermBelow 800 Γ)
    (ha8 : TermBelow 800 α) (hr8 : TermBelow 800 r) (hs8 : TermBelow 800 s)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hEv : AllFreeBelow N (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pAnd (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (MemL (andF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
      (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
      (.and (Valid O (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))
            (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))))))))))))
    (hAnd : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pAnd (.var (b + 5)) (.var (b + 6)) (.var (b + 7)) (.var (b + 8)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (andF (.var (b + 5)) (.var (b + 6))) Γ) →
      Prov Δ' (FormOk nilL (andF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (LtO (.var (b + 9)) α) → Prov Δ' (LtO (.var (b + 10)) α) →
      Prov Δ' (Valid O p (.var (b + 7)) (consL (.var (b + 5)) Γ) (.var (b + 9)) r s) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (.var (b + 6)) Γ) (.var (b + 10)) r s) → Prov Δ' q) :
    Prov (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pAnd (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (MemL (andF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (andF (.var hv5) (.var hv6)))
      (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
      (.and (Valid O (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))
            (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))))))))) :: Δ) q := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9, b + 10] rfl (by decide) (by decide) (by simp; omega) (by simp)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
      (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _))
      (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _))
      (allBoundIn_and (hBM700 (valid_boundIn O _ _ _ _ _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _))))))))))
    hΔ hq hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubCmp_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
  have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
  refine withHead fun hHead => ?_
  have he := andEL hHead
  have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
  have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
  have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
  have hPs := andER (andER (andER (andER (andER (andER (andER hHead))))))
  exact hAnd hC (fun hx => weakHead hx) eh
    (isCNF_congr (tbV8 (b + 2)) ha8 ea (andEL (andER hHead)))
    (normLeP_congr (tbV8 b) (tbV8 (b + 2)) (tbV8 (b + 4)) hp8 ha8 hs8 ep ea es (andEL (andER (andER hHead))))
    (memL_congr (termBelow_andF (tbV8 (b + 5)) (tbV8 (b + 6))) (tbV8 (b + 1)) (termBelow_andF (tbV8 (b + 5)) (tbV8 (b + 6))) hG8 (eqRefl _) eG (andEL (andER (andER (andER hHead)))))
    (andEL (andER (andER (andER (andER hHead)))))
    (ltO_congr (tbV8 (b + 9)) (tbV8 (b + 2)) (tbV8 (b + 9)) ha8 (eqRefl _) ea (andEL (andER (andER (andER (andER (andER hHead)))))))
    (ltO_congr (tbV8 (b + 10)) (tbV8 (b + 2)) (tbV8 (b + 10)) ha8 (eqRefl _) ea (andEL (andER (andER (andER (andER (andER (andER hHead))))))))
    (valid_congr O (tbV8 b) (tbV8 (b + 7)) (termBelow_consL (tbV8 (b + 5)) (tbV8 (b + 1))) (tbV8 (b + 9)) (tbV8 (b + 3)) (tbV8 (b + 4))
      hp8 (tbV8 (b + 7)) (termBelow_consL (tbV8 (b + 5)) hG8) (tbV8 (b + 9)) hr8 hs8
      ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andEL hPs))
    (valid_congr O (tbV8 b) (tbV8 (b + 8)) (termBelow_consL (tbV8 (b + 6)) (tbV8 (b + 1))) (tbV8 (b + 10)) (tbV8 (b + 3)) (tbV8 (b + 4))
      hp8 (tbV8 (b + 8)) (termBelow_consL (tbV8 (b + 6)) hG8) (tbV8 (b + 10)) hr8 hs8
      ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andER hPs))

private theorem vc_ex (O : BuchholzOracle) {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 11 ≤ 700) {p h Γ α r s : Term} {q : Form}
    (hp8 : TermBelow 800 p) (hh8 : TermBelow 800 h) (hG8 : TermBelow 800 Γ)
    (ha8 : TermBelow 800 α) (hr8 : TermBelow 800 r) (hs8 : TermBelow 800 s)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hEv : AllFreeBelow N (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pEx (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (MemL (exF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (exF (.var hv5) (.var hv6)))
      (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv10))
      (.and (AddOneLt (.var hv9) (.var hv2))
            (Valid O (.var hv0) (.var hv8) (consL (.var hv10) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))))))))))))
    (hEx : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pEx (.var (b + 5)) (.var (b + 6)) (.var (b + 7)) (.var (b + 8)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (exF (.var (b + 5)) (.var (b + 6))) Γ) →
      Prov Δ' (FormOk nilL (exF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (WithinBoundP p s (.var (b + 7))) → Prov Δ' (InstF (.var (b + 5)) (.var (b + 7)) (.var (b + 6)) (.var (b + 10))) →
      Prov Δ' (AddOneLt (.var (b + 9)) α) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (.var (b + 10)) Γ) (.var (b + 9)) r s) → Prov Δ' q) :
    Prov (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pEx (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (MemL (exF (.var hv5) (.var hv6)) (.var hv1)) (.and (FormOk nilL (exF (.var hv5) (.var hv6)))
      (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv10))
      (.and (AddOneLt (.var hv9) (.var hv2))
            (Valid O (.var hv0) (.var hv8) (consL (.var hv10) (.var hv1)) (.var hv9) (.var hv3) (.var hv4)))))))))) :: Δ) q := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9, b + 10] rfl (by decide) (by decide) (by simp; omega) (by simp)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
      (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _))
      (allBoundIn_and (hBM700 (withinBoundP_boundIn _ _ _)) (allBoundIn_and (hBM700 (instF_boundIn _ _ _ _))
      (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _))))))))))
    hΔ hq hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubWb_lo, hSubInst_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
  have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
  refine withHead fun hHead => ?_
  have he := andEL hHead
  have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
  have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
  have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
  exact hEx hC (fun hx => weakHead hx) eh
    (isCNF_congr (tbV8 (b + 2)) ha8 ea (andEL (andER hHead)))
    (normLeP_congr (tbV8 b) (tbV8 (b + 2)) (tbV8 (b + 4)) hp8 ha8 hs8 ep ea es (andEL (andER (andER hHead))))
    (memL_congr (termBelow_exF (tbV8 (b + 5)) (tbV8 (b + 6))) (tbV8 (b + 1)) (termBelow_exF (tbV8 (b + 5)) (tbV8 (b + 6))) hG8 (eqRefl _) eG (andEL (andER (andER (andER hHead)))))
    (andEL (andER (andER (andER (andER hHead)))))
    (withinBoundP_congr (tbV8 b) (tbV8 (b + 4)) (tbV8 (b + 7)) hp8 hs8 (tbV8 (b + 7)) ep es (eqRefl _) (andEL (andER (andER (andER (andER (andER hHead)))))))
    (andEL (andER (andER (andER (andER (andER (andER hHead)))))))
    (addOneLt_congr (tbV8 (b + 9)) (tbV8 (b + 2)) (tbV8 (b + 9)) ha8 (eqRefl _) ea (andEL (andER (andER (andER (andER (andER (andER (andER hHead)))))))))
    (valid_congr O (tbV8 b) (tbV8 (b + 8)) (termBelow_consL (tbV8 (b + 10)) (tbV8 (b + 1))) (tbV8 (b + 9)) (tbV8 (b + 3)) (tbV8 (b + 4))
      hp8 (tbV8 (b + 8)) (termBelow_consL (tbV8 (b + 10)) hG8) (tbV8 (b + 9)) hr8 hs8
      ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andER (andER (andER (andER (andER (andER (andER (andER hHead)))))))))

private theorem vc_cut (O : BuchholzOracle) {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 11 ≤ 700) {p h Γ α r s : Term} {q : Form}
    (hp8 : TermBelow 800 p) (hh8 : TermBelow 800 h) (hG8 : TermBelow 800 Γ)
    (ha8 : TermBelow 800 α) (hr8 : TermBelow 800 r) (hs8 : TermBelow 800 s)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hEv : AllFreeBelow N (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pCut (.var hv5) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (FormOk nilL (.var hv5)) (.and (NegF (.var hv5) (.var hv6)) (.and (RankLt (.var hv5) (.var hv3))
      (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
      (.and (Valid O (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))
            (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4)))))))))))))
    (hCut : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pCut (.var (b + 5)) (.var (b + 7)) (.var (b + 8)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (FormOk nilL (.var (b + 5))) →
      Prov Δ' (NegF (.var (b + 5)) (.var (b + 6))) → Prov Δ' (RankLt (.var (b + 5)) r) →
      Prov Δ' (LtO (.var (b + 9)) α) → Prov Δ' (LtO (.var (b + 10)) α) →
      Prov Δ' (Valid O p (.var (b + 7)) (consL (.var (b + 5)) Γ) (.var (b + 9)) r s) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (.var (b + 6)) Γ) (.var (b + 10)) r s) → Prov Δ' q) :
    Prov (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pCut (.var hv5) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv2)) (.and (NormLeP (.var hv0) (.var hv2) (.var hv4))
      (.and (FormOk nilL (.var hv5)) (.and (NegF (.var hv5) (.var hv6)) (.and (RankLt (.var hv5) (.var hv3))
      (.and (LtO (.var hv9) (.var hv2)) (.and (LtO (.var hv10) (.var hv2))
      (.and (Valid O (.var hv0) (.var hv7) (consL (.var hv5) (.var hv1)) (.var hv9) (.var hv3) (.var hv4))
            (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))))))))))) :: Δ) q := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9, b + 10] rfl (by decide) (by decide) (by simp; omega) (by simp)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
      (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (negF_boundIn _ _)) (allBoundIn_and (hBM700 (rankLt_boundIn _ _))
      (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_and (hBM700 (cmpO_boundIn _ _ _))
      (allBoundIn_and (hBM700 (valid_boundIn O _ _ _ _ _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _)))))))))))
    hΔ hq hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubOk_lo, hSubNeg_lo, hSubRlt_lo, hSubCmp_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
  have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
  refine withHead fun hHead => ?_
  have he := andEL hHead
  have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
  have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
  have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
  have hPs := andER (andER (andER (andER (andER (andER (andER (andER hHead)))))))
  exact hCut hC (fun hx => weakHead hx) eh
    (isCNF_congr (tbV8 (b + 2)) ha8 ea (andEL (andER hHead)))
    (normLeP_congr (tbV8 b) (tbV8 (b + 2)) (tbV8 (b + 4)) hp8 ha8 hs8 ep ea es (andEL (andER (andER hHead))))
    (andEL (andER (andER (andER hHead))))
    (andEL (andER (andER (andER (andER hHead)))))
    (rankLt_congr (tbV8 (b + 5)) (tbV8 (b + 3)) (tbV8 (b + 5)) hr8 (eqRefl _) er (andEL (andER (andER (andER (andER (andER hHead)))))))
    (ltO_congr (tbV8 (b + 9)) (tbV8 (b + 2)) (tbV8 (b + 9)) ha8 (eqRefl _) ea (andEL (andER (andER (andER (andER (andER (andER hHead))))))))
    (ltO_congr (tbV8 (b + 10)) (tbV8 (b + 2)) (tbV8 (b + 10)) ha8 (eqRefl _) ea (andEL (andER (andER (andER (andER (andER (andER (andER hHead)))))))))
    (valid_congr O (tbV8 b) (tbV8 (b + 7)) (termBelow_consL (tbV8 (b + 5)) (tbV8 (b + 1))) (tbV8 (b + 9)) (tbV8 (b + 3)) (tbV8 (b + 4))
      hp8 (tbV8 (b + 7)) (termBelow_consL (tbV8 (b + 5)) hG8) (tbV8 (b + 9)) hr8 hs8
      ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andEL hPs))
    (valid_congr O (tbV8 b) (tbV8 (b + 8)) (termBelow_consL (tbV8 (b + 6)) (tbV8 (b + 1))) (tbV8 (b + 10)) (tbV8 (b + 3)) (tbV8 (b + 4))
      hp8 (tbV8 (b + 8)) (termBelow_consL (tbV8 (b + 6)) hG8) (tbV8 (b + 10)) hr8 hs8
      ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andER hPs))

private theorem vc_appAll (O : BuchholzOracle) {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 11 ≤ 700) {p h Γ α r s : Term} {q : Form}
    (hp8 : TermBelow 800 p) (hh8 : TermBelow 800 h) (hG8 : TermBelow 800 Γ)
    (ha8 : TermBelow 800 α) (hr8 : TermBelow 800 r) (hs8 : TermBelow 800 s)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hEv : AllFreeBelow N (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pAppAll (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv9))
      (.and (MemL (.var hv9) (.var hv1)) (.and (FormOk nilL (allF (.var hv5) (.var hv6)))
            (Valid O (.var hv0) (.var hv8) (consL (allF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))))
    (hAppAll : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pAppAll (.var (b + 5)) (.var (b + 6)) (.var (b + 7)) (.var (b + 8)))) →
      Prov Δ' (WithinBoundP p s (.var (b + 7))) → Prov Δ' (InstF (.var (b + 5)) (.var (b + 7)) (.var (b + 6)) (.var (b + 9))) →
      Prov Δ' (MemL (.var (b + 9)) Γ) → Prov Δ' (FormOk nilL (allF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (allF (.var (b + 5)) (.var (b + 6))) Γ) α r s) → Prov Δ' q) :
    Prov (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pAppAll (.var hv5) (.var hv6) (.var hv7) (.var hv8)) (.var hv1) (.var hv2) (.var hv3) (.var hv4)))
      (.and (WithinBoundP (.var hv0) (.var hv4) (.var hv7)) (.and (InstF (.var hv5) (.var hv7) (.var hv6) (.var hv9))
      (.and (MemL (.var hv9) (.var hv1)) (.and (FormOk nilL (allF (.var hv5) (.var hv6)))
            (Valid O (.var hv0) (.var hv8) (consL (allF (.var hv5) (.var hv6)) (.var hv1)) (.var hv2) (.var hv3) (.var hv4))))))) :: Δ) q := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9] rfl (by decide) (by decide) (by simp; omega) (by simp)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (withinBoundP_boundIn _ _ _)) (allBoundIn_and (hBM700 (instF_boundIn _ _ _ _))
      (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _)))))))
    hΔ hq hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubWb_lo, hSubInst_lo, hSubMem_lo, hSubOk_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
  have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
  refine withHead fun hHead => ?_
  have he := andEL hHead
  have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
  have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
  have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
  exact hAppAll hC (fun hx => weakHead hx) eh
    (withinBoundP_congr (tbV8 b) (tbV8 (b + 4)) (tbV8 (b + 7)) hp8 hs8 (tbV8 (b + 7)) ep es (eqRefl _) (andEL (andER hHead)))
    (andEL (andER (andER hHead)))
    (memL_congr (tbV8 (b + 9)) (tbV8 (b + 1)) (tbV8 (b + 9)) hG8 (eqRefl _) eG (andEL (andER (andER (andER hHead)))))
    (andEL (andER (andER (andER (andER hHead)))))
    (valid_congr O (tbV8 b) (tbV8 (b + 8)) (termBelow_consL (termBelow_allF (tbV8 (b + 5)) (tbV8 (b + 6))) (tbV8 (b + 1))) (tbV8 (b + 2)) (tbV8 (b + 3)) (tbV8 (b + 4))
      hp8 (tbV8 (b + 8)) (termBelow_consL (termBelow_allF (tbV8 (b + 5)) (tbV8 (b + 6))) hG8) ha8 hr8 hs8
      ep (eqRefl _) (cons_congr (eqRefl _) eG) ea er es (andER (andER (andER (andER (andER hHead))))))

private theorem vc_red (O : BuchholzOracle) {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 11 ≤ 700) {p h Γ α r s : Term} {q : Form}
    (hp8 : TermBelow 800 p) (hh8 : TermBelow 800 h) (hG8 : TermBelow 800 Γ)
    (ha8 : TermBelow 800 α) (hr8 : TermBelow 800 r) (hs8 : TermBelow 800 s)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q)
    (hEv : AllFreeBelow N (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pRed (.var hv5) (.var hv6) (.var hv8) (.var hv9)) (.var hv1) (consO (.var hv5) (.var hv2)) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv5)) (.and (NormLeP (.var hv0) (.var hv5) (.var hv4))
      (.and (IsPosF (.var hv6)) (.and (FormOk nilL (.var hv6)) (.and (NegF (.var hv6) (.var hv7)) (.and (RankLe (.var hv6) (.var hv3))
      (.and (LeO (.var hv10) (omegaPowO (.var hv5))) (.and (LeO (.var hv2) (omegaPowO (.var hv5)))
      (.and (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))
            (Valid O (.var hv0) (.var hv9) (consL (.var hv7) (.var hv1)) (.var hv2) (.var hv3) (.var hv4))))))))))))))
    (hRed : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pRed (.var (b + 5)) (.var (b + 6)) (.var (b + 8)) (.var (b + 9)))) →
      Prov Δ' (.eq α (consO (.var (b + 5)) (.var (b + 2)))) →
      Prov Δ' (IsCNF (.var (b + 5))) → Prov Δ' (NormLeP p (.var (b + 5)) s) →
      Prov Δ' (IsPosF (.var (b + 6))) → Prov Δ' (FormOk nilL (.var (b + 6))) → Prov Δ' (NegF (.var (b + 6)) (.var (b + 7))) →
      Prov Δ' (RankLe (.var (b + 6)) r) →
      Prov Δ' (LeO (.var (b + 10)) (omegaPowO (.var (b + 5)))) → Prov Δ' (LeO (.var (b + 2)) (omegaPowO (.var (b + 5)))) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (.var (b + 6)) Γ) (.var (b + 10)) r s) →
      Prov Δ' (Valid O p (.var (b + 9)) (consL (.var (b + 7)) Γ) (.var (b + 2)) r s) → Prov Δ' q) :
    Prov (exList [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10]
      (.and (.eq (validTuple p h Γ α r s) (validTuple (.var hv0) (pRed (.var hv5) (.var hv6) (.var hv8) (.var hv9)) (.var hv1) (consO (.var hv5) (.var hv2)) (.var hv3) (.var hv4)))
      (.and (IsCNF (.var hv5)) (.and (NormLeP (.var hv0) (.var hv5) (.var hv4))
      (.and (IsPosF (.var hv6)) (.and (FormOk nilL (.var hv6)) (.and (NegF (.var hv6) (.var hv7)) (.and (RankLe (.var hv6) (.var hv3))
      (.and (LeO (.var hv10) (omegaPowO (.var hv5))) (.and (LeO (.var hv2) (omegaPowO (.var hv5)))
      (.and (Valid O (.var hv0) (.var hv8) (consL (.var hv6) (.var hv1)) (.var hv10) (.var hv3) (.var hv4))
            (Valid O (.var hv0) (.var hv9) (consL (.var hv7) (.var hv1)) (.var hv2) (.var hv3) (.var hv4)))))))))))) :: Δ) q := by
  refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8, hv9, hv10] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8, b + 9, b + 10] rfl (by decide) (by decide) (by simp; omega) (by simp)
    (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
      (allBoundIn_and (hBM700 (isPosF_boundIn _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (negF_boundIn _ _))
      (allBoundIn_and (hBM700 (rankLe_boundIn _ _)) (allBoundIn_and (allBoundIn_or (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (allBoundIn_or (hBM700 (cmpO_boundIn _ _ _)) (allBoundIn_eq _ _ _ _))
      (allBoundIn_and (hBM700 (valid_boundIn O _ _ _ _ _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _))))))))))))
    hΔ hq hEv fun hCtx => ?_
  simp (disch := omega) only [substVars, form_subst_and, form_subst_or, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
    hSubCnf_lo, hSubNorm_lo, hSubPos_lo, hSubOk_lo, hSubNeg_lo, hSubRle_lo, hSubCmp_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
    tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
  have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
  refine withHead fun hHead => ?_
  have he := andEL hHead
  have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
  have eG := eqSymm (validTuple_inj3 he); have ea := validTuple_inj4 he
  have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
  have hPs := andER (andER (andER (andER (andER (andER (andER (andER (andER hHead))))))))
  exact hRed hC (fun hx => weakHead hx) eh ea
    (andEL (andER hHead))
    (normLeP_congr (tbV8 b) (tbV8 (b + 5)) (tbV8 (b + 4)) hp8 (tbV8 (b + 5)) hs8 ep (eqRefl _) es (andEL (andER (andER hHead))))
    (andEL (andER (andER (andER hHead))))
    (andEL (andER (andER (andER (andER hHead)))))
    (andEL (andER (andER (andER (andER (andER hHead))))))
    (rankLe_congr (tbV8 (b + 6)) (tbV8 (b + 3)) (tbV8 (b + 6)) hr8 (eqRefl _) er (andEL (andER (andER (andER (andER (andER (andER hHead))))))))
    (andEL (andER (andER (andER (andER (andER (andER (andER hHead))))))))
    (andEL (andER (andER (andER (andER (andER (andER (andER (andER hHead)))))))))
    (valid_congr O (tbV8 b) (tbV8 (b + 8)) (termBelow_consL (tbV8 (b + 6)) (tbV8 (b + 1))) (tbV8 (b + 10)) (tbV8 (b + 3)) (tbV8 (b + 4))
      hp8 (tbV8 (b + 8)) (termBelow_consL (tbV8 (b + 6)) hG8) (tbV8 (b + 10)) hr8 hs8
      ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andEL hPs))
    (valid_congr O (tbV8 b) (tbV8 (b + 9)) (termBelow_consL (tbV8 (b + 7)) (tbV8 (b + 1))) (tbV8 (b + 2)) (tbV8 (b + 3)) (tbV8 (b + 4))
      hp8 (tbV8 (b + 9)) (termBelow_consL (tbV8 (b + 7)) hG8) (tbV8 (b + 2)) hr8 hs8
      ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andER hPs))

/-- Unpacked 13-branch case split on `Valid O p h Γ α r s` allocating fresh witnesses starting at `b`.
    All premises are automatically rewritten to the caller's exact `p, Γ, α, r, s` (and `h = pRule ...`). -/
theorem valid_cases (O : BuchholzOracle) {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 11 ≤ 700)
    {p h Γ α r s : Term} {q : Form}
    (hp : TermBelow N p) (hh : TermBelow N h) (hG : TermBelow N Γ)
    (ha : TermBelow N α) (hr : TermBelow N r) (hs : TermBelow N s)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q) (hv : Prov Δ (Valid O p h Γ α r s))
    (hTrue : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h pTrue) → Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL trueF Γ) → Prov Δ' q)
    (hOr1 : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pOr1 (.var (b + 5)) (.var (b + 6)) (.var (b + 7)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (orF (.var (b + 5)) (.var (b + 6))) Γ) →
      Prov Δ' (FormOk nilL (orF (.var (b + 5)) (.var (b + 6)))) → Prov Δ' (AddOneLt (.var (b + 8)) α) →
      Prov Δ' (Valid O p (.var (b + 7)) (consL (.var (b + 5)) Γ) (.var (b + 8)) r s) → Prov Δ' q)
    (hOr2 : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pOr2 (.var (b + 5)) (.var (b + 6)) (.var (b + 7)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (orF (.var (b + 5)) (.var (b + 6))) Γ) →
      Prov Δ' (FormOk nilL (orF (.var (b + 5)) (.var (b + 6)))) → Prov Δ' (AddOneLt (.var (b + 8)) α) →
      Prov Δ' (Valid O p (.var (b + 7)) (consL (.var (b + 6)) Γ) (.var (b + 8)) r s) → Prov Δ' q)
    (hAnd : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pAnd (.var (b + 5)) (.var (b + 6)) (.var (b + 7)) (.var (b + 8)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (andF (.var (b + 5)) (.var (b + 6))) Γ) →
      Prov Δ' (FormOk nilL (andF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (LtO (.var (b + 9)) α) → Prov Δ' (LtO (.var (b + 10)) α) →
      Prov Δ' (Valid O p (.var (b + 7)) (consL (.var (b + 5)) Γ) (.var (b + 9)) r s) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (.var (b + 6)) Γ) (.var (b + 10)) r s) → Prov Δ' q)
    (hEx : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pEx (.var (b + 5)) (.var (b + 6)) (.var (b + 7)) (.var (b + 8)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (exF (.var (b + 5)) (.var (b + 6))) Γ) →
      Prov Δ' (FormOk nilL (exF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (WithinBoundP p s (.var (b + 7))) → Prov Δ' (InstF (.var (b + 5)) (.var (b + 7)) (.var (b + 6)) (.var (b + 10))) →
      Prov Δ' (AddOneLt (.var (b + 9)) α) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (.var (b + 10)) Γ) (.var (b + 9)) r s) → Prov Δ' q)
    (hCut : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pCut (.var (b + 5)) (.var (b + 7)) (.var (b + 8)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (FormOk nilL (.var (b + 5))) →
      Prov Δ' (NegF (.var (b + 5)) (.var (b + 6))) → Prov Δ' (RankLt (.var (b + 5)) r) →
      Prov Δ' (LtO (.var (b + 9)) α) → Prov Δ' (LtO (.var (b + 10)) α) →
      Prov Δ' (Valid O p (.var (b + 7)) (consL (.var (b + 5)) Γ) (.var (b + 9)) r s) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (.var (b + 6)) Γ) (.var (b + 10)) r s) → Prov Δ' q)
    (hAllLeaf : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pAllLeaf (.var (b + 5)) (.var (b + 6)) (.var (b + 7)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (MemL (allF (.var (b + 5)) (.var (b + 6))) Γ) →
      Prov Δ' (FormOk nilL (allF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (O.AllLeaf p (.var (b + 7)) (.var (b + 5)) (.var (b + 6)) Γ α r s) → Prov Δ' q)
    (hLazy : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pLazy (.var (b + 5)))) →
      Prov Δ' (IsCNF α) → Prov Δ' (NormLeP p α s) → Prov Δ' (O.LazyLeaf p (.var (b + 5)) Γ α r s) → Prov Δ' q)
    (hInvAndL : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pInvAndL (.var (b + 5)) (.var (b + 6)) (.var (b + 7)))) →
      Prov Δ' (MemL (.var (b + 5)) Γ) → Prov Δ' (FormOk nilL (andF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (Valid O p (.var (b + 7)) (consL (andF (.var (b + 5)) (.var (b + 6))) Γ) α r s) → Prov Δ' q)
    (hInvAndR : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pInvAndR (.var (b + 5)) (.var (b + 6)) (.var (b + 7)))) →
      Prov Δ' (MemL (.var (b + 6)) Γ) → Prov Δ' (FormOk nilL (andF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (Valid O p (.var (b + 7)) (consL (andF (.var (b + 5)) (.var (b + 6))) Γ) α r s) → Prov Δ' q)
    (hAppAll : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pAppAll (.var (b + 5)) (.var (b + 6)) (.var (b + 7)) (.var (b + 8)))) →
      Prov Δ' (WithinBoundP p s (.var (b + 7))) → Prov Δ' (InstF (.var (b + 5)) (.var (b + 7)) (.var (b + 6)) (.var (b + 9))) →
      Prov Δ' (MemL (.var (b + 9)) Γ) → Prov Δ' (FormOk nilL (allF (.var (b + 5)) (.var (b + 6)))) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (allF (.var (b + 5)) (.var (b + 6))) Γ) α r s) → Prov Δ' q)
    (hRed : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pRed (.var (b + 5)) (.var (b + 6)) (.var (b + 8)) (.var (b + 9)))) →
      Prov Δ' (.eq α (consO (.var (b + 5)) (.var (b + 2)))) →
      Prov Δ' (IsCNF (.var (b + 5))) → Prov Δ' (NormLeP p (.var (b + 5)) s) →
      Prov Δ' (IsPosF (.var (b + 6))) → Prov Δ' (FormOk nilL (.var (b + 6))) → Prov Δ' (NegF (.var (b + 6)) (.var (b + 7))) →
      Prov Δ' (RankLe (.var (b + 6)) r) →
      Prov Δ' (LeO (.var (b + 10)) (omegaPowO (.var (b + 5)))) → Prov Δ' (LeO (.var (b + 2)) (omegaPowO (.var (b + 5)))) →
      Prov Δ' (Valid O p (.var (b + 8)) (consL (.var (b + 6)) Γ) (.var (b + 10)) r s) →
      Prov Δ' (Valid O p (.var (b + 9)) (consL (.var (b + 7)) Γ) (.var (b + 2)) r s) → Prov Δ' q)
    (hElim : ∀ {Δ' : List Form}, CtxFreeBelow (b + 11) Δ' → (∀ {f}, Prov Δ f → Prov Δ' f) →
      Prov Δ' (.eq h (pElim (.var (b + 5)))) → Prov Δ' (.eq α (omegaPowO (.var (b + 2)))) →
      Prov Δ' (Valid O p (.var (b + 5)) Γ (.var (b + 2)) (.succ r) s) → Prov Δ' q) :
    Prov Δ q := by
  have hp8 : TermBelow 800 p := termBelow_mono (by omega) hp
  have hh8 : TermBelow 800 h := termBelow_mono (by omega) hh
  have hG8 : TermBelow 800 Γ := termBelow_mono (by omega) hG
  have ha8 : TermBelow 800 α := termBelow_mono (by omega) ha
  have hr8 : TermBelow 800 r := termBelow_mono (by omega) hr
  have hs8 : TermBelow 800 s := termBelow_mono (by omega) hs
  have hEv := horn_elim (validBody_valid O) (termBelow_validTuple hp8 hh8 hG8 ha8 hr8 hs8) hv
  have hEvN : AllFreeBelow N (((validBody O).eval (hornDerivable (validBody O))).subst hornV (validTuple p h Γ α r s)) :=
    allFreeBelow_horn_eval_subst (validBody_valid O) (termBelow_validTuple hp hh hG ha hr hs)
  rw [valid_eval_subst] at hEv hEvN
  refine cut hEv ?_
  have hL : ∀ {f : Form} {g : Form}, Prov Δ g → Prov (f :: Δ) g := fun hx => weakHead hx
  refine orE13_head ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- 0. pTrue
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4] [b, b + 1, b + 2, b + 3, b + 4] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (hBM700 (memL_boundIn _ _)))))
      hΔ hq (allFreeBelow_or_left hEvN) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
    refine withHead fun hHead => ?_
    have he := andEL hHead
    have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
    have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he); have es := eqSymm (validTuple_inj6 he)
    exact hTrue hC hL eh
      (isCNF_congr (tbV8 (b + 2)) ha8 ea (andEL (andER hHead)))
      (normLeP_congr (tbV8 b) (tbV8 (b + 2)) (tbV8 (b + 4)) hp8 ha8 hs8 ep ea es (andEL (andER (andER hHead))))
      (memL_congr (termBelow_trueF 800) (tbV8 (b + 1)) (termBelow_trueF 800) hG8 (eqRefl _) eG (andER (andER (andER hHead))))
  · -- 1. pOr1
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
        (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _))))))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right hEvN)) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
    refine withHead fun hHead => ?_
    have he := andEL hHead
    have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
    have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
    have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
    exact hOr1 hC hL eh
      (isCNF_congr (tbV8 (b + 2)) ha8 ea (andEL (andER hHead)))
      (normLeP_congr (tbV8 b) (tbV8 (b + 2)) (tbV8 (b + 4)) hp8 ha8 hs8 ep ea es (andEL (andER (andER hHead))))
      (memL_congr (termBelow_orF (tbV8 (b + 5)) (tbV8 (b + 6))) (tbV8 (b + 1)) (termBelow_orF (tbV8 (b + 5)) (tbV8 (b + 6))) hG8 (eqRefl _) eG (andEL (andER (andER (andER hHead)))))
      (andEL (andER (andER (andER (andER hHead)))))
      (addOneLt_congr (tbV8 (b + 8)) (tbV8 (b + 2)) (tbV8 (b + 8)) ha8 (eqRefl _) ea (andEL (andER (andER (andER (andER (andER hHead)))))))
      (valid_congr O (tbV8 b) (tbV8 (b + 7)) (termBelow_consL (tbV8 (b + 5)) (tbV8 (b + 1))) (tbV8 (b + 8)) (tbV8 (b + 3)) (tbV8 (b + 4))
        hp8 (tbV8 (b + 7)) (termBelow_consL (tbV8 (b + 5)) hG8) (tbV8 (b + 8)) hr8 hs8
        ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andER (andER (andER (andER (andER (andER hHead)))))))
  · -- 2. pOr2
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, hv8] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7, b + 8] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
        (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (allBoundIn_and (hBM700 (addOneLt_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _))))))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEvN))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAdd1_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
    refine withHead fun hHead => ?_
    have he := andEL hHead
    have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
    have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
    have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
    exact hOr2 hC hL eh
      (isCNF_congr (tbV8 (b + 2)) ha8 ea (andEL (andER hHead)))
      (normLeP_congr (tbV8 b) (tbV8 (b + 2)) (tbV8 (b + 4)) hp8 ha8 hs8 ep ea es (andEL (andER (andER hHead))))
      (memL_congr (termBelow_orF (tbV8 (b + 5)) (tbV8 (b + 6))) (tbV8 (b + 1)) (termBelow_orF (tbV8 (b + 5)) (tbV8 (b + 6))) hG8 (eqRefl _) eG (andEL (andER (andER (andER hHead)))))
      (andEL (andER (andER (andER (andER hHead)))))
      (addOneLt_congr (tbV8 (b + 8)) (tbV8 (b + 2)) (tbV8 (b + 8)) ha8 (eqRefl _) ea (andEL (andER (andER (andER (andER (andER hHead)))))))
      (valid_congr O (tbV8 b) (tbV8 (b + 7)) (termBelow_consL (tbV8 (b + 6)) (tbV8 (b + 1))) (tbV8 (b + 8)) (tbV8 (b + 3)) (tbV8 (b + 4))
        hp8 (tbV8 (b + 7)) (termBelow_consL (tbV8 (b + 6)) hG8) (tbV8 (b + 8)) hr8 hs8
        ep (eqRefl _) (cons_congr (eqRefl _) eG) (eqRefl _) er es (andER (andER (andER (andER (andER (andER hHead)))))))
  · -- 3. pAnd
    exact vc_and O b hbN hb700 hp8 hh8 hG8 ha8 hr8 hs8 hΔ hq
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN)))) hAnd
  · -- 4. pEx
    exact vc_ex O b hbN hb700 hp8 hh8 hG8 ha8 hr8 hs8 hΔ hq
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN))))) hEx
  · -- 5. pCut
    exact vc_cut O b hbN hb700 hp8 hh8 hG8 ha8 hr8 hs8 hΔ hq
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN)))))) hCut
  · -- 6. pAllLeaf
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _))
        (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (hBM700 (O.allLeaf_boundIn _ _ _ _ _ _ _ _)))))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubMem_lo, hSubOk_lo, hSubAL_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
    refine withHead fun hHead => ?_
    have he := andEL hHead
    have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
    have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
    have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
    exact hAllLeaf hC hL eh
      (isCNF_congr (tbV8 (b + 2)) ha8 ea (andEL (andER hHead)))
      (normLeP_congr (tbV8 b) (tbV8 (b + 2)) (tbV8 (b + 4)) hp8 ha8 hs8 ep ea es (andEL (andER (andER hHead))))
      (memL_congr (termBelow_allF (tbV8 (b + 5)) (tbV8 (b + 6))) (tbV8 (b + 1)) (termBelow_allF (tbV8 (b + 5)) (tbV8 (b + 6))) hG8 (eqRefl _) eG (andEL (andER (andER (andER hHead)))))
      (andEL (andER (andER (andER (andER hHead)))))
      (O.allLeaf_congr (tbV8 b) (tbV8 (b + 7)) (tbV8 (b + 5)) (tbV8 (b + 6)) (tbV8 (b + 1)) (tbV8 (b + 2)) (tbV8 (b + 3)) (tbV8 (b + 4))
        hp8 (tbV8 (b + 7)) (tbV8 (b + 5)) (tbV8 (b + 6)) hG8 ha8 hr8 hs8
        ep (eqRefl _) (eqRefl _) (eqRefl _) eG ea er es (andER (andER (andER (andER (andER hHead))))))
  · -- 7. pLazy
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5] [b, b + 1, b + 2, b + 3, b + 4, b + 5] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (isCNF_boundIn _)) (allBoundIn_and (hBM700 (normLeP_boundIn _ _ _)) (hBM700 (O.lazyLeaf_boundIn _ _ _ _ _ _)))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN)))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst,
      hSubCnf_lo, hSubNorm_lo, hSubLL_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
    refine withHead fun hHead => ?_
    have he := andEL hHead
    have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
    have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
    have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
    exact hLazy hC hL eh
      (isCNF_congr (tbV8 (b + 2)) ha8 ea (andEL (andER hHead)))
      (normLeP_congr (tbV8 b) (tbV8 (b + 2)) (tbV8 (b + 4)) hp8 ha8 hs8 ep ea es (andEL (andER (andER hHead))))
      (O.lazyLeaf_congr (tbV8 b) (tbV8 (b + 5)) (tbV8 (b + 1)) (tbV8 (b + 2)) (tbV8 (b + 3)) (tbV8 (b + 4))
        hp8 (tbV8 (b + 5)) hG8 ha8 hr8 hs8 ep (eqRefl _) eG ea er es (andER (andER (andER hHead))))
  · -- 8. pInvAndL
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _)))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN))))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubMem_lo, hSubOk_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
    refine withHead fun hHead => ?_
    have he := andEL hHead
    have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
    have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
    have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
    exact hInvAndL hC hL eh
      (memL_congr (tbV8 (b + 5)) (tbV8 (b + 1)) (tbV8 (b + 5)) hG8 (eqRefl _) eG (andEL (andER hHead)))
      (andEL (andER (andER hHead)))
      (valid_congr O (tbV8 b) (tbV8 (b + 7)) (termBelow_consL (termBelow_andF (tbV8 (b + 5)) (tbV8 (b + 6))) (tbV8 (b + 1))) (tbV8 (b + 2)) (tbV8 (b + 3)) (tbV8 (b + 4))
        hp8 (tbV8 (b + 7)) (termBelow_consL (termBelow_andF (tbV8 (b + 5)) (tbV8 (b + 6))) hG8) ha8 hr8 hs8
        ep (eqRefl _) (cons_congr (eqRefl _) eG) ea er es (andER (andER (andER hHead))))
  · -- 9. pInvAndR
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7] [b, b + 1, b + 2, b + 3, b + 4, b + 5, b + 6, b + 7] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (hBM700 (memL_boundIn _ _)) (allBoundIn_and (hBM700 (formOk_boundIn _ _)) (hBM700 (valid_boundIn O _ _ _ _ _ _)))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN)))))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubMem_lo, hSubOk_lo, hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
    refine withHead fun hHead => ?_
    have he := andEL hHead
    have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
    have eG := eqSymm (validTuple_inj3 he); have ea := eqSymm (validTuple_inj4 he)
    have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
    exact hInvAndR hC hL eh
      (memL_congr (tbV8 (b + 6)) (tbV8 (b + 1)) (tbV8 (b + 6)) hG8 (eqRefl _) eG (andEL (andER hHead)))
      (andEL (andER (andER hHead)))
      (valid_congr O (tbV8 b) (tbV8 (b + 7)) (termBelow_consL (termBelow_andF (tbV8 (b + 5)) (tbV8 (b + 6))) (tbV8 (b + 1))) (tbV8 (b + 2)) (tbV8 (b + 3)) (tbV8 (b + 4))
        hp8 (tbV8 (b + 7)) (termBelow_consL (termBelow_andF (tbV8 (b + 5)) (tbV8 (b + 6))) hG8) ha8 hr8 hs8
        ep (eqRefl _) (cons_congr (eqRefl _) eG) ea er es (andER (andER (andER hHead))))
  · -- 10. pAppAll
    exact vc_appAll O b hbN hb700 hp8 hh8 hG8 ha8 hr8 hs8 hΔ hq
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN))))))))))) hAppAll
  · -- 11. pRed
    exact vc_red O b hbN hb700 hp8 hh8 hG8 ha8 hr8 hs8 hΔ hq
      (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN)))))))))))) hRed
  · -- 12. pElim
    refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4, hv5] [b, b + 1, b + 2, b + 3, b + 4, b + 5] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (hBM700 (valid_boundIn O _ _ _ _ _ _)))
      hΔ hq (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN)))))))))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, consT_subst,
      hSubV_lo O, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hp8, tb_sub_800 hh8, tb_sub_800 hG8, tb_sub_800 ha8, tb_sub_800 hr8, tb_sub_800 hs8] at hCtx ⊢
    have hC : CtxFreeBelow (b + 11) _ := ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx
    refine withHead fun hHead => ?_
    have he := andEL hHead
    have ep := eqSymm (validTuple_inj1 he); have eh := validTuple_inj2 he
    have eG := eqSymm (validTuple_inj3 he); have ea := validTuple_inj4 he
    have er := eqSymm (validTuple_inj5 he); have es := eqSymm (validTuple_inj6 he)
    exact hElim hC hL eh ea
      (valid_congr O (tbV8 b) (tbV8 (b + 5)) (tbV8 (b + 1)) (tbV8 (b + 2)) (termBelow_succ (tbV8 (b + 3))) (tbV8 (b + 4))
        hp8 (tbV8 (b + 5)) hG8 (tbV8 (b + 2)) (termBelow_succ hr8) hs8
        ep (eqRefl _) eG (eqRefl _) (congrSucc er) es (andER hHead))

/-- Unpacked 6-branch case split on `IsAll h f` allocating fresh witnesses starting at `b`. -/
theorem isAll_cases {Δ : List Form} {N : Nat} (b : Nat)
    (hbN : N ≤ b) (hb700 : b + 5 ≤ 700)
    {h f : Term} {q : Form}
    (hh : TermBelow N h) (hf : TermBelow N f)
    (hΔ : CtxFreeBelow N Δ) (hq : AllFreeBelow N q) (ha : Prov Δ (IsAll h f))
    (hAllLeaf : ∀ {Δ' : List Form}, CtxFreeBelow (b + 5) Δ' → (∀ {g}, Prov Δ g → Prov Δ' g) →
      Prov Δ' (.eq h (pAllLeaf (.var b) (.var (b + 1)) (.var (b + 2)))) →
      Prov Δ' (.eq f (allF (.var b) (.var (b + 1)))) → Prov Δ' q)
    (hInvAndL : ∀ {Δ' : List Form}, CtxFreeBelow (b + 5) Δ' → (∀ {g}, Prov Δ g → Prov Δ' g) →
      Prov Δ' (.eq h (pInvAndL (.var b) (.var (b + 1)) (.var (b + 2)))) →
      Prov Δ' (IsAll (.var (b + 2)) f) → Prov Δ' q)
    (hInvAndR : ∀ {Δ' : List Form}, CtxFreeBelow (b + 5) Δ' → (∀ {g}, Prov Δ g → Prov Δ' g) →
      Prov Δ' (.eq h (pInvAndR (.var b) (.var (b + 1)) (.var (b + 2)))) →
      Prov Δ' (IsAll (.var (b + 2)) f) → Prov Δ' q)
    (hAppAll : ∀ {Δ' : List Form}, CtxFreeBelow (b + 5) Δ' → (∀ {g}, Prov Δ g → Prov Δ' g) →
      Prov Δ' (.eq h (pAppAll (.var b) (.var (b + 1)) (.var (b + 2)) (.var (b + 3)))) →
      Prov Δ' (.neg (.eq f (allF (.var b) (.var (b + 1))))) →
      Prov Δ' (IsAll (.var (b + 3)) f) → Prov Δ' q)
    (hRed : ∀ {Δ' : List Form}, CtxFreeBelow (b + 5) Δ' → (∀ {g}, Prov Δ g → Prov Δ' g) →
      Prov Δ' (.eq h (pRed (.var b) (.var (b + 1)) (.var (b + 2)) (.var (b + 3)))) →
      Prov Δ' (IsAll (.var (b + 3)) f) → Prov Δ' q)
    (hElim : ∀ {Δ' : List Form}, CtxFreeBelow (b + 5) Δ' → (∀ {g}, Prov Δ g → Prov Δ' g) →
      Prov Δ' (.eq h (pElim (.var b))) →
      Prov Δ' (IsAll (.var b) f) → Prov Δ' q) :
    Prov Δ q := by
  have hh8 : TermBelow 800 h := termBelow_mono (by omega) hh
  have hf8 : TermBelow 800 f := termBelow_mono (by omega) hf
  have hEv := horn_elim isAllBody_valid (termBelow_pairT hh8 hf8) ha
  have hEvN : AllFreeBelow N ((isAllBody.eval (hornDerivable isAllBody)).subst hornV (pairT h f)) :=
    allFreeBelow_horn_eval_subst isAllBody_valid (termBelow_pairT hh hf)
  rw [isAll_eval_subst] at hEv hEvN
  refine cut hEv ?_
  have hBM : ∀ {p : Form}, AllBoundIn 800 906 p → AllBoundIn 700 906 p := fun h => allBoundIn_mono (by omega) (by omega) h
  have hSubIA : ∀ (z : Nat) (u : Term), 800 ≤ z → z < 900 → ∀ a1 a2, (IsAll a1 a2).subst z u = IsAll (a1.subst z u) (a2.subst z u) :=
    fun _ _ _ h2 _ _ => isAll_subst (Or.inl h2) _ _ _
  have hL : ∀ {p g : Form}, Prov Δ g → Prov (p :: Δ) g := fun hx => weakHead hx
  refine orE6_head ?_ ?_ ?_ ?_ ?_ ?_
  · refine exE_list_700_head [hv0, hv1, hv2] [b, b + 1, b + 2] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_eq _ _ _ _) hΔ hq (allFreeBelow_or_left hEvN) fun hCtx => ?_
    simp (disch := omega) only [substVars, Form.subst, tagT_subst, Code.pairT_subst, Term.subst, if_neg, ↓reduceIte,
      tb_sub_800 hh8, tb_sub_800 hf8] at hCtx ⊢
    exact hAllLeaf (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL (pair_injL assumeHead) (pair_injR assumeHead)
  · refine exE_list_700_head [hv0, hv1, hv2, hv3] [b, b + 1, b + 2, b + 3] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (hBM (isAll_boundIn _ _))) hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right hEvN)) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, hSubIA, Term.subst, if_neg, ↓reduceIte,
      tb_sub_800 hh8, tb_sub_800 hf8] at hCtx ⊢
    exact hInvAndL (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL (pair_injL (andEL assumeHead))
      (isAll_congr (tbV8 (b + 2)) (tbV8 (b + 3)) (tbV8 (b + 2)) hf8 (eqRefl _) (eqSymm (pair_injR (andEL assumeHead))) (andER assumeHead))
  · refine exE_list_700_head [hv0, hv1, hv2, hv3] [b, b + 1, b + 2, b + 3] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (hBM (isAll_boundIn _ _))) hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right hEvN))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, hSubIA, Term.subst, if_neg, ↓reduceIte,
      tb_sub_800 hh8, tb_sub_800 hf8] at hCtx ⊢
    exact hInvAndR (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL (pair_injL (andEL assumeHead))
      (isAll_congr (tbV8 (b + 2)) (tbV8 (b + 3)) (tbV8 (b + 2)) hf8 (eqRefl _) (eqSymm (pair_injR (andEL assumeHead))) (andER assumeHead))
  · refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4] [b, b + 1, b + 2, b + 3, b + 4] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (allBoundIn_and (allBoundIn_neg (allBoundIn_eq _ _ _ _)) (hBM (isAll_boundIn _ _))))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN)))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, hSubIA, Term.subst, ↓reduceIte, if_neg,
      tb_sub_800 hh8, tb_sub_800 hf8] at hCtx ⊢
    refine withHead fun hHead => ?_
    have ef := eqSymm (pair_injR (andEL hHead))
    exact hAppAll (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL (pair_injL (andEL hHead))
      (negI (negE (weakHead (andEL (andER hHead))) (eqTrans (weakHead ef) assumeHead)))
      (isAll_congr (tbV8 (b + 3)) (tbV8 (b + 4)) (tbV8 (b + 3)) hf8 (eqRefl _) ef (andER (andER hHead)))
  · refine exE_list_700_head [hv0, hv1, hv2, hv3, hv4] [b, b + 1, b + 2, b + 3, b + 4] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (hBM (isAll_boundIn _ _)))
      hΔ hq (allFreeBelow_or_left (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, hSubIA, Term.subst, if_neg, ↓reduceIte,
      tb_sub_800 hh8, tb_sub_800 hf8] at hCtx ⊢
    exact hRed (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL (pair_injL (andEL assumeHead))
      (isAll_congr (tbV8 (b + 3)) (tbV8 (b + 4)) (tbV8 (b + 3)) hf8 (eqRefl _) (eqSymm (pair_injR (andEL assumeHead))) (andER assumeHead))
  · refine exE_list_700_head [hv0, hv1] [b, b + 1] rfl (by decide) (by decide) (by simp; omega) (by simp)
      (allBoundIn_and (allBoundIn_eq _ _ _ _) (hBM (isAll_boundIn _ _)))
      hΔ hq (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right (allFreeBelow_or_right hEvN))))) fun hCtx => ?_
    simp (disch := omega) only [substVars, form_subst_and, Form.subst, tagT_subst, Code.pairT_subst, hSubIA, Term.subst, if_neg, ↓reduceIte,
      tb_sub_800 hh8, tb_sub_800 hf8] at hCtx ⊢
    exact hElim (ctxFreeBelow_mono (by simp only [List.getLastD, List.getLast_cons_cons, List.getLast_singleton]; omega) hCtx) hL (pair_injL (andEL assumeHead))
      (isAll_congr (tbV8 b) (tbV8 (b + 1)) (tbV8 b) hf8 (eqRefl _) (eqSymm (pair_injR (andEL assumeHead))) (andER assumeHead))

/-! ## 4. Iterated Cut-Elimination (`valid_elim_iter` and `valid_elim_from_omega2`) -/

theorem valid_elim_iter_closed (O : BuchholzOracle) :
    Derives (.all 0 (.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
      (.imp (Valid O (.var 2) (.var 3) (.var 4) (.var 5) (.var 0) (.var 7))
      (.imp (TauO (.var 1) (.var 6)) (.imp (LtO (.var 5) (.var 6))
        (.ex hv0 (.ex hv1 (.ex hv2
          (.and (Valid O (.var 2) (.var hv0) (.var 4) (.var hv1) .zero (.var 7))
          (.and (TauO (.add (.var 1) (.var 0)) (.var hv2)) (LtO (.var hv1) (.var hv2)))))))))))))))))) := by
  let goal := Form.all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
    (.imp (Valid O (.var 2) (.var 3) (.var 4) (.var 5) (.var 0) (.var 7))
    (.imp (TauO (.var 1) (.var 6)) (.imp (LtO (.var 5) (.var 6))
      (.ex hv0 (.ex hv1 (.ex hv2
        (.and (Valid O (.var 2) (.var hv0) (.var 4) (.var hv1) .zero (.var 7))
        (.and (TauO (.add (.var 1) (.var 0)) (.var hv2)) (LtO (.var hv1) (.var hv2))))))))))))))))
  have hBGoal : AllBoundIn 1 906 goal := by
    refine allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
      (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
                (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
                  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))))))))))))))))
  have hSub0 : ∀ t, TermBelow 1 t → goal.subst 0 t =
      .all 1 (.all 2 (.all 3 (.all 4 (.all 5 (.all 6 (.all 7
        (.imp (Valid O (.var 2) (.var 3) (.var 4) (.var 5) t (.var 7))
        (.imp (TauO (.var 1) (.var 6)) (.imp (LtO (.var 5) (.var 6))
          (.ex hv0 (.ex hv1 (.ex hv2
            (.and (Valid O (.var 2) (.var hv0) (.var 4) (.var hv1) .zero (.var 7))
            (.and (TauO (.add (.var 1) t) (.var hv2)) (LtO (.var hv1) (.var hv2)))))))))))))))) := fun t _ => by
    simp only [goal, Form.subst, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ 0 by omega), form_subst_ex_ne (show hv1 ≠ 0 by omega), form_subst_ex_ne (show hv2 ≠ 0 by omega),
      valid_subst O (z := 0) (Or.inl (by omega)), tauO_subst (x := 0) (Or.inl (by omega)), cmpO_subst (x := 0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (3 : Nat) ≠ 0 by omega, show (4 : Nat) ≠ 0 by omega,
      show (5 : Nat) ≠ 0 by omega, show (6 : Nat) ≠ 0 by omega, show (7 : Nat) ≠ 0 by omega,
      show hv0 ≠ 0 by omega, show hv1 ≠ 0 by omega, show hv2 ≠ 0 by omega]
  refine indOn 0 goal (freshInCtx_nil _) ?_ ?_
  · rw [hSub0 .zero (termBelow_zero 1)]
    refine allI 1 (freshInCtx_nil _) (allI 2 (freshInCtx_nil _) (allI 3 (freshInCtx_nil _) (allI 4 (freshInCtx_nil _)
      (allI 5 (freshInCtx_nil _) (allI 6 (freshInCtx_nil _) (allI 7 (freshInCtx_nil _) (impI (impI (impI ?_)))))))))
    refine exI_b hv0 (.var 3) _ (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (tauO_boundIn _ _) (cmpO_boundIn _ _ _))))) (tbV8 3) ?_
    simp (disch := omega) only [form_subst_ex_ne (show hv1 ≠ hv0 by omega), form_subst_ex_ne (show hv2 ≠ hv0 by omega),
      form_subst_and, valid_subst O (z := hv0) (Or.inl (by omega)), tauO_subst (x := hv0) (Or.inl (by omega)), cmpO_subst (x := hv0) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv0 by omega, show (2 : Nat) ≠ hv0 by omega, show (4 : Nat) ≠ hv0 by omega, show (7 : Nat) ≠ hv0 by omega,
      show hv1 ≠ hv0 by omega, show hv2 ≠ hv0 by omega]
    refine exI_b hv1 (.var 5) _ (allBoundIn_ex (by omega) (by omega)
      (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (tauO_boundIn _ _) (cmpO_boundIn _ _ _)))) (tbV8 5) ?_
    simp (disch := omega) only [form_subst_ex_ne (show hv2 ≠ hv1 by omega), form_subst_and,
      valid_subst O (z := hv1) (Or.inl (by omega)), tauO_subst (x := hv1) (Or.inl (by omega)), cmpO_subst (x := hv1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (1 : Nat) ≠ hv1 by omega, show (2 : Nat) ≠ hv1 by omega, show (3 : Nat) ≠ hv1 by omega,
      show (4 : Nat) ≠ hv1 by omega, show (7 : Nat) ≠ hv1 by omega, show hv2 ≠ hv1 by omega]
    refine exI_b hv2 (.var 6) _ (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (tauO_boundIn _ _) (cmpO_boundIn _ _ _))) (tbV8 6) ?_
    simp (disch := omega) only [form_subst_and, valid_subst O (z := hv2) (Or.inl (by omega)), tauO_subst (x := hv2) (Or.inl (by omega)),
      cmpO_subst (x := hv2) (Or.inl (by omega)), Term.subst, ↓reduceIte,
      show (1 : Nat) ≠ hv2 by omega, show (2 : Nat) ≠ hv2 by omega, show (3 : Nat) ≠ hv2 by omega,
      show (4 : Nat) ≠ hv2 by omega, show (5 : Nat) ≠ hv2 by omega, show (7 : Nat) ≠ hv2 by omega]
    exact andI (weakHead (weakHead assumeHead))
      (andI (tauO_congr (tbV8 1) (tbV8 6) (termBelow_add (tbV8 1) (termBelow_zero 800)) (tbV8 6) (eqSymm (addZero (.var 1))) (eqRefl _) (weakHead assumeHead))
        assumeHead)
  · rw [hSub0 (.succ (.var 0)) (termBelow_succ (termBelow_var (by omega)))]
    have hIHFree : ∀ k, 1 ≤ k → k ∉ goal.freeVars := fun k hk hm => by
      have : AllFreeBelow 1 goal := by
        intro z hz
        simp only [goal, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
        rcases hz with ⟨⟨⟨⟨⟨⟨⟨hBody, h7⟩, h6⟩, h5⟩, h4⟩, h3⟩, h2⟩, h1⟩
        rcases hBody with hv | (ht | (hlt | hex))
        · have := (validTuple_vars (.var 2) (.var 3) (.var 4) (.var 5) (.var 0) (.var 7) z).mp (hornDerivable_freeVars (validBody_valid O) _ z hv)
          rcases this with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
        · have := (pairT_vars (.var 1) (.var 6) z).mp (hornDerivable_freeVars tauBody_valid _ z ht)
          rcases this with h | h <;> simp [Term.vars] at h <;> omega
        · have := (pair3T_vars (.var 5) (.var 6) .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z hlt)
          rcases this with h | h | h <;> simp [Term.vars] at h <;> omega
        · simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hex
          rcases hex with ⟨⟨⟨hb, h802⟩, h801⟩, h800⟩
          rcases hb with hv | (ht | hlt)
          · have := (validTuple_vars (.var 2) (.var hv0) (.var 4) (.var hv1) .zero (.var 7) z).mp (hornDerivable_freeVars (validBody_valid O) _ z hv)
            rcases this with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
          · have := (pairT_vars (.add (.var 1) (.var 0)) (.var hv2) z).mp (hornDerivable_freeVars tauBody_valid _ z ht)
            rcases this with h | h <;> simp [Term.vars] at h <;> omega
          · have := (pair3T_vars (.var hv1) (.var hv2) .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z hlt)
            rcases this with h | h | h <;> simp [Term.vars] at h <;> omega
      exact absurd (this k hm) (by omega)
    refine allI 1 (freshInCtx_cons (hIHFree 1 (by omega)) (freshInCtx_nil _))
      (allI 2 (freshInCtx_cons (hIHFree 2 (by omega)) (freshInCtx_nil _))
      (allI 3 (freshInCtx_cons (hIHFree 3 (by omega)) (freshInCtx_nil _))
      (allI 4 (freshInCtx_cons (hIHFree 4 (by omega)) (freshInCtx_nil _))
      (allI 5 (freshInCtx_cons (hIHFree 5 (by omega)) (freshInCtx_nil _))
      (allI 6 (freshInCtx_cons (hIHFree 6 (by omega)) (freshInCtx_nil _))
      (allI 7 (freshInCtx_cons (hIHFree 7 (by omega)) (freshInCtx_nil _)) (impI (impI (impI ?_)))))))))
    let Δs : List Form := [LtO (.var 5) (.var 6), TauO (.var 1) (.var 6), Valid O (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0)) (.var 7), goal]
    have hV : Prov Δs (Valid O (.var 2) (pElim (.var 3)) (.var 4) (omegaPowO (.var 5)) (.var 0) (.var 7)) :=
      valid_elim O (tbV8 2) (tbV8 3) (tbV8 4) (tbV8 5) (tbV8 0) (tbV8 7) (weakHead (weakHead assumeHead))
    have hT : Prov Δs (TauO (.succ (.var 1)) (omegaPowO (.var 6))) :=
      tauO_succ (tbV8 1) (tbV8 6) (weakHead assumeHead)
    have hLt : Prov Δs (LtO (omegaPowO (.var 5)) (omegaPowO (.var 6))) :=
      omegaPowO_lt_omegaPowO (tbV8 5) (tbV8 6) assumeHead
    have hIH : Prov Δs goal := weakHead (weakHead (weakHead assumeHead))
    have s1 := allE 1 (.succ (.var 1)) _
      (safe_of_boundIn_below (lo := 2) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
                (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
                  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))))))))))))))))
        (termBelow_succ (termBelow_var (by omega)))) hIH
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ 1 by omega), form_subst_ex_ne (show hv1 ≠ 1 by omega), form_subst_ex_ne (show hv2 ≠ 1 by omega),
      valid_subst O (z := 1) (Or.inl (by omega)), tauO_subst (x := 1) (Or.inl (by omega)), cmpO_subst (x := 1) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 1 by omega, show (2 : Nat) ≠ 1 by omega, show (3 : Nat) ≠ 1 by omega,
      show (4 : Nat) ≠ 1 by omega, show (5 : Nat) ≠ 1 by omega, show (6 : Nat) ≠ 1 by omega, show (7 : Nat) ≠ 1 by omega,
      show hv0 ≠ 1 by omega, show hv1 ≠ 1 by omega, show hv2 ≠ 1 by omega] at s1
    have s2 := allE 2 (.var 2) _ (safe_self 2 _) s1; rw [form_subst_self] at s2
    have s3 := allE 3 (pElim (.var 3)) _
      (safe_of_boundIn_below (lo := 4) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
                (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
                  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))))))))))))))
        (termBelow_tagT 12 (termBelow_var (by omega)))) s2
    simp only [Form.subst, form_subst_and,
      form_subst_ex_ne (show hv0 ≠ 3 by omega), form_subst_ex_ne (show hv1 ≠ 3 by omega), form_subst_ex_ne (show hv2 ≠ 3 by omega),
      valid_subst O (z := 3) (Or.inl (by omega)), tauO_subst (x := 3) (Or.inl (by omega)), cmpO_subst (x := 3) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 3 by omega, show (1 : Nat) ≠ 3 by omega, show (2 : Nat) ≠ 3 by omega,
      show (4 : Nat) ≠ 3 by omega, show (5 : Nat) ≠ 3 by omega, show (6 : Nat) ≠ 3 by omega, show (7 : Nat) ≠ 3 by omega,
      show hv0 ≠ 3 by omega, show hv1 ≠ 3 by omega, show hv2 ≠ 3 by omega] at s3
    have s4 := allE 4 (.var 4) _ (safe_self 4 _) s3; rw [form_subst_self] at s4
    have s5 := allE 5 (omegaPowO (.var 5)) _
      (safe_of_boundIn_below (lo := 6) (hi := 906)
        (allBoundIn_all (by omega) (by omega) (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
                (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
                  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))))))))))))
        (termBelow_omegaPowO (termBelow_var (by omega)))) s4
    simp only [Form.subst, form_subst_and, tagT_subst,
      form_subst_ex_ne (show hv0 ≠ 5 by omega), form_subst_ex_ne (show hv1 ≠ 5 by omega), form_subst_ex_ne (show hv2 ≠ 5 by omega),
      valid_subst O (z := 5) (Or.inl (by omega)), tauO_subst (x := 5) (Or.inl (by omega)), cmpO_subst (x := 5) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 5 by omega, show (1 : Nat) ≠ 5 by omega, show (2 : Nat) ≠ 5 by omega,
      show (3 : Nat) ≠ 5 by omega, show (4 : Nat) ≠ 5 by omega, show (6 : Nat) ≠ 5 by omega, show (7 : Nat) ≠ 5 by omega,
      show hv0 ≠ 5 by omega, show hv1 ≠ 5 by omega, show hv2 ≠ 5 by omega] at s5
    have s6 := allE 6 (omegaPowO (.var 6)) _
      (safe_of_boundIn_below (lo := 7) (hi := 906)
        (allBoundIn_all (by omega) (by omega)
        (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
          (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _))
            (allBoundIn_imp (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))
              (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
                (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
                  (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _)))))))))))
        (termBelow_omegaPowO (termBelow_var (by omega)))) s5
    simp only [Form.subst, form_subst_and, tagT_subst, consT_subst,
      form_subst_ex_ne (show hv0 ≠ 6 by omega), form_subst_ex_ne (show hv1 ≠ 6 by omega), form_subst_ex_ne (show hv2 ≠ 6 by omega),
      valid_subst O (z := 6) (Or.inl (by omega)), tauO_subst (x := 6) (Or.inl (by omega)), cmpO_subst (x := 6) (Or.inl (by omega)),
      Term.subst, ↓reduceIte, show (0 : Nat) ≠ 6 by omega, show (1 : Nat) ≠ 6 by omega, show (2 : Nat) ≠ 6 by omega,
      show (3 : Nat) ≠ 6 by omega, show (4 : Nat) ≠ 6 by omega, show (5 : Nat) ≠ 6 by omega, show (7 : Nat) ≠ 6 by omega,
      show hv0 ≠ 6 by omega, show hv1 ≠ 6 by omega, show hv2 ≠ 6 by omega] at s6
    have s7 := allE 7 (.var 7) _ (safe_self 7 _) s6; rw [form_subst_self] at s7
    have hEx := impE (impE (impE s7 hV) hT) hLt
    have hCtx8 : CtxFreeBelow 8 [LtO (.var 5) (.var 6), TauO (.var 1) (.var 6), Valid O (.var 2) (.var 3) (.var 4) (.var 5) (.succ (.var 0)) (.var 7), goal] :=
      ctxFreeBelow_cons (allFreeBelow_horn cmpBody_valid (termBelow_pair3T (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_zero 8)))
        (ctxFreeBelow_cons (allFreeBelow_horn tauBody_valid (termBelow_pairT (termBelow_var (by omega)) (termBelow_var (by omega))))
          (ctxFreeBelow_cons (allFreeBelow_horn (validBody_valid O) (termBelow_validTuple (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega))))
            (ctxFreeBelow_cons (fun z hz => by by_cases h1 : z < 1; omega; exact absurd hz (hIHFree z (by omega))) (ctxFreeBelow_nil 8))))
    have hExFB : ∀ t, TermBelow 8 t → AllFreeBelow 8 (.ex hv0 (.ex hv1 (.ex hv2
        (.and (Valid O (.var 2) (.var hv0) (.var 4) (.var hv1) .zero (.var 7))
        (.and (TauO t (.var hv2)) (LtO (.var hv1) (.var hv2))))))) := fun t ht z hz => by
      simp only [Form.ex, Form.and, Form.freeVars, List.mem_filter, bne_iff_ne, ne_eq, List.mem_append] at hz
      rcases hz with ⟨⟨⟨hb, h802⟩, h801⟩, h800⟩
      rcases hb with hv | (htau | hlt)
      · have := (validTuple_vars (.var 2) (.var hv0) (.var 4) (.var hv1) .zero (.var 7) z).mp (hornDerivable_freeVars (validBody_valid O) _ z hv)
        rcases this with h | h | h | h | h | h <;> simp [Term.vars] at h <;> omega
      · have := (pairT_vars t (.var hv2) z).mp (hornDerivable_freeVars tauBody_valid _ z htau)
        rcases this with h | h
        · exact ht z h
        · simp [Term.vars] at h; omega
      · have := (pair3T_vars (.var hv1) (.var hv2) .zero z).mp (hornDerivable_freeVars cmpBody_valid _ z hlt)
        rcases this with h | h | h <;> simp [Term.vars] at h <;> omega
    refine cut hEx (exE_list_700_head [hv0, hv1, hv2] [10, 11, 12] rfl (by decide) (by decide) (by decide) (by decide)
      (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (valid_boundIn O _ _ _ _ _ _))
        (allBoundIn_and (allBoundIn_mono (by omega) (by omega) (tauO_boundIn _ _)) (allBoundIn_mono (by omega) (by omega) (cmpO_boundIn _ _ _))))
      hCtx8 (hExFB _ (termBelow_add (termBelow_var (by omega)) (termBelow_succ (termBelow_var (by omega)))))
      (hExFB _ (termBelow_add (termBelow_succ (termBelow_var (by omega))) (termBelow_var (by omega)))) fun _ => ?_)
    simp only [substVars]
    refine exI_list_b [hv0, hv1, hv2] [.var 10, .var 11, .var 12] _ rfl (by decide) (by decide) (by simp [tbV8])
      (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (tauO_boundIn _ _) (cmpO_boundIn _ _ _))) ?_
    simp only [substTerms]
    exact andI (andEL assumeHead)
      (andI (tauO_congr (termBelow_add (termBelow_succ (tbV8 1)) (tbV8 0)) (tbV8 12) (termBelow_add (tbV8 1) (termBelow_succ (tbV8 0))) (tbV8 12)
        (eqTrans (succAdd (.var 1) (.var 0)) (eqSymm (addSucc (.var 1) (.var 0)))) (eqRefl _) (andEL (andER assumeHead)))
        (andER (andER assumeHead)))

theorem valid_elim_iter (O : BuchholzOracle) {Δ : List Form} {k j p h Γ α τ s : Term}
    (hk : TermBelow 800 k) (hj : TermBelow 800 j) (hp : TermBelow 800 p) (hh : TermBelow 800 h)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hτ : TermBelow 800 τ) (hs : TermBelow 800 s)
    (hv : Prov Δ (Valid O p h Γ α k s)) (htau : Prov Δ (TauO j τ)) (hlt : Prov Δ (LtO α τ)) :
    Prov Δ (.ex hv0 (.ex hv1 (.ex hv2
      (.and (Valid O p (.var hv0) Γ (.var hv1) .zero s)
      (.and (TauO (.add j k) (.var hv2)) (LtO (.var hv1) (.var hv2))))))) := by
  have hi := inst01234567 (Γ := Δ) (valid_elim_iter_closed O)
    (allBoundIn_imp (valid_boundIn O _ _ _ _ _ _) (allBoundIn_imp (tauO_boundIn _ _) (allBoundIn_imp (cmpO_boundIn _ _ _)
      (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega) (allBoundIn_ex (by omega) (by omega)
        (allBoundIn_and (valid_boundIn O _ _ _ _ _ _) (allBoundIn_and (tauO_boundIn _ _) (cmpO_boundIn _ _ _)))))))))
    hk hj hp hh hG hα hτ hs
  have hExNe : ∀ {y z : Nat} {f : Form} {u : Term}, y ≠ z → (Form.ex y f).subst z u = .ex y (f.subst z u) := fun hne => form_subst_ex_ne hne _ _
  simp (disch := omega) only [Form.subst, form_subst_and, hExNe,
    vsub_lo O, vsub_hi O, tsub_lo, tsub_hi, cmpsub_lo, cmpsub_hi, if_neg,
    Term.subst, ↓reduceIte,
    tb_sub_800 hk, tb_sub_800 hj, tb_sub_800 hp, tb_sub_800 hh, tb_sub_800 hG, tb_sub_800 hα, tb_sub_800 hτ] at hi
  exact impE (impE (impE hi hv) htau) hlt

/-- Corollary: eliminating `k` cut ranks from an ordinal `< ω²` yields rank `0` strictly below `τ(3 + k)`. -/
theorem valid_elim_from_omega2 (O : BuchholzOracle) {Δ : List Form} {k p h Γ α s : Term}
    (hk : TermBelow 800 k) (hp : TermBelow 800 p) (hh : TermBelow 800 h)
    (hG : TermBelow 800 Γ) (hα : TermBelow 800 α) (hs : TermBelow 800 s)
    (hv : Prov Δ (Valid O p h Γ α k s)) (hlt : Prov Δ (LtO α omega2O)) :
    Prov Δ (.ex hv0 (.ex hv1 (.ex hv2
      (.and (Valid O p (.var hv0) Γ (.var hv1) .zero s)
      (.and (TauO (.add (.num 3) k) (.var hv2)) (LtO (.var hv1) (.var hv2))))))) := by
  have hTau1 : Prov Δ (TauO (.num 1) oneO) := tauO_succ (termBelow_zero 800) (termBelow_zeroO 800) tauO_zero
  have hTau2 : Prov Δ (TauO (.num 2) omegaO) := tauO_succ (termBelow_num 800 1) (termBelow_oneO 800) hTau1
  have hTau3 : Prov Δ (TauO (.num 3) (omegaPowO omegaO)) := tauO_succ (termBelow_num 800 2) (termBelow_omegaO 800) hTau2
  have h2LtW : Prov Δ (LtO twoO omegaO) :=
    ltO_cons_intro_head (termBelow_zeroO 800) (termBelow_oneO 800) (termBelow_oneO 800) (termBelow_zeroO 800)
      (cmpO_zero_cons (termBelow_zeroO 800) (termBelow_zeroO 800))
  have hW2LtT3 : Prov Δ (LtO omega2O (omegaPowO omegaO)) :=
    omegaPowO_lt_omegaPowO (termBelow_twoO 800) (termBelow_omegaO 800) h2LtW
  have hLtT3 : Prov Δ (LtO α (omegaPowO omegaO)) :=
    ltO_trans hα (termBelow_omega2O 800) (termBelow_omegaPowO (termBelow_omegaO 800)) hlt hW2LtT3
  exact valid_elim_iter O hk (termBelow_num 800 3) hp hh hG hα (termBelow_omegaPowO (termBelow_omegaO 800)) hs hv hTau3 hLtT3

end PAKit.Buchholz

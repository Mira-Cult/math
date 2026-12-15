import PAKit.ObjectConEmbed2b
import PAKit.BuchholzEval1

/-!
# Object-Level `Con(PA)` Buchholz Embedding (`PAKit/ObjectConEmbed.lean`)

Top-level Track 2 deliverable in `namespace PAKit.Buchholz` (zero custom axioms):
1. Re-exports `paOracle : BuchholzOracle`, `paOracle_allLeaf_step`, `paOracle_lazyLeaf_step`.
2. Defines `paStepOracle : BuchholzStepOracle`.
3. Proves `hasProofOfBottom_to_valid_root`:
   ```lean
   Derives (.imp StairCore.ObjectCon.hasProofOfBottom
     (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
       (.and (Valid paOracle (.var hv0) (.var hv1) nilL (.var hv2) .zero .zero)
       (.and (TauO (.var hv3) (.var hv4)) (LtO (.var hv2) (.var hv4))))))))))
   ```
-/

namespace PAKit.Buchholz

open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.Spec.TraceEncoding
open PAKit.ND PAKit.Code PAKit.Horn PAKit.CNF PAKit.CNFPeel PAKit.Peel
open StairCore.ObjectCon (allRows bottom gP row)
open StairCore.ObjectConPA (capTerm)

set_option autoImplicit false

/-- Concrete `BuchholzStepOracle` for the object-level Hilbert system of `StairCore.ObjectCon`. -/
def paStepOracle : BuchholzStepOracle where
  toBuchholzOracle := paOracle
  allLeaf_step := paOracle_allLeaf_step
  lazyLeaf_step := paOracle_lazyLeaf_step

private theorem tbV (v : Nat) {N : Nat} (hv : v < N) : TermBelow N (.var v) := termBelow_var hv

private theorem ex_elim_drop {Γ : List Form} (x : Nat) {p q : Form}
    (hG : FreshInCtx x Γ) (hq : x ∉ q.freeVars) (h : Prov (p :: Γ) q) :
    Prov (.ex x p :: Γ) q :=
  exE x (freshInCtx_cons (by simp [Form.ex, Form.freeVars]) hG) hq assumeHead
    (weakSub (fun _ hf => by
      rcases List.mem_cons.mp hf with rfl | h'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')) h)

private theorem closeF_botO {Γ : List Form} : Prov Γ (CloseF .zero nilL botO falseF) := by
  have hCz : Prov Γ (CloseT nilL tzO (constF .zero)) := closeT_tz (termBelow_nilL 800)
  have hFold := foldBinR_const_pos (Γ := Γ) 3 false true (termBelow_zero 800) (termBelow_zero 800) (eqRefl .zero)
  have hEqnNeg := closeF_eqn_neg (termBelow_nilL 800) (termBelow_tzO 800) (termBelow_tzO 800)
    (termBelow_constF (termBelow_zero 800)) (termBelow_constF (termBelow_zero 800)) (termBelow_falseF 800)
    hCz hCz hFold
  exact closeF_neg_pos (termBelow_nilL 800) (termBelow_eqnO (termBelow_tzO 800) (termBelow_tzO 800))
    (termBelow_falseF 800) hEqnNeg

private theorem succ_rowOrdCount_v0_le_cap {Γ : List Form} :
    Prov Γ (.le (.succ (rowOrdCount (.var 0))) (capOf railBound)) := by
  have h1Mul : Prov Γ (.eq (.mul (.num 1) (.var 0)) (.var 0)) :=
    eqTrans (succMul .zero (.var 0)) (eqTrans (congrAddL (.var 0) (zeroMul (.var 0))) (zeroAdd (.var 0)))
  have h2Mul : Prov Γ (.eq (.mul (.num 2) (.var 0)) (.add (.var 0) (.var 0))) :=
    eqTrans (succMul (.num 1) (.var 0)) (congrAddL (.var 0) h1Mul)
  have h2Le4 : Prov Γ (.le (.add (.var 0) (.var 0)) (.mul (.num 4) (.var 0))) :=
    leRwL _ h2Mul (mulLeMulR (.var 0) (numLe (m := 2) (n := 4) (by omega)))
  have hStep : Prov Γ (.eq (.succ (rowOrdCount (.var 0))) (.add (.add (.var 0) (.var 0)) (.num 3))) :=
    eqSymm (addSucc (.add (.var 0) (.var 0)) (.num 2))
  exact leRwL _ (eqSymm hStep)
    (leTransCtx (addLeAddR (.num 3) h2Le4)
      (mul4_add_le_capOf (c := 3) (leftLeAdd (.var 0) capTerm) (by omega)))

/-- Headline Track 2 theorem: an object-level PA proof of `⊥` (`StairCore.ObjectCon.hasProofOfBottom`)
    yields a cut-free Buchholz `Valid paOracle` derivation of the empty sequent `nilL` at ordinal
    `α < τ(k)` with shift `0`. -/
theorem hasProofOfBottom_to_valid_root :
    Derives (.imp StairCore.ObjectCon.hasProofOfBottom
      (.ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
        (.and (Valid paOracle (.var hv0) (.var hv1) nilL (.var hv2) .zero .zero)
        (.and (TauO (.var hv3) (.var hv4)) (LtO (.var hv2) (.var hv4)))))))))) := by
  let Q : Form :=
    .ex hv0 (.ex hv1 (.ex hv2 (.ex hv3 (.ex hv4
      (.and (Valid paOracle (.var hv0) (.var hv1) nilL (.var hv2) .zero .zero)
      (.and (TauO (.var hv3) (.var hv4)) (LtO (.var hv2) (.var hv4))))))))
  have hQClosed : ∀ z, z ∉ Q.freeVars := by
    intro z hz
    simp only [Q, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne] at hz
    rcases hz with ⟨⟨⟨⟨⟨hBody, h4⟩, h3⟩, h2⟩, h1⟩, h0⟩
    rcases hBody with hV | hT | hL
    · have h := (validTuple_vars (.var hv0) (.var hv1) nilL (.var hv2) .zero .zero z).mp
        (hornDerivable_freeVars (validBody_valid paOracle) _ z hV)
      simp [Term.vars] at h
      rcases h with rfl | rfl | rfl <;> contradiction
    · have h := (pairT_vars (.var hv3) (.var hv4) z).mp
        (hornDerivable_freeVars tauBody_valid _ z hT)
      simp [Term.vars] at h
      rcases h with rfl | rfl <;> contradiction
    · have h := (pair3T_vars (.var hv2) (.var hv4) .zero z).mp
        (hornDerivable_freeVars cmpBody_valid _ z hL)
      simp [Term.vars] at h
      rcases h with rfl | rfl <;> contradiction
  -- Eliminate all 11 outer existentials of `hasProofOfBottom` in empty outer context.
  change Prov [] (.imp StairCore.ObjectCon.hasProofOfBottom Q)
  refine impI ?_
  change Prov [Form.ex 0 (Form.ex 1 (Form.ex 2 (Form.ex 3 (Form.ex 4 (Form.ex 5
    (Form.ex 6 (Form.ex 7 (Form.ex 8 (Form.ex 9 (Form.ex 10
      (.and allRows (row (.var 0) (gP bottom)))))))))))))] Q
  refine ex_elim_drop 0 (freshInCtx_nil _) (hQClosed 0)
    (ex_elim_drop 1 (freshInCtx_nil _) (hQClosed 1)
    (ex_elim_drop 2 (freshInCtx_nil _) (hQClosed 2)
    (ex_elim_drop 3 (freshInCtx_nil _) (hQClosed 3)
    (ex_elim_drop 4 (freshInCtx_nil _) (hQClosed 4)
    (ex_elim_drop 5 (freshInCtx_nil _) (hQClosed 5)
    (ex_elim_drop 6 (freshInCtx_nil _) (hQClosed 6)
    (ex_elim_drop 7 (freshInCtx_nil _) (hQClosed 7)
    (ex_elim_drop 8 (freshInCtx_nil _) (hQClosed 8)
    (ex_elim_drop 9 (freshInCtx_nil _) (hQClosed 9)
    (ex_elim_drop 10 (freshInCtx_nil _) (hQClosed 10) ?_))))))))))
  -- Build `CtxRowCap p (.var 0) botO cap` and isolate it as the sole context assumption.
  let ctx := tuple11T (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
    (.var 6) (.var 7) (.var 8) (.var 9) (.var 10)
  let cap := capOf railBound
  let p := pairT ctx cap
  have hCtx15 : TermBelow 15 ctx :=
    termBelow_tuple11T (tbV 0 (by omega)) (tbV 1 (by omega)) (tbV 2 (by omega)) (tbV 3 (by omega))
      (tbV 4 (by omega)) (tbV 5 (by omega)) (tbV 6 (by omega)) (tbV 7 (by omega))
      (tbV 8 (by omega)) (tbV 9 (by omega)) (tbV 10 (by omega))
  have hCap15 : TermBelow 15 cap :=
    termBelow_add (termBelow_mul (termBelow_num 15 16) (termBelow_mono (by omega) termBelow_railBound))
      (termBelow_num 15 32)
  have hP15 : TermBelow 15 p := termBelow_pairT hCtx15 hCap15
  have hBot15 : TermBelow 15 botO := termBelow_negO (termBelow_eqnO (termBelow_tzO 15) (termBelow_tzO 15))
  have hCtx800 : TermBelow 800 ctx := termBelow_mono (by omega) hCtx15
  have hCap800 : TermBelow 800 cap := termBelow_mono (by omega) hCap15
  have hP800 : TermBelow 800 p := termBelow_mono (by omega) hP15
  have hBot800 : TermBelow 800 botO := termBelow_mono (by omega) hBot15
  have hRow : Prov [.and allRows (row (.var 0) (gP bottom))] (gPRow (.var 0) botO) :=
    row_gP_to_gPRow (andER assumeHead)
  have hCtxRow : Prov [.and allRows (row (.var 0) (gP bottom))] (CtxRowCap p (.var 0) botO cap) :=
    ctxRowCap_intro hP800 (tbV 0 (by omega)) hBot800 hCap800 hCap800
      (by simp [Term.vars]) (by intro hm; have := hBot15 21 hm; omega)
      (eqRefl p) (eqRefl cap) (leRefl cap) (ltSuccSelf (.var 0)) hRow (andEL assumeHead)
  suffices hFromCtx : Prov [CtxRowCap p (.var 0) botO cap] Q from
    impE (ofDerives (impI (Γ := []) hFromCtx)) hCtxRow
  -- Allocate `ω0 = ω * rowOrdCount(v0)` at variable 15.
  have hΔ15 : CtxFreeBelow 15 [CtxRowCap p (.var 0) botO cap] :=
    ctxFreeBelow_cons (fun z hz => by
      rcases ctxRowCap_freeVars p (.var 0) botO cap z hz with h | h | h | h
      · exact hP15 z h
      · exact tbV 0 (by omega) z h
      · exact hBot15 z h
      · exact hCap15 z h) (ctxFreeBelow_nil 15)
  have hQ15 : AllFreeBelow 15 Q := fun z hz => (hQClosed z hz).elim
  refine withRep1 (N := 15) (by omega) hΔ15 hQ15 (termBelow_rowOrdCount (tbV 0 (by omega))) fun hΔ16 => ?_
  -- Build root cut `pCut trueF pTrue (pLazy (tagLazyRow (.var 0) nilL botO))` at `α = consO oneO (.var 15) < ω²`.
  let Δ1 : List Form := [RepeatOmegaO oneO (rowOrdCount (.var 0)) (.var 15), CtxRowCap p (.var 0) botO cap]
  let α := consO oneO (.var 15)
  let rootH := pCut trueF pTrue (pLazy (tagLazyRow (.var 0) nilL botO))
  have hα800 : TermBelow 800 α := termBelow_consO (termBelow_oneO 800) (tbV 15 (by omega))
  have hTag800 : TermBelow 800 (tagLazyRow (.var 0) nilL botO) :=
    termBelow_tagT 1 (termBelow_pair3T (tbV 0 (by omega)) (termBelow_nilL 800) hBot800)
  have hRootH800 : TermBelow 800 rootH :=
    termBelow_tagT 6 (termBelow_pair3T (termBelow_trueF 800) (termBelow_tagT 0 (termBelow_zero 800))
      (termBelow_tagT 8 hTag800))
  have hRep0 : Prov Δ1 (RepeatOmegaO oneO (rowOrdCount (.var 0)) (.var 15)) := assumeHead
  have hRepα : Prov Δ1 (RepeatOmegaO oneO (.succ (rowOrdCount (.var 0))) α) :=
    repeatOmegaO_succ (termBelow_oneO 800) (termBelow_rowOrdCount (tbV 0 (by omega))) (tbV 15 (by omega)) hRep0
  have hCnf0 : Prov Δ1 (IsCNF (.var 15)) :=
    repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_rowOrdCount (tbV 0 (by omega))) (tbV 15 (by omega)) isCNF_one hRep0
  have hCnfα : Prov Δ1 (IsCNF α) :=
    repeatOmegaO_isCNF (termBelow_oneO 800) (termBelow_succ (termBelow_rowOrdCount (tbV 0 (by omega)))) hα800 isCNF_one hRepα
  have hCapLeBound : Prov Δ1 (.le cap (.add .zero (.add cap (.num 4)))) :=
    leTransCtx (leftLeAdd cap (.num 4)) (rightLeAdd .zero (.add cap (.num 4)))
  have hOneLeBound : Prov Δ1 (.le (.num 1) (.add .zero (.add cap (.num 4)))) :=
    leTransCtx (leTransCtx (numLe (m := 1) (n := 32) (by omega)) (rightLeAdd (.mul (.num 16) railBound) (.num 32))) hCapLeBound
  have hNormα : Prov Δ1 (NormLeP p α .zero) :=
    normLeP_intro hCtx800 hCap800 hα800 (termBelow_zero 800)
      (repeatOmegaO_one_normLe (termBelow_succ (termBelow_rowOrdCount (tbV 0 (by omega)))) hα800
        (termBelow_add (termBelow_zero 800) (termBelow_add hCap800 (termBelow_num 800 4)))
        hRepα hOneLeBound (leTransCtx succ_rowOrdCount_v0_le_cap hCapLeBound))
  have hNorm0 : Prov Δ1 (NormLeP p (.var 15) .zero) :=
    repeatOmegaO_one_normLeP_of_le hP800 hCtx800 hCap800
      (termBelow_succ (termBelow_rowOrdCount (tbV 0 (by omega)))) hα800
      (termBelow_rowOrdCount (tbV 0 (by omega))) (tbV 15 (by omega)) (termBelow_zero 800)
      (eqRefl p) hNormα hRepα hRep0 (leOfLt (ltSuccSelf _))
  have hNormZ : Prov Δ1 (NormLeP p zeroO .zero) :=
    normLeP_finiteNum_of_cap (n := 0) hP800 hCtx800 hCap800 (termBelow_zero 800) (eqRefl p) (eqRefl cap) (by omega)
  have hVLeft : Prov Δ1 (Valid paOracle p pTrue (consL trueF nilL) zeroO cap .zero) :=
    valid_true paOracle hP800 (termBelow_consL (termBelow_trueF 800) (termBelow_nilL 800))
      (termBelow_zeroO 800) hCap800 (termBelow_zero 800)
      (isCNF_finiteNum 0) hNormZ (memL_head (termBelow_trueF 800) (termBelow_nilL 800))
  have hLazyLeaf : Prov Δ1 (paOracle.LazyLeaf p (tagLazyRow (.var 0) nilL botO) (consL falseF nilL) (.var 15) cap .zero) :=
    paOracle_lazyLeaf_row hP800 (tbV 0 (by omega)) (termBelow_nilL 800) hBot800 (termBelow_falseF 800)
      (termBelow_consL (termBelow_falseF 800) (termBelow_nilL 800)) (tbV 15 (by omega)) hCap800 (termBelow_zero 800)
      (weakHead assumeHead) (envOk_nil (termBelow_nilL 800)) (envBound_nil (termBelow_zero 800))
      closeF_botO (memL_head (termBelow_falseF 800) (termBelow_nilL 800)) hRep0
  have hVRight : Prov Δ1 (Valid paOracle p (pLazy (tagLazyRow (.var 0) nilL botO)) (consL falseF nilL) (.var 15) cap .zero) :=
    valid_lazy paOracle hP800 hTag800 (termBelow_consL (termBelow_falseF 800) (termBelow_nilL 800))
      (tbV 15 (by omega)) hCap800 (termBelow_zero 800) hCnf0 hNorm0 hLazyLeaf
  have hZeroLtCap : Prov Δ1 (.lt .zero cap) :=
    ltRwR .zero (eqSymm (addSucc (.mul (.num 16) railBound) (.num 31))) (zeroLtSucc _)
  have hRkLt : Prov Δ1 (RankLt trueF cap) :=
    rankLt_intro (termBelow_trueF 800) (termBelow_zero 800) hCap800 rankF_true hZeroLtCap
  have hLtZα : Prov Δ1 (LtO zeroO α) := cmpO_zero_cons (termBelow_oneO 800) (tbV 15 (by omega))
  have hLt0α : Prov Δ1 (LtO (.var 15) α) :=
    repeatOmegaO_lt_of_lt (termBelow_oneO 800) (termBelow_rowOrdCount (tbV 0 (by omega)))
      (termBelow_succ (termBelow_rowOrdCount (tbV 0 (by omega)))) (tbV 15 (by omega)) hα800
      isRawE0_one (ltSuccSelf _) hRep0 hRepα
  have hVRoot : Prov Δ1 (Valid paOracle p rootH nilL α cap .zero) :=
    valid_cut paOracle hP800 (termBelow_trueF 800) (termBelow_falseF 800)
      (termBelow_tagT 0 (termBelow_zero 800)) (termBelow_tagT 8 hTag800)
      (termBelow_nilL 800) hα800 (termBelow_zeroO 800) (tbV 15 (by omega)) hCap800 (termBelow_zero 800)
      hCnfα hNormα (formOk_true (termBelow_nilL 800)) negF_true hRkLt hLtZα hLt0α hVLeft hVRight
  have hLtω2 : Prov Δ1 (LtO α omega2O) :=
    repeatOmegaO_lt_omegaPow (termBelow_oneO 800) (termBelow_twoO 800)
      (termBelow_succ (termBelow_rowOrdCount (tbV 0 (by omega)))) hα800
      (ltO_finiteNum (m := 1) (n := 2) (by omega)) hRepα
  -- Eliminate all `cap` cut ranks and pack `[p, h', α', 3 + cap, τ']` into `[hv0..hv4]`.
  refine cut (valid_elim_from_omega2 paOracle hCap800 hP800 hRootH800 (termBelow_nilL 800) hα800 (termBelow_zero 800) hVRoot hLtω2) ?_
  have hFr : ∀ z, 16 ≤ z → FreshInCtx z Δ1 ∧ z ∉ Q.freeVars := fun z hz =>
    ⟨fun _ hm hf => by have := hΔ16 _ hm z hf; omega, hQClosed z⟩
  refine exE_list_fresh_head [hv0, hv1, hv2] [20, 21, 22] rfl (by decide) (by decide) (by decide) (by decide)
    (allBoundIn_and (valid_boundIn paOracle _ _ _ _ _ _) (allBoundIn_and (tauO_boundIn _ _) (cmpO_boundIn _ _ _)))
    (fun y hy => hFr y (by simp at hy; omega))
    (fun v hv => ⟨(hFr v (by simp at hv; omega)).1, (hFr v (by simp at hv; omega)).2, by
      intro hm
      simp only [exList, Form.ex, Form.and, Form.freeVars, List.mem_filter, List.mem_append, bne_iff_ne] at hm
      rcases hm with ⟨⟨⟨hB, h2⟩, h1⟩, h0⟩
      rcases hB with hV | hT | hL
      · have h := (validTuple_vars p (.var hv0) nilL (.var hv1) .zero .zero v).mp
          (hornDerivable_freeVars (validBody_valid paOracle) _ v hV)
        simp [Term.vars] at h
        rcases h with hpv | rfl | rfl
        · have := hP15 v hpv; simp at hv; omega
        · exact h0 rfl
        · exact h1 rfl
      · have h := (pairT_vars (.add (.num 3) cap) (.var hv2) v).mp
          (hornDerivable_freeVars tauBody_valid _ v hT)
        simp [Term.vars, Term.num] at h
        rcases h with hcv | rfl
        · have := hCap15 v hcv; simp at hv; omega
        · exact h2 rfl
      · have h := (pair3T_vars (.var hv1) (.var hv2) .zero v).mp
          (hornDerivable_freeVars cmpBody_valid _ v hL)
        simp [Term.vars] at h
        rcases h with rfl | rfl
        · exact h1 rfl
        · exact h2 rfl⟩) ?_
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substVars, form_subst_and, Form.subst,
    valid_subst paOracle, tauO_subst, cmpO_subst, nilL, Term.subst, if_neg, ↓reduceIte,
    tb_sub_800 hP800, tb_sub_800 hCap800]
  refine exI_list_b [hv0, hv1, hv2, hv3, hv4] [p, .var 20, .var 21, .add (.num 3) cap, .var 22] _ rfl
    (by decide) (by decide)
    (by simp [hP800, tbV 20 (N := 800) (by omega), tbV 21 (N := 800) (by omega),
      termBelow_add (termBelow_num 800 3) hCap800, tbV 22 (N := 800) (by omega)])
    (allBoundIn_and (valid_boundIn paOracle _ _ _ _ _ _) (allBoundIn_and (tauO_boundIn _ _) (cmpO_boundIn _ _ _))) ?_
  simp (disch := first | omega | decide | (left; decide) | (right; decide)) only [substTerms, form_subst_and, Form.subst,
    valid_subst paOracle, tauO_subst, cmpO_subst, nilL, Term.subst, if_neg, ↓reduceIte,
    tb_sub_800 hP800, tb_sub_800 hCap800]
  exact assumeHead

end PAKit.Buchholz

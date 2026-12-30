import StockSponsorPRADelayedTree

/-!
**Search terms** · checked guard subtree · delayed instruction expansion | exact plan | all structural cases | eigenvariable refresh
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair)
open Aperture.PRA
open Aperture.PRA.StockWordFields (push_model tail_model)
open Aperture.PRA.StockPairRaw (cons_eta)
open StockD4CodeHeader (frame instr plan mk okPR and_eval eq_eval)
open StockD4CodeBasic (header sel f p)
open StockD4CodeSigned (vals fields sel_eval)
open StockD4CodeMux (mux chosen select)
open StockIndexedUnifiedPRArithmetic (field matchTag)
open StockIndexedUnifiedPRRawRoles (lenPR)
open StockIndexedUnifiedPRPaint (pushPR)
open StockIndexedUnifiedPRScaffold (tailPR)
open StockIndexedUnifiedPRRawPaint (paintPR)
open StockIndexedUnifiedPRRawRoles (big)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]

set_option maxHeartbeats 4000000

theorem child {w c D ρ : M} (h : StockD4CodeSigned.childGood testStep w D c)
    (hr : closedRenM ρ = O) :
    at2 check (wrap c ρ) (paintBrM ρ D) = O := wrap_ok h.2 hr

theorem read {i F a : M} (ρ : M) (h : i <ₚ at1 lenPR F ∧ valAtM i F = a) :
    i <ₚ at1 lenPR (paintBrM ρ F) ∧ valAtM i (paintBrM ρ F) = paintSignedM ρ a := by
  rw [paintBrM_len,valAtM_paintBrM ρ h.1,h.2]
  exact ⟨h.1,rfl⟩

theorem family_child {s n a F c w ρ : M}
    (fresh : at2 freshOkPR (pairN s n) (pairN a F) = O)
    (orig : StockD4CodeSigned.childGood testStep w
      (consN (sNegM (plugM (ePM s n) Z a)) F) c) (hr : closedRenM ρ = O) :
    let m := maxM (roofM (paintEM ρ a)) (brRoofM (paintBrM ρ F))
    let r := consN (bindM s n (ePM s m)) ρ
    at2 freshOkPR (pairN s m) (pairN (paintEM ρ a) (paintBrM ρ F)) = O ∧
    at2 check (wrap c r)
      (consN (sNegM (plugM (ePM s m) Z (paintEM ρ a))) (paintBrM ρ F)) = O := by
  intro m r
  obtain ⟨ha,hF⟩ := (freshOkM_iff ..).mp fresh
  have hnew : closedRenM r = O := (closedRenM_cons ..).mpr
    ⟨by rw [wfEM_rec, ePM, fieldM_node2_0, fieldM_node2_1, fieldM_node2_2]
        simp only [ite_true]
        exact ite_eq_left rfl,
     closedEM_p _ _ Z, hr⟩
  refine ⟨(freshOkM_iff ..).mpr ⟨le_maxM_left ..,le_maxM_right ..⟩, ?_⟩
  have k := child orig hnew
  rw [paintBrM_cons, paintSignedM_neg, paintEM_plug hnew, paintEM_p] at k
  unfold r at k
  rw [renLookupM_cons,ite_eq_left rfl,paintEM_extend_fresh ha,paintBrM_extend_fresh hF] at k
  exact k

theorem ready_wrap {w ρ : M} (ok : at2 baseOk w (frame w) = O) (hr : closedRenM ρ = O) :
    Ready (at2 openPR (wrap w ρ) (paintBrM ρ (frame w))) (paintBrM ρ (frame w)) (plan w) := by
  have q := ((base_iff ..).mp ok).2.2
  rw [chosen] at q
  rw [open_wrap]
  by_cases t0 : fieldM (instr w) 0 = lit 0
  · rw [t0] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeThin.thin_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,wrap_price]
    obtain ⟨fit, route, next, bill⟩ := h
    rw [paintBrM_len,← route,← paint_select ρ _ _ fit]
    rw [route]
    exact ⟨fit, rfl, child next hr, bill⟩
  by_cases t1 : fieldM (instr w) 0 = lit 1
  · rw [t1] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeBasicGeneral.cut_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,wrap_price]
    obtain ⟨l,r,bill⟩ := h
    have L := child l hr
    have R := child r hr
    rw [paintBrM_cons,paintSignedM_neg] at L
    rw [paintBrM_cons,paintSignedM_pos] at R
    exact ⟨L,R,bill⟩
  by_cases t2 : fieldM (instr w) 0 = lit 2
  · rw [t2] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeSigned.split_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node4_0,fieldM_node4_1,fieldM_node4_2,fieldM_node4_3,fieldM_node4_4,wrap_price]
    obtain ⟨src,next,bill⟩ := h
    have i := read ρ src
    rw [paintSignedM_pos,paintEM_conj] at i
    have k := child next hr
    rw [paintBrM_cons,paintSignedM_pos,paintBrM_cons,paintSignedM_pos] at k
    exact ⟨i.1,i.2,k,bill⟩
  by_cases t3 : fieldM (instr w) 0 = lit 3
  · rw [t3] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeSigned.offer_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node5_0,fieldM_node5_1,fieldM_node5_2,fieldM_node5_3,fieldM_node5_4,fieldM_node5_5,wrap_price]
    obtain ⟨src,l,r,bill⟩ := h
    have i := read ρ src
    rw [paintSignedM_neg,paintEM_conj] at i
    have L := child l hr
    have R := child r hr
    rw [paintBrM_cons,paintSignedM_neg] at L R
    exact ⟨i.1,i.2,L,R,bill⟩
  by_cases t4 : fieldM (instr w) 0 = lit 4
  · rw [t4] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeQuant.fam_eval testStep freshOkPR w).mp q
    simp [Ready,lit_eq_iff,fieldM_node5_0,fieldM_node5_1,fieldM_node5_2,fieldM_node5_3,fieldM_node5_4,fieldM_node5_5,wrap_price]
    obtain ⟨src,fr,next,bill⟩ := h
    have i := read ρ src
    rw [paintSignedM_neg,paintEM_all] at i
    have k := family_child fr next hr
    exact ⟨i.1,i.2,k.1,k.2,bill⟩
  by_cases t5 : fieldM (instr w) 0 = lit 5
  · rw [t5] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeSigned.negate_eval testStep w 17 18 StockD4CodeSigned.negateP).mp q
    simp [Ready,lit_eq_iff,fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,wrap_price]
    obtain ⟨src,next,bill⟩ := h
    rw [StockD4CodeSigned.methodP] at bill
    have j := read ρ src
    change _ ∧ _ = paintSignedM ρ (sPosM _) at j
    rw [paintSignedM_pos,paintEM_neg] at j
    have k := child next hr
    change at2 check _ (paintBrM ρ (consN (sNegM _) _)) = O at k
    rw [paintBrM_cons,paintSignedM_neg] at k
    exact ⟨j.1,j.2,k,bill⟩
  by_cases t6 : fieldM (instr w) 0 = lit 6
  · rw [t6] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeSigned.negate_eval testStep w 18 17 StockD4CodeSigned.negateN).mp q
    simp [Ready,lit_eq_iff,fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3,wrap_price]
    obtain ⟨src,next,bill⟩ := h
    rw [StockD4CodeSigned.methodN] at bill
    have j := read ρ src
    change _ ∧ _ = paintSignedM ρ (sNegM _) at j
    rw [paintSignedM_neg,paintEM_neg] at j
    have k := child next hr
    change at2 check _ (paintBrM ρ (consN (sPosM _) _)) = O at k
    rw [paintBrM_cons,paintSignedM_pos] at k
    exact ⟨j.1,j.2,k,bill⟩
  by_cases t7 : fieldM (instr w) 0 = lit 7
  · rw [t7] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeQuant.allT_eval testStep termOkPR w).mp q
    simp [Ready,lit_eq_iff,fieldM_node5_0,fieldM_node5_1,fieldM_node5_2,fieldM_node5_3,fieldM_node5_4,fieldM_node5_5,wrap_price]
    obtain ⟨src,tm,next,bill⟩ := h
    have j := read ρ src
    rw [paintSignedM_pos,paintEM_all] at j
    have k := child next hr
    change at2 check _ (paintBrM ρ (consN (sPosM (plugM _ Z _)) _)) = O at k
    rw [paintBrM_cons,paintSignedM_pos,paintEM_plug hr] at k
    obtain ⟨wf,cl⟩ := (termOkM_iff ..).mp tm
    exact ⟨j.1,j.2,(termOkM_iff ..).mpr (closed_wf_paintEM hr wf cl),k,bill⟩
  by_cases t8 : fieldM (instr w) 0 = lit 8
  · rw [t8] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeQuant.alias_eval testStep w 17).mp q
    simp [Ready,lit_eq_iff,fieldM_node5_0,fieldM_node5_1,fieldM_node5_2,fieldM_node5_3,fieldM_node5_4,fieldM_node5_5,wrap_price]
    obtain ⟨src,next,bill⟩ := h
    have j := read ρ src
    change _ ∧ _ = paintSignedM ρ (sPosM _) at j
    rw [paintSignedM_pos,paintEM_ap,paintEM_abs] at j
    have k := child next hr
    change at2 check _ (paintBrM ρ (consN (sPosM (plugM _ Z _)) _)) = O at k
    rw [paintBrM_cons,paintSignedM_pos,paintEM_plug hr] at k
    exact ⟨j.1,j.2,k,bill⟩
  by_cases t9 : fieldM (instr w) 0 = lit 9
  · rw [t9] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeQuant.alias_eval testStep w 18).mp q
    simp [Ready,lit_eq_iff,fieldM_node5_0,fieldM_node5_1,fieldM_node5_2,fieldM_node5_3,fieldM_node5_4,fieldM_node5_5,wrap_price]
    obtain ⟨src,next,bill⟩ := h
    have j := read ρ src
    change _ ∧ _ = paintSignedM ρ (sNegM _) at j
    rw [paintSignedM_neg,paintEM_ap,paintEM_abs] at j
    have k := child next hr
    change at2 check _ (paintBrM ρ (consN (sNegM (plugM _ Z _)) _)) = O at k
    rw [paintBrM_cons,paintSignedM_neg,paintEM_plug hr] at k
    exact ⟨j.1,j.2,k,bill⟩
  by_cases t10 : fieldM (instr w) 0 = lit 10
  · rw [t10] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeBasicGeneral.bot_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node1_0,fieldM_node1_1]
    have j := read ρ h.1
    rw [paintSignedM_pos,paintEM_bot] at j
    exact ⟨j.1,j.2,h.2⟩
  by_cases t11 : fieldM (instr w) 0 = lit 11
  · rw [t11] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeBasicGeneral.link_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node3_0,fieldM_node3_1,fieldM_node3_2,fieldM_node3_3]
    have j := read ρ h.1
    have k := read ρ h.2.1
    rw [paintSignedM_pos] at j
    rw [paintSignedM_neg] at k
    exact ⟨j.1,k.1,j.2,k.2,h.2.2⟩
  by_cases t12 : fieldM (instr w) 0 = lit 12
  · rw [t12] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeArithmetic.clash_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2]
    obtain ⟨valid,neg,bill⟩ := h
    have j := read ρ neg
    rw [paintSignedM_neg,paintEM_eq] at j
    obtain ⟨ok',ends⟩ := Anchored.check_paint ρ _ _ valid
    have slots : Anchored.slotsM (paintLineM ρ (fieldM (instr w) 2)) (paintBrM ρ (frame w)) =
        Anchored.slotsM (fieldM (instr w) 2) (frame w) :=
      Anchored.slots_under_paint paintPR ρ _ _ _
    rw [ends,fstPair,sndPair,slots]
    exact ⟨j.1,ok',j.2,bill⟩
  by_cases t13 : fieldM (instr w) 0 = lit 13
  · rw [t13] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeArithmetic.impossible_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node2_0,fieldM_node2_1,fieldM_node2_2]
    obtain ⟨valid,eqn,bill⟩ := h
    obtain ⟨ok',ends⟩ := Anchored.check_paint ρ _ _ valid
    have slots : Anchored.slotsM (paintLineM ρ (fieldM (instr w) 2)) (paintBrM ρ (frame w)) =
        Anchored.slotsM (fieldM (instr w) 2) (frame w) :=
      Anchored.slots_under_paint paintPR ρ _ _ _
    rw [ends,eqn,fstPair,sndPair,paintEM_succ,paintEM_zero,slots]
    exact ⟨ok',rfl,bill⟩
  by_cases t14 : fieldM (instr w) 0 = lit 14
  · rw [t14] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (StockD4CodeBasicGeneral.reserve_eval testStep w).mp q
    simp [Ready,lit_eq_iff,fieldM_node1_0,fieldM_node1_1,wrap_price]
    exact ⟨child h.1 hr,h.2⟩
  by_cases t15 : fieldM (instr w) 0 = lit 15
  · rw [t15] at q ⊢
    simp [table, StockD4CodeMux.branches, StockD4CodeMux.select] at q
    have h := (provider_eval w).mp q
    simp [Ready,lit_eq_iff,fieldM_node1_0,fieldM_node1_1]
    have k : at2 treeCodeOkPR (codeTreeM (fieldM (instr w) 1) (frame w) ρ)
        (paintBrM ρ (frame w)) = O :=
      (treeCodeOk_iff ..).mpr ⟨_,_,_,.inl rfl,h.1,hr,rfl⟩
    rw [tree_price k,treeCodePlan_tree]
    exact ⟨tree_ok k,h.2⟩
  by_cases t16 : fieldM (instr w) 0 = lit 16
  · rw [t16] at q ⊢
    simp [table, StockD4CodeMux.select, lit_eq_iff] at q
    have h := (subtree_eval w).mp q
    have k : at2 treeCodeOkPR (codeTreeM (fieldM (instr w) 1) (frame w) ρ)
        (paintBrM ρ (frame w)) = O :=
      (treeCodeOk_iff ..).mpr ⟨_,_,_,.inl rfl,h.1,hr,rfl⟩
    have a := tree_ready k
    rw [open_tree k,tree_price k,treeCodePlan_tree,← h.2] at a
    simpa [lit_eq_iff] using a
  simp [table, StockD4CodeMux.branches, StockD4CodeMux.select, t0,t1,t2,t3,t4,t5,t6,t7,t8,t9,t10,t11,t12,t13,t14,t15,t16] at q
  exact False.elim (zeroNeOne q)

end StockSponsor.PRA.Delayed
#print axioms StockSponsor.PRA.Delayed.ready_wrap

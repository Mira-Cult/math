import StockSponsorPRADelayedOpen

/-!
**Search terms** · tree extension | expansion transfer | exact pending charge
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


def Ready (ins F p : M) : Prop :=
    let tag := fieldM ins 0
    (tag = lit 0 ∧
      let is := fieldM ins 1; let D := fieldM ins 2; let c' := fieldM ins 3
      (∀ k : M, k <ₚ at1 lenPR is → valAtM k is <ₚ at1 lenPR F) ∧
      selectRowsM is F = D ∧ at2 check c' D = O ∧ p = thinM is (at1 price c')) ∨
    (tag = lit 1 ∧
      let a := fieldM ins 1; let cL := fieldM ins 2; let cR := fieldM ins 3
      at2 check cL (consN (sNegM a) F) = O ∧ at2 check cR (consN (sPosM a) F) = O ∧
      p = cutM (at1 price cL) (at1 price cR)) ∨
    (tag = lit 2 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3; let c' := fieldM ins 4
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eConjM a b) ∧
      at2 check c' (consN (sPosM a) (consN (sPosM b) F)) = O ∧
      p = splitAtM i (at1 price c')) ∨
    (tag = lit 3 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let b := fieldM ins 3
      let cL := fieldM ins 4; let cR := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eConjM a b) ∧
      at2 check cL (consN (sNegM a) F) = O ∧ at2 check cR (consN (sNegM b) F) = O ∧
      p = offerM i (at1 price cL) (at1 price cR)) ∨
    (tag = lit 4 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let n := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eAllM s a) ∧
      at2 freshOkPR (pairN s n) (pairN a F) = O ∧
      at2 check c' (consN (sNegM (plugM (ePM s n) Z a)) F) = O ∧
      p = familyM i (at1 price c')) ∨
    (tag = lit 5 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eNegM a) ∧
      at2 check c' (consN (sNegM a) F) = O ∧
      p = extendM i denyOutM (at1 price c')) ∨
    (tag = lit 6 ∧
      let i := fieldM ins 1; let a := fieldM ins 2; let c' := fieldM ins 3
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eNegM a) ∧
      at2 check c' (consN (sPosM a) F) = O ∧
      p = extendM i affirmOutM (at1 price c')) ∨
    (tag = lit 7 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eAllM s a) ∧
      at2 termOkPR s t = O ∧
      at2 check c' (consN (sPosM (plugM t Z a)) F) = O ∧
      p = extendM i selectBodyM (at1 price c')) ∨
    (tag = lit 8 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM (eApM (eAbsM s a) t) ∧
      at2 check c' (consN (sPosM (plugM t Z a)) F) = O ∧
      p = aliasAtM i (at1 price c')) ∨
    (tag = lit 9 ∧
      let i := fieldM ins 1; let s := fieldM ins 2; let a := fieldM ins 3
      let t := fieldM ins 4; let c' := fieldM ins 5
      i <ₚ at1 lenPR F ∧ valAtM i F = sNegM (eApM (eAbsM s a) t) ∧
      at2 check c' (consN (sNegM (plugM t Z a)) F) = O ∧
      p = aliasAtM i (at1 price c')) ∨
    (tag = lit 10 ∧
      let i := fieldM ins 1
      i <ₚ at1 lenPR F ∧ valAtM i F = sPosM eBotM ∧ p = haltAtM i) ∨
    (tag = lit 11 ∧
      let i := fieldM ins 1; let j := fieldM ins 2; let a := fieldM ins 3
      i <ₚ at1 lenPR F ∧ j <ₚ at1 lenPR F ∧
      valAtM i F = sPosM a ∧ valAtM j F = sNegM a ∧ p = linkM i j) ∨
    (tag = lit 12 ∧
      let i := fieldM ins 1; let d := fieldM ins 2
      i <ₚ at1 lenPR F ∧ at2 Anchored.checkPR d F = O ∧
      valAtM i F = sNegM (eEqM (Aperture.PRA.F (lineEndsM d)) (G (lineEndsM d))) ∧
      p = chargeLineM (Anchored.slotsM d F) (argOneM useLineM (argSlotM i))) ∨
    (tag = lit 13 ∧
      let x := fieldM ins 1; let d := fieldM ins 2
      at2 Anchored.checkPR d F = O ∧ lineEndsM d = pairN (eSuccM x) eZeroM ∧
      p = chargeLineM (Anchored.slotsM d F) (argOneM planStopM argUnitM)) ∨
    (tag = lit 14 ∧
      let c' := fieldM ins 1
      at2 check c' F = O ∧ p = planReserveM (at1 price c'))

theorem tree_ready {x F : M} (h : at2 treeCodeOkPR x F = O) :
    Ready (at2 openPR x F) F (at1 price x) := by
  rw [open_tree h, tree_price h]
  have hx := Anchored.expand_sound h
  dsimp only at hx
  unfold Ready
  dsimp only
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h
  · obtain ⟨tag, f0, f1, k0, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0]
    exact ⟨f0, f1, tree_ok k0, rest⟩
  · obtain ⟨tag, f0, f1, k0, k1, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0, tree_price k1]
    exact ⟨f0, f1, tree_ok k0, tree_ok k1, rest⟩
  · obtain ⟨tag, f0, f1, f2, k0, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0]
    exact ⟨f0, f1, f2, tree_ok k0, rest⟩
  · obtain ⟨tag, f0, f1, k0, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0]
    exact ⟨f0, f1, tree_ok k0, rest⟩
  · obtain ⟨tag, f0, f1, k0, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0]
    exact ⟨f0, f1, tree_ok k0, rest⟩
  · obtain ⟨tag, f0, f1, f2, k0, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0]
    exact ⟨f0, f1, f2, tree_ok k0, rest⟩
  · obtain ⟨tag, f0, f1, k0, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0]
    exact ⟨f0, f1, tree_ok k0, rest⟩
  · obtain ⟨tag, f0, f1, k0, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0]
    exact ⟨f0, f1, tree_ok k0, rest⟩
  · obtain ⟨tag, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    exact rest
  · obtain ⟨tag, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    exact rest
  · obtain ⟨tag, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    exact rest
  · obtain ⟨tag, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    exact rest
  · obtain ⟨tag, k0, rest⟩ := h
    simp only [tag]
    simp [lit_eq_iff]
    rw [tree_price k0]
    exact ⟨tree_ok k0, rest⟩

end StockSponsor.PRA.Delayed
#print axioms StockSponsor.PRA.Delayed.tree_ready

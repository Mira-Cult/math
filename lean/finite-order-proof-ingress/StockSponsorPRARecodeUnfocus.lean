import StockSponsorPRARecodePlain
import StockSponsorPRADelayedInsert

/-!
**Search terms** · unfocusL unfocusR | arbitrary model insertion index | preserving exact ordered positions
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.Code (one two inc pair constant eqIf)
open Aperture.PRA
open Aperture.PRA.Finite
open Aperture.PRA.Finite.Printer (nodeN)
open StockModelSourceGrammar (Parsed)
open StockIndexedUnifiedPRArithmetic (field)
variable {M : Type} [Ops M] [Model M]

open Checker
open StockWordFields (nth)
open StockD4SourceHeight (left right)
open StockModelCutInference (seqM)
open StockModelCutInferRow (input4)
open StockIndexedSourcePRInferAllHeads (localAll)
open StockModelSourceGrammar (Slots SlotType)
open Delayed.Roster (bumped)
attribute [local instance] Classical.propDecidable
open Delayed (ins ins_eval ins_step)
open StockModelOrderedCat (size size_zero size_cons)

theorem insertSide (a x i : M) (ok : ins x i a ≠ Z) :
    i ≤ₚ count (side x) ∧
      insertM i (fm a) (side x) = side (Aperture.PRA.P (ins x i a)) := by
  revert ok
  refine spineInd (fun w j => ins w j a ≠ Z → j ≤ₚ count (side w) ∧
    insertM j (fm a) (side w) = side (Aperture.PRA.P (ins w j a))) ?_ ?_ ?_ ?_ x i
  · unfold ins count insertM updateM side mapM F G pairN tri; pra_matrix
  · intro j good
    rcases peel j with e|⟨k,rfl⟩
    · rw [e,ins_eval,condZ,predS,sideCons,insertM,updateZ,base,condS,predS]
      exact ⟨leZ _,rfl⟩
    exact False.elim ((ins_step _ _ _ good).1 rfl)
  · intro b w _
    rw [ins_eval,condZ,predS,sideCons _ (consN b w),insertM,updateZ,base,condS,predS]
    exact ⟨leZ _,rfl⟩
  · intro b w j ih good
    obtain ⟨_,child,e⟩ := ins_step _ _ _ good
    rw [tailCons] at child
    obtain ⟨low,eq⟩ := ih child
    rw [headCons,tailCons] at e
    rw [sideCons,countCons,e,predS,sideCons,insertM,updateS]
    exact ⟨leSucc low,congrArg (consN (fm b)) eq⟩

theorem unfocusL : Rule (M:=M) 6 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨ok,e⟩ := demand h.live e
  have g := insertSide _ _ _ ok
  apply (rule7 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideHead x,sideTail x]
  exact ⟨Equations.nz _,sideNz x,g.1,congrArg (fun v => pairN v _) g.2⟩

theorem unfocusR : Rule (M:=M) 7 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨ok,e⟩ := demand h.live e
  have g := insertSide _ _ _ ok
  apply (rule8 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideHead x,sideTail x]
  exact ⟨Equations.nz _,sideNz x,g.1,congrArg (pairN _) g.2⟩

#print axioms insertSide
#print axioms unfocusL
#print axioms unfocusR
end StockSponsor.PRA.Recode

import StockSponsorPRARecodePlain

/-!
**Search terms** · propositional rules | ordered two-premise comparison | implicational and additive inference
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

theorem negLeft : Rule (M:=M) 9 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  apply (rule10 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,
    sideHead x,sideTail x,fm_neg]
  exact ⟨Equations.nz _,sideNz x,rfl⟩

theorem negRight : Rule (M:=M) 10 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  apply (rule11 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,
    sideHead x,sideTail x,fm_neg]
  exact ⟨Equations.nz _,sideNz x,rfl⟩

theorem impLeft : Rule (M:=M) 11 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨y,e⟩ := demand h.live e
  obtain ⟨u,e⟩ := onlyIf h.live e
  obtain ⟨v,e⟩ := onlyIf h.live e
  apply (rule12 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),h.right (by decide) (by decide),lSide,rSide,lSide,rSide,
    e,seqAt,sideCons,
    sideHead x,sideTail x,sideHead y,sideTail y,fm_imp]
  exact ⟨Equations.nz _,Equations.nz _,sideNz x,sideNz y,congrArg side u,congrArg side v,rfl⟩

theorem impRight : Rule (M:=M) 12 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨y,e⟩ := demand h.live e
  apply (rule13 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,
    sideHead x,sideTail x,sideHead y,sideTail y,fm_imp]
  exact ⟨Equations.nz _,sideNz y,sideNz x,rfl⟩

theorem andLeftOne : Rule (M:=M) 13 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  have ok : Parsed .formula (nth p 1) := h.args.1
  apply (rule14 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,
    sideHead x,sideTail x,fm_and]
  exact ⟨typedForm _ _ ok wf,Equations.nz _,sideNz x,rfl⟩

theorem andLeftTwo : Rule (M:=M) 14 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  have ok : Parsed .formula (nth p 1) := h.args.1
  apply (rule15 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,
    sideHead x,sideTail x,fm_and]
  exact ⟨typedForm _ _ ok wf,Equations.nz _,sideNz x,rfl⟩

theorem andRight : Rule (M:=M) 15 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨y,e⟩ := demand h.live e
  obtain ⟨u,e⟩ := onlyIf h.live e
  obtain ⟨v,e⟩ := onlyIf h.live e
  apply (rule16 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),h.right (by decide) (by decide),lSide,rSide,lSide,rSide,
    e,seqAt,sideCons,
    sideHead x,sideTail x,sideHead y,sideTail y,fm_and]
  exact ⟨Equations.nz _,Equations.nz _,sideNz x,sideNz y,congrArg side u,congrArg side v,rfl⟩

theorem orLeft : Rule (M:=M) 16 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨y,e⟩ := demand h.live e
  obtain ⟨u,e⟩ := onlyIf h.live e
  obtain ⟨v,e⟩ := onlyIf h.live e
  apply (rule17 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),h.right (by decide) (by decide),lSide,rSide,lSide,rSide,
    e,seqAt,sideCons,
    sideHead x,sideTail x,sideHead y,sideTail y,fm_or]
  exact ⟨Equations.nz _,Equations.nz _,sideNz x,sideNz y,congrArg side u,congrArg side v,rfl⟩

theorem orRightOne : Rule (M:=M) 17 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  have ok : Parsed .formula (nth p 1) := h.args.1
  apply (rule18 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,
    sideHead x,sideTail x,fm_or]
  exact ⟨typedForm _ _ ok wf,Equations.nz _,sideNz x,rfl⟩

theorem orRightTwo : Rule (M:=M) 18 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  have ok : Parsed .formula (nth p 1) := h.args.1
  apply (rule19 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,
    sideHead x,sideTail x,fm_or]
  exact ⟨typedForm _ _ ok wf,Equations.nz _,sideNz x,rfl⟩

#print axioms negLeft
#print axioms negRight
#print axioms impLeft
#print axioms impRight
#print axioms andLeftOne
#print axioms andLeftTwo
#print axioms andRight
#print axioms orLeft
#print axioms orRightOne
#print axioms orRightTwo
end StockSponsor.PRA.Recode

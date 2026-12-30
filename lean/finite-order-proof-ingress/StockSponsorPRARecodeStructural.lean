import StockSponsorPRARecodePlain

/-!
**Search terms** · structural inference preservation | bottom | weakening | contraction on ordered sides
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

theorem bottom : Rule (M:=M) 1 := by
  intro p c l r h
  have src : row p c l r = seqM (consN (node0M 0) Z) Z := by
    have e := h.plain (by decide)
    rw [StockD4LeafInfer.bot_local _ _ _ _ ((StockD4SourceHeight.tag_head _ h.nz).trans h.tag)] at e
    have bot : (node0M 0:M) = lit StockD4LeafInfer.botCode := by
      rw [node0M,consN,pairN,lit_zero,addZ,addZ,triZ]; rfl
    rw [bot]; exact e
  rw [src,seqAt,sideCons,sideZ,fm_bot]
  exact (rule2 ..).mpr rfl

theorem weakenL : Rule (M:=M) 2 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  have ok : Parsed .formula (nth p 1) := h.args.1
  apply (rule3 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons]
  exact ⟨typedForm _ _ ok wf,Equations.nz _,rfl⟩

theorem weakenR : Rule (M:=M) 3 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨wf,e⟩ := onlyIf h.live e
  obtain ⟨_,e⟩ := demand h.live e
  have ok : Parsed .formula (nth p 1) := h.args.1
  apply (rule4 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons]
  exact ⟨typedForm _ _ ok wf,Equations.nz _,rfl⟩

theorem contractL : Rule (M:=M) 4 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨y,e⟩ := demand h.live e
  obtain ⟨same,e⟩ := onlyIf h.live e
  apply (rule5 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,sideHead x,sideTail x,sideHead y]
  refine ⟨Equations.nz _,sideNz x,sideNz y,congrArg fm same,?_⟩
  rw [same,← sideCons,StockPairRaw.cons_eta _ y]

theorem contractR : Rule (M:=M) 5 := by
  intro p c l r h
  plain_row h as e
  obtain ⟨_,e⟩ := demand h.live e
  obtain ⟨x,e⟩ := demand h.live e
  obtain ⟨y,e⟩ := demand h.live e
  obtain ⟨same,e⟩ := onlyIf h.live e
  apply (rule6 ..).mpr
  dsimp only
  rw [h.left (by decide) (by decide),lSide,rSide,e,seqAt,sideCons,sideHead x,sideTail x,sideHead y]
  refine ⟨Equations.nz _,sideNz x,sideNz y,congrArg fm same,?_⟩
  rw [same,← sideCons,StockPairRaw.cons_eta _ y]

#print axioms bottom
#print axioms weakenL
#print axioms weakenR
#print axioms contractL
#print axioms contractR
end StockSponsor.PRA.Recode

import StockSponsorPRADelayedExtOccurrence
import StockD4SourceRoofFactor
import StockSponsorPRAAnchoredLineMembership
import StockSponsorPRABillLaws

/-! Source-only: the genuine accepted q24 inference's own ordered negative
principal in the actual historical target frame. The formula translator
and actual guard prefix are the existing encoded original functions. -/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed.ExtRoof
open Aperture.Bridge (PR)
open Aperture.PRA
open StockModelSourceGrammar (Parsed)
open StockSponsor.Static.Occurrence (inferAt target)
open StockD4OldRootSigned (rootG FmPR)
open StockD4SourceRoofFactor (parts neg_cons)
open StockModelCutInference (seqM)
open StockModelOrderedCat (size)
open StockIndexedSourcePRInferTheory (extPR)
open StockIndexedSourcePRScope (srcField)

variable {M : Type} [Ops M] [Model M]

def selectedFormula (p c : M) : M :=
  eval (extPR (srcField (PR.proj 0) 0)) (push p (push c Fin.elim0))

theorem singletonConclusion (p c : M) :
    at2 ExtOccurrence.conclusion p c = seqM Z (consN (selectedFormula p c) Z) := by
  unfold at2 ExtOccurrence.conclusion StockIndexedSourcePRInferTheory.right
    StockIndexedSourcePRInferTheory.seqPR seqM selectedFormula
  simp only [StockSponsor.PRA.pushE,Equations.zero]

theorem originalRoof (p c b : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit 24)
    (live : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    let w := pairN p (pairN c b)
    let a := at1 FmPR (pairN (selectedFormula p c) b)
    at1 target.out.pr w =
      StockRawAppend.app (at1 rootG w) (consN (sNegM a) Z) := by
  intro w a
  have sees := (ExtOccurrence.acceptedOriginal p c b parse tag live).2
  rw [singletonConclusion] at sees
  have eq := parts w Z (consN (selectedFormula p c) Z) sees
  rw [eq,neg_cons]
  simp only [StockD4SourceRoofFactor.posList,StockD4SourceRoofFactor.negList,
    StockModelPackedMap.nil]
  rw [StockSponsor.PRA.app_nil_right]

theorem originalPort (p c b : M) (parse : Parsed .proof p)
    (tag : Aperture.PRA.head p = lit 24)
    (live : at1 inferAt.out.pr (pairN p (pairN c b)) ≠ Z) :
    let w := pairN p (pairN c b)
    let C := at1 target.out.pr w
    let i := size (at1 rootG w)
    let a := at1 FmPR (pairN (selectedFormula p c) b)
    i <ₚ size C ∧ valAtM i C = sNegM a ∧ memM (sNegM a) C = O := by
  intro w C i a
  have fi : C = StockRawAppend.app (at1 rootG w) (consN (sNegM a) Z) :=
    originalRoof p c b parse tag live
  have low : i <ₚ size C := by
    rw [fi,StockModelOrderedCat.len_app,StockModelOrderedCat.size_cons,
      StockModelOrderedCat.size_zero,addS,addZ]
    exact leR _
  have exactRead : valAtM i C = sNegM a := by
    rw [fi]
    change valAtM (size (at1 rootG w))
      (StockRawAppend.app (at1 rootG w) (consN (sNegM a) Z)) = _
    rw [← addZ (size (at1 rootG w)),StockModelOrderedCat.lookupAfter,valAtM_cons_Z]
  have present := Anchored.original_membership low
  rw [exactRead] at present
  exact ⟨low,exactRead,present⟩

#print axioms singletonConclusion
#print axioms originalRoof
#print axioms originalPort
end StockSponsor.PRA.Delayed.ExtRoof

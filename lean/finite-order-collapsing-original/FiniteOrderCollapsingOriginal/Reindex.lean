import FiniteOrderCollapsingArithmetic.ClockNativeChecker

/-! Transport an actual arbitrary-model numerical ingress to the
canonical grade/proof-pair checker. The launch is composed with the
literal ingress program, preserving the exact raw collapse syntax. -/
set_option autoImplicit false
namespace FiniteTrace.ClockNative.Raw.Checker
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Object
open Aperture.Graded.PrimitiveDescent
open DescentReview.Native (falseSeq)
open FiniteTrace.ClockNative.Raw.Source

def reindexedLaunch (entry : PR 1) : PR 1 := one DescentReview.Raw.run01 entry

theorem reindexedGraph (check entry : PR 1)
    (transfer : ∀ {M : Type} [Ops M] [Model M] (p : M),
      at1 check p=O →
      at1 (DescentReview.Q.uniformFor falseSeq) (at1 entry p)=O) :
    Derives plain [] (graphFormula check (reindexedLaunch entry)) := by
  apply complete
  intro M o m a ν ass
  simp only [graphFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro ok
  let ρ := extend (at1 entry (ν 0)) (extend (ν 1) (fun _ => Z))
  have h := sound pairedGraphDescent (M:=M) (fun _ a => False.elim a)
    ρ (by intro q h; cases h)
  simp only [graphFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val] at h
  have descent := h (transfer (ν 0) ok)
  change at2 Aperture.Graded.Wide.literal
    (at2 (sourceGraphSeatPR DescentReview.Raw.run01) (at1 entry (ν 0)) (S (ν 1)))
    (at2 (sourceGraphSeatPR DescentReview.Raw.run01) (at1 entry (ν 0)) (ν 1)) = O at descent
  change at2 Aperture.Graded.Wide.literal _ _ = O
  rw [sourceSeatAt,sourceSeatAt] at descent ⊢
  have launchAt : at1 (reindexedLaunch entry) (ν 0) =
      at1 DescentReview.Raw.run01 (at1 entry (ν 0)) := oneE ..
  rw [launchAt]
  exact descent

theorem reindexedCollapse (check entry : PR 1)
    (transfer : ∀ {M : Type} [Ops M] [Model M] (p : M),
      at1 check p=O →
      at1 (DescentReview.Q.uniformFor falseSeq) (at1 entry p)=O) :
    Derives plain [] (collapseFormula check (reindexedLaunch entry)) :=
  collapseObjectDescent _ _ (reindexedGraph check entry transfer)

#print axioms reindexedGraph
#print axioms reindexedCollapse
end FiniteTrace.ClockNative.Raw.Checker

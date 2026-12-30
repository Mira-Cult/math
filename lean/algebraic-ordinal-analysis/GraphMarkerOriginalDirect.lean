import GraphMarkerSource
import StockSponsorPRARecodeAccepted
import OriginalSeedRecoder.Transport.NativeComplete

/-! Exact original-source instantiation. This deliberately bypasses the
historical paid-order and debt machinery. The literal old Stock checker
is transferred by its previously proved 29-rule arbitrary-model ingress.
The launch is definitionally the old StockSponsor.PRA.Recode.launchPR. -/
namespace Aperture.MarkerAddress.Graph.OriginalDirect
open Aperture.PRA Aperture.PRA.Object Bridge Code
open Aperture.MarkerAddress.Graph.Source
open StockSponsorOriginalRawProof (provesPR)
open StockSponsor.PRA.Recode (inputPR nativeAccept)
open Aperture.PRA.Finite.Expr.Native (checkedMatrix pair01By readBoth)
open Aperture.Graded.PrimitiveDescent.Encoded (allGrades)

def launchPR : PR 1 := one DescentReview.Raw.run01 inputPR

theorem exactSeat {M : Type} [Ops M] [Model M] (p n : M) :
    at2 (sourceGraphSeatPR launchPR) p n = at2 DescentReview.Raw.wide01 n (at1 inputPR p) := by
  rw [sourceSeatAt,DescentReview.Raw.wide01,Aperture.PRA.composed]
  have e : at1 launchPR p = at1 DescentReview.Raw.run01 (at1 inputPR p) := oneE ..
  rw [e]

/-- The literal object graph descent from the original bare Stock checker.
No hypothesis remains: `nativeAccept` is the actual ingress theorem, not
an arbitrary supplied relation between checkers. -/
theorem originalGraphDescent : Derives plain [] (graphFormula provesPR launchPR) := by
  apply Aperture.PRA.Object.complete
  intro M o m sat ν ass
  simp only [graphFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro ok
  change at2 Aperture.Graded.Wide.literal
    (at2 (sourceGraphSeatPR launchPR) (ν 0) (S (ν 1)))
    (at2 (sourceGraphSeatPR launchPR) (ν 0) (ν 1)) = O
  let v := extend (at1 inputPR (ν 0)) (extend (ν 1) (fun _ => Z))
  have z := sound (pair01By checkedMatrix) (M:=M) (fun _ a => False.elim a) v (by intro q h; cases h)
  have h := (readBoth _ _ _ _ v).mp z (nativeAccept (ν 0) ok)
  rw [exactSeat,exactSeat]
  exact h.2

/-- Fully instantiated object-PRA descent in the rootless intrinsic
physical graph chart, with the original Stock contradiction checker. -/
theorem originalIntrinsicDescent : Derives plain [] (rootlessIntrinsicFormula provesPR launchPR) :=
  rootlessObjectDescent provesPR launchPR originalGraphDescent

#print axioms exactSeat
#print axioms originalGraphDescent
#print axioms originalIntrinsicDescent
end Aperture.MarkerAddress.Graph.OriginalDirect

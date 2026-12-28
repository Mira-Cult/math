import NativeAbortGlobalInterface
import StockSponsorPRARecodeImage

/-! Historical endpoint integration. The exact graph-seat reindexing is
also replayed separately in NativeOldSeatBridge over current shared libraries.
This file is a source-audited composition of the two historical roots;
it is not part of the bounded checker replay. -/
namespace NativeModelAbort.OriginalSource
open Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Object
open NativeLongAsk.FinitePlan.Numeric
open Aperture.Graded.PrimitiveDescent.Encoded (reverseDigits)
open StockSponsorOriginalRawProof (provesPR)
open StockSponsor.PRA.Recode (chain launchPR startCode chainSeat graphStep)

variable {M : Type} [Ops M] [Model M]

/-- No assumption of source acceptance: the same grade, width and word. -/
theorem seatExact (p n : M) :
    at2 (sourceGraphSeatPR launchPR) p n = at2 chain p n := by
  rw [sourceGraphSeat_model,chainSeat]
  have e : at1 sourceAbortGradePR (at1 launchPR p) =
      F (G (at1 launchPR p)) := by
    unfold sourceAbortGradePR at1
    rw [oneE,oneE,Equations.proj]
    rfl
  rw [e] <;> rfl

/-- The original Stock acceptance checker, not the native-checker input
alone, supplies the exact premise of the calibrated algebraic handoff. -/
theorem oldDescent :
    Derives plain [] (oldGraphDescentFormula provesPR launchPR) := by
  apply complete
  intro N o m a ν h
  simp only [oldGraphDescentFormula,Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,
    Tm.valZero,Tm.val]
  intro ok
  rw [seatExact,seatExact]
  exact graphStep (ν 0) (ν 1) ok

/-- The actual globally calibrated raw+compressed paid comparator.
The old contradiction trace uses its compressed arm. No receipt for a
visible-only quiet query is being manufactured from a private microstep. -/
theorem globalDescent :
    GlobalCalibration ∧ Derives plain []
      (abortGuardContradictionFormula
        (abortRawProgram oldAbortGuardActivePR oldAbortGuardNextPR) abortSeedCode
        provesPR launchPR sourceAbortGradePR first reverseDigits) :=
  globalCalibrationWithDescent provesPR launchPR oldDescent

#print axioms seatExact
#print axioms oldDescent
#print axioms globalDescent
end NativeModelAbort.OriginalSource

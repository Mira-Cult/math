import NativeAbortGlobalFrontThreshold
import NativeAbortOmegaNotHere
namespace NativeModelAbort
open NativeLongAsk.FinitePlan.Numeric Aperture.Bridge Aperture.Code
open Aperture.Tree Aperture.Descent
open Aperture.PRA.Object
open Aperture.Graded.PrimitiveDescent.Encoded (reverseDigits)
open Aperture.Levels.Omega (fold)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

abbrev LiteralAccepted (n : Nat) (c : PR 2) := ∃ p : Z3Source.Pf,
  Z3Source.infer (Z3Source.Ctx.empty n) p=some ⟨[],[WO (Aperture.Formula.formula c)]⟩

/-- Unconditional ordinal analysis of the actual single global paid
    comparator, including exact finite-order thresholds. Every code
    remains the original marked raw+compressed native history order
    or an exact finite restriction thereof. -/
structure GlobalCalibration : Prop where
  literalOrder : ∀ y x,test actualGlobalCode y x=1↔actualGlobalOrder.lt y x
  fixedLiteral : ∀ g d,LiteralAccepted (g+2) (fixedCombinedWide g d)
  fixedCut : ∀ g T,LiteralWideRankCut g T↔SourceRankCut (g+2) T
  gradeCut : ∀ g T,GradeSliceRankCut g T↔SourceRankCut (g+2) T
  gradeThreshold : ∀ g n,LiteralAccepted n (actualGradeCode g)↔g+3≤n
  allGradeCut : ∀ T,GlobalRankCut T↔UnionSourceRankCut T
  frontExact : ∀ m y x,test (globalFrontCode m) y x=1↔actualGlobalOrder.lt (fold m y) (fold m x)
  frontThreshold : ∀ m n,LiteralAccepted n (globalFrontCode m)↔m+3≤n
  rectangle : ∀ m w,LiteralAccepted (m+2) (rectangleCode m w)
  rectangleExact : ∀ m w y x,test (rectangleCode m w) y x=1↔actualGlobalOrder.lt (rectangleEmbed m w y) (rectangleEmbed m w x)
  noFiniteProof : ∀ n p,Z3Source.infer (Z3Source.Ctx.empty n) p≠some ⟨[],[WO (Aperture.Formula.formula actualGlobalCode)]⟩
  noOmegaProof : ∀ p,Z3Source.Support.inferOmega p≠some ⟨[],[WO (Aperture.Formula.formula actualGlobalCode)]⟩

theorem globalCalibration : GlobalCalibration :=
  ⟨actualGlobalRel,fixedCombinedWideStock,
    fun g T=>(literalWideRankCut_eq g T).trans (abortExactRankCut g T),
    gradeSliceExact,gradeThreshold,globalExact,globalFrontExact,globalFrontThreshold,
    rectangleStock,rectangleExact,globalNotHere,omegaNotHere⟩

/-- The same literal global comparator admits the weak-base
    contradiction-descent transfer, conditional only on the exact
    original object-PRA graph-descent derivation (separate from all
    unconditional calibration fields above). -/
theorem globalCalibrationWithDescent (check launch : PR 1)
    (old : Derives plain [] (oldGraphDescentFormula check launch)) :
    GlobalCalibration ∧
    Derives plain [] (abortGuardContradictionFormula
      (abortRawProgram oldAbortGuardActivePR oldAbortGuardNextPR) abortSeedCode
      check launch sourceAbortGradePR first reverseDigits) :=
  ⟨globalCalibration,nativeCalibratedFromOldGraphDescent check launch old⟩

#print axioms globalCalibration
#print axioms globalCalibrationWithDescent
end
end NativeModelAbort

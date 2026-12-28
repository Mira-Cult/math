import NativeAskMixedStrictViaAsk
import NativeGradeReadTypingAskLocal
import NativeGradeRankMonotonic
namespace NativeLongAsk.FinitePlan.Numeric
set_option maxHeartbeats 200000
noncomputable section

/-- Every finite successor grade strictly increases the actual rank
    cut of the independently typed algebraic charts, with EVERY
    legal native move included. No ordinal/rank label is an input
    to the construction; no model well-foundedness premise is
    supplied by the caller. -/
theorem actualStrictAllGrades (g : Nat) :
    ∃ T,NativeAlgebraRankCut (g+1) T∧¬NativeAlgebraRankCut g T :=
  NativeAskMixedTyping.strictAllGradeFromAsk
    (fun _ _ _ _ M=>NativeAskMixedTyping.local16 M) g

/-- The genuine intrinsic graded rank tower: monotonicity, strict
    successors, and exact calibration at every finite grade. -/
theorem actualAlgebraRankTower :
    (∀ g h T,g≤h→NativeAlgebraRankCut g T→NativeAlgebraRankCut h T) ∧
    (∀ g,∃ T,NativeAlgebraRankCut (g+1) T∧¬NativeAlgebraRankCut g T) ∧
    (∀ g T,NativeAlgebraRankCut g T↔SourceRankCut (g+2) T) ∧
    (∀ T,(∃g,NativeAlgebraRankCut g T)↔∃g,SourceRankCut (g+2) T) :=
  ⟨fun _ _ T le=>nativeGradeMonotonic le T,actualStrictAllGrades,
    exactNativeAlgebraRankCut,exactNativeAlgebraFiniteUnion⟩

#print axioms actualStrictAllGrades
#print axioms actualAlgebraRankTower
end
end NativeLongAsk.FinitePlan.Numeric

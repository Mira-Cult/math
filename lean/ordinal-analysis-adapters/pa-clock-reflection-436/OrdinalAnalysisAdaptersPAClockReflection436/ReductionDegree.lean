import OrdinalAnalysisAdaptersPAClockReflection436.ReductionUnary
import OrdinalAnalysisAdaptersPAClockReflection436.ReductionExistential
import OrdinalAnalysisAdaptersPAClockReflection436.LogicalCutDegree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
theorem rDegreeLeft (A l r:M):cutM l≤ₚcutM (logicalReduceM A l r) := by
  rw [(logicalReduceFields _ _ _).2.2.1]
  exact leTrans ((normMaxLe _ _ _).mp (leR _)).1 ((normMaxLe _ _ _).mp (leR _)).2
theorem rDegreeRight (A l r:M):cutM r≤ₚcutM (logicalReduceM A l r) := by
  rw [(logicalReduceFields _ _ _).2.2.1]
  exact leTrans ((normMaxLe _ _ _).mp (leR _)).2 ((normMaxLe _ _ _).mp (leR _)).2
theorem rPaddedDegree (i A l child:M):cutM (atPad i A l child)=cutM l := by
  rw [padInvertedExact,(padNodeFields _ _).2.2.1,(logicalInvertFields _ _ _).2.2.1]
theorem rUnaryChildDegree (i A l r child j:M)(h:cutM child≤ₚcutM r):
    cutM (rUnaryChild i A l child j)≤ₚcutM (logicalReduceM A l r) := by
  rw [rUnaryChildExact]
  by_cases z:j=Z
  · rw [ite_eq_left z,rPaddedDegree];exact rDegreeLeft _ _ _
  · rw [ite_eq_right z];exact reduceDegreeCommute _ _ _ _ h
theorem rResourceDegree (i A l r child:M)(h:cutM child≤ₚcutM r):
    cutM (rResourceChild i A l child)≤ₚcutM (logicalReduceM A l r) := by
  rw [rResourceExact,(logicalCutFields _ _ _).2.2.1,rPaddedDegree,cutRankResource _ _ (leR _)]
  exact (normMaxLe _ _ _).mpr
    ⟨leZ _,(normMaxLe _ _ _).mpr ⟨rDegreeLeft _ _ _,reduceDegreeCommute _ _ _ _ h⟩⟩
theorem rMatrixDegree (A l r child:M)(h:cutM child≤ₚcutM r):
    cutM (rMatrixChild A l child)≤ₚcutM (logicalReduceM A l r) := by
  rw [rMatrixExact,(padNodeFields _ _).2.2.1]
  exact reduceDegreeCommute _ _ _ _ h
#print axioms rUnaryChildDegree
#print axioms rResourceDegree
#print axioms rMatrixDegree
end PALogic.Spec.PA.Signed.Preproof

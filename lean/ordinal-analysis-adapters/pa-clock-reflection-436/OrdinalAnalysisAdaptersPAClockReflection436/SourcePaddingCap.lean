import OrdinalAnalysisAdaptersPAClockReflection436.SmallRankPadding
import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapConstructors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.SmallPadding
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Actual common-rank padding is either the original child or a
literal Acc with index zero. Neither introduces a hidden resource. -/
theorem padCap (leaf cap:PR 1)(p m n u v N:M)(h:properCore leaf (padM p m n u v))
    (hc:coreCap cap p≤ₚN):coreCap cap (padM p m n u v)≤ₚN:=by
  rw [padExact] at h ⊢
  by_cases eq:m=u
  · rw [ite_eq_left eq] at h ⊢
    by_cases e:n=v
    · rwa [ite_eq_left e]
    · rw [ite_eq_right e] at h ⊢
      exact capLogicalAcc cap leaf _ _ _ _ h (by rw [predZ];exact leZ _) hc
  · rw [ite_eq_right eq] at h ⊢
    exact capLogicalAcc cap leaf _ _ _ _ h (by rw [predZ];exact leZ _) hc
#print axioms padCap
end PALogic.Spec.PA.Signed.Preproof.SmallPadding

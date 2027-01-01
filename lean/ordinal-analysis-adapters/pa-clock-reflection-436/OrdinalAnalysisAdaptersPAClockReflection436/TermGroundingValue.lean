import OrdinalAnalysisAdaptersPAClockReflection436.TermGroundingTruth
import OrdinalAnalysisAdaptersPAModel436.TermGroundingRange
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
theorem termGroundValue (t e:M)(ht:at1 termHeightPR t≠Z):∀ k:M,at2 termEvalPR (termGroundRange k t e) e=at2 termEvalPR t e:=by
  apply Aperture.PRA.Model.induction (fun k:M=>at2 termEvalPR (termGroundRange k t e) e=at2 termEvalPR t e) (by pra_matrix)
  · rw [termGroundZero]
  · intro k ih;rw [termGroundSucc,termEvalGroundStep _ _ _ (termGroundValid t e ht k),ih]

#print axioms termGroundValue
end PALogic.Spec.PA.NumericSyntax.Model

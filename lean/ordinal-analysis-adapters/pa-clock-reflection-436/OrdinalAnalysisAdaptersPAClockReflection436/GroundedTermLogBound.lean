import OrdinalAnalysisAdaptersPAClockReflection436.TermEvalLogBound
import OrdinalAnalysisAdaptersPAClockReflection436.TermGroundingValue
import OrdinalAnalysisAdaptersPAClockReflection436.ClosedTermValue
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.NumericSyntax.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Signed.Preproof (power3)
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
/-- Exact grounded value, independently of its evaluation environment.
The exponent uses the original raw term code, not the potentially
much larger code of the grounded term. -/
theorem originalGroundedTermValue (t e e':M)(ht:at1 termHeightPR t≠Z):
    at2 termEvalPR (groundTerm t e) e'=at2 termEvalPR t e:=by
  have valid:at1 termHeightPR (groundTerm t e)≠Z:=termGroundValid t e ht (S t)
  rw [termEvalClosed _ e' e valid (fun i=>groundTermClosed t e i ht)]
  exact termGroundValue t e ht (S t)

theorem groundedCanonicalTermCodeLogBound (t D e e' x:M)(h:VTerm t)(hb:t≤ₚD)
    (env:∀i:M,at2 wordGetDPR i e≤ₚpower3 x):
    at2 termEvalPR (groundTerm (G t) e) e'≤ₚpower3 (timesM (S D) (S x)):=by
  rw [originalGroundedTermValue _ _ _ ((vTermIff t).mp h).2]
  exact canonicalTermCodeLogBound t D e x h hb env
#print axioms originalGroundedTermValue
#print axioms groundedCanonicalTermCodeLogBound
end PALogic.Spec.PA.NumericSyntax.Model

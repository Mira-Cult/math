import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinDecoratedParameter
import FiniteOrderAnalysis.HenkinClockDigits
import FiniteOrderAnalysis.TaggedPresentations
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDecoratedWords
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

def fixedPolicy (g d : Nat) (bound : g+2≤B.level) : DigitPolicy B where
  accepted:=fun w=>one (Aperture.Graded.Code.legalCode g d) w=S 0
  acceptedVisible:=fun hr t=>same (Term.one _ t) (Term.fixed hr (S 0))
  before:=below (Aperture.Graded.Code.program g d)
  wf:=by
    let p:=FiniteOrderAnalysis.TaggedPresentations.fixedPresent g d B.level bound
    have h : ∃ q : Pf,infer (Ctx.empty B.level) q=some ⟨[],[WO (formula (Aperture.Graded.Code.program g d))]⟩ :=
      ⟨p.proof,p.checked⟩
    exact terminatesNoBad _ ((iffStock _ B.enough).mp h B.table)
  childLower:=HenkinClockDigits.childLower g d

noncomputable def fixedParameter (g d : Nat) (bound : g+2≤B.level) :=
  History.parameter (Classical.choice (membershipExists (B:=B))) (Classical.choice (digitExists (B:=B))) (fixedPolicy g d bound)

#print axioms fixedPolicy
#print axioms fixedParameter
end
end FiniteOrderAnalysis.HenkinDecoratedWords


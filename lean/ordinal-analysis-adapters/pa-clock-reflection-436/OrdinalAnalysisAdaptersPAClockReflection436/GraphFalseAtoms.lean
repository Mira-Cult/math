import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseGround
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityProofLeaf
import OrdinalAnalysisAdaptersPAClockReflection436.ClosedTermValue
import OrdinalAnalysisAdaptersPAClockReflection436.TermGroundingValue
import OrdinalAnalysisAdaptersPAModel436.GroundAtomExact
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem fixedTermHeight (t:Term):at1 termHeightPR (lit (termCode t):M)≠Z := by
  have h:=evalStandard (M:=M) termHeightPR (fun _=>termCode t)
  have e:(fun _:Fin 1=>(lit (termCode t):M))=push (lit (termCode t)) Fin.elim0:=by funext i;exact Fin.cases rfl (fun j=>j.elim0) i
  rw [e] at h
  change at1 termHeightPR (lit (termCode t))=lit (unary termHeightPR (termCode t)) at h
  rw [termHeightExact] at h
  rw [h]
  intro hz
  have z:=litInjective _ 0 hz
  cases t <;> simp [termHeight] at z
theorem valGroundTerm (t:Term)(e e':M):
    at2 termEvalPR (groundTerm (lit (termCode t)) e) e'=val t e := by
  have h:=fixedTermHeight (M:=M) t
  have valid:at1 termHeightPR (groundTerm (lit (termCode t)) e)≠Z:=termGroundValid _ _ h _
  have closed:∀ i:M,at2 varPR (groundTerm (lit (termCode t)) e) i=Z:=fun i=>groundTermClosed _ _ _ h
  rw [termEvalClosed _ _ e valid closed]
  have same:=termGroundValue (lit (termCode t)) e h (S (lit (termCode t)))
  rw [same]
  unfold val termPR at1;rw [twoE,constE,Equations.proj];rfl
theorem fixedEq (t u:Term):(lit (formCode (.eq t u)):M)=eqN (lit (termCode t)) (lit (termCode u)):=by rw [formCode,literalPair,literalPair]
theorem fixedLt (t u:Term):(lit (formCode (.lt t u)):M)=ltN (lit (termCode t)) (lit (termCode u)):=by rw [formCode,literalPair,literalPair]
theorem atomGroundEq (t u:Term)(e e':M):
    Identity.atomTruth (groundCode (.eq t u) e) e'↔val t e=val u e := by
  unfold groundCode
  rw [fixedEq,groundEq _ _ _ (fixedTermHeight _) (fixedTermHeight _)]
  unfold eqN
  change Identity.atomTruth (pairN Z (pairN (groundTerm (lit (termCode t)) e) (groundTerm (lit (termCode u)) e))) e'↔_
  rw [Identity.atomEqExact,valGroundTerm,valGroundTerm]
theorem atomGroundLt (t u:Term)(e e':M):
    Identity.atomTruth (groundCode (.lt t u) e) e'↔val t e<ₚval u e := by
  unfold groundCode
  rw [fixedLt,groundLt _ _ _ (fixedTermHeight _) (fixedTermHeight _)]
  unfold ltN
  change Identity.atomTruth (pairN O (pairN (groundTerm (lit (termCode t)) e) (groundTerm (lit (termCode u)) e))) e'↔_
  rw [Identity.atomLtExact,valGroundTerm,valGroundTerm]
#print axioms atomGroundEq
#print axioms atomGroundLt
end PALogic.Spec.PA.Signed.FalsePlan

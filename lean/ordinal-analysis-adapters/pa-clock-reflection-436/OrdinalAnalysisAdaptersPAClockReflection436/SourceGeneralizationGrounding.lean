import OrdinalAnalysisAdaptersPAModel436.SourceGroundingConnectives
import OrdinalAnalysisAdaptersPAClockReflection436.DynamicEnvironmentPRA
import OrdinalAnalysisAdaptersPAClockReflection436.SourceMPGenInversion
import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck.Model PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- Original generalization node's actual grounded universal, actual
child receipt, and exact grounded premise for every numerical reply. -/
theorem acceptedGenGrounded (d f e i:M)(h:VProof d f)
    (tag:Aperture.PRA.Packed.F (Aperture.PRA.Packed.G d)=lit 1):
    let x:=sourceField 0 d
    let q:=sourceField 1 d
    let c:=sourceChild 2 d
    VForm q∧VProof c q∧Aperture.PRA.Packed.F d=S (Aperture.PRA.Packed.F c)∧
      Aperture.PRA.Packed.G c<ₚAperture.PRA.Packed.G d∧
      ground (Aperture.PRA.Packed.G f) e=rawAll x (groundExcept (Aperture.PRA.Packed.G q) e x)∧
      instRaw x (groundExcept (Aperture.PRA.Packed.G q) e x) i=
        ground (Aperture.PRA.Packed.G q) (setDyn x i e) := by
  dsimp only
  obtain ⟨qv,fe,cv,hr,lt⟩:=acceptedGenMachine d f h tag
  have qh:=((vFormIff _).mp qv).2
  refine ⟨qv,cv,hr,lt,?_,?_⟩
  · rw [fe]
    exact groundAll _ _ _ qh
  · exact groundUpdate _ e _ _ i qh (setDynExactPRA _ _ _)

#print axioms acceptedGenGrounded
end PALogic.Spec.PA.Signed

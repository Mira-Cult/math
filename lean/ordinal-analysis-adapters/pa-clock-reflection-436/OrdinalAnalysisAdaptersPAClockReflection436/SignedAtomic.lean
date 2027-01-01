import OrdinalAnalysisAdaptersPAClockReflection436.SignedPrincipal
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace PALogic.Spec.PA.Signed
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
theorem principalNegLiteral (a i:M)(h3:F a≠lit 3)(h4:F a≠lit 4)(h5:F a≠lit 5):principalM (rawNeg a) i=Z:=by
  unfold principalM principalPR at2
  let v:=push (rawNeg a) (push i Fin.elim0)
  change eval _ v=Z
  have sg:eval (one first (.proj 0)) v=O:=by rw [oneE,Equations.proj,fE];exact fstPair _ _
  have le:eval (one first (.proj 0)) v<ₚeval (constant 2) v:=by rw [sg,constE];exact leR _
  rw [ltIfYes _ _ _ _ _ le]
  simp only [eqIfE',oneE,Equations.proj,fE,gE,constE,Equations.zero]
  have v0:v 0=rawNeg a:=rfl
  simp only [v0,rawNeg,sndPair,h3,h4,h5,ite_false]

#print axioms principalNegLiteral
end PALogic.Spec.PA.Signed

import PRAL2Bridge.PRProjectionRoster
import PRAL2Bridge.PRGraphValueCheck

/-! Projected equality-value checks for arbitrary PR functions, not
just Boolean predicates. All coordinates are explicit and the source
formula uses the actual PR graph at its selected output. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.PRA
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def projectedValueCheck {n k:Nat}(p:PR k)(idx:Fin k→Fin n)(out:Fin n):ProjectedCheck n:=
  projected (graphValueCheck p) (Fin.cases out idx)

theorem projectedValueCheckIff {n k:Nat}{M:Type}[Ops M][Model M]
    (p:PR k)(idx:Fin k→Fin n)(out:Fin n)(xs:Fin n→M):
    (projectedValueCheck p idx out).value xs=O↔eval p (fun i=>xs (idx i))=xs out:=by
  unfold projectedValueCheck ProjectedCheck.value projected
  exact graphValueCheckIff p _

theorem projectedValueCheckRead {n k:Nat}(p:PR k)(idx:Fin k→Fin n)(out:Fin n)(ts:Fin n→Term):
    D T Γ ((projectedValueCheck p idx out).formula ts)↔D T Γ (graph p (fun i=>ts (idx i)) (ts out)):=by
  unfold projectedValueCheck ProjectedCheck.formula projected
  have eq:(fun i=>ts (Fin.cases out idx i))=Fin.cases (ts out) (fun i=>ts (idx i)):=by
    funext i;exact Fin.cases rfl (fun _=>rfl) i
  rw [eq]
  exact (graphValueCheckRead p _ _).symm

#print axioms projectedValueCheckIff
#print axioms projectedValueCheckRead
end L2Logic.ACA0.Context

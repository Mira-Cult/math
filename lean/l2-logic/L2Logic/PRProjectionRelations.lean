import L2Logic.RelationMembership

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def projectPR {n k:Nat}(p:PR k)(idx:Fin k→Fin n):PR n:=.comp p (fun i=>.proj (idx i))

theorem projectGraphRead {n k:Nat}(p:PR k)(idx:Fin k→Fin n)(ts:Fin n→Term)(out:Term):
    D T Γ (graph (projectPR p idx) ts out)↔D T Γ (graph p (fun i=>ts (idx i)) out):=by
  unfold projectPR
  apply graphCompValues
  intro i
  exact eqRefl _

theorem projectCheckRead {n k:Nat}(p:PR k)(idx:Fin k→Fin n)(ts:Fin n→Term):
    D T Γ ((Relation.check (projectPR p idx)).compile ts)↔D T Γ (graph p (fun i=>ts (idx i)) (.num 1)):=
  projectGraphRead p idx ts _

theorem projectMemRead {n:Nat}(X:Nat)(idx:Fin n)(ts:Fin n→Term):
    D T Γ ((Relation.mem X (.proj idx)).compile ts)↔D T Γ (.mem (ts idx) X):=
  memCompileValue (.proj idx) ts X (ts idx) (eqRefl _)

#print axioms projectCheckRead
#print axioms projectMemRead
end L2Logic.ACA0.Context

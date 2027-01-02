import OrdinalAnalysisAdaptersAggregate436.EquationalWellOrderPower
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk TypeDenotation OrderFormation OrderPotential OrderGradedTyping

def parameterContext (m:Nat):List Ty:=primitiveContext++List.replicate m I
def parameterSub (i:Nat):Ty:=if i<6 then primitive i else param (i-6)

theorem parameterRealizes (m:Nat):Realizes rootEnv (parameterContext m) parameterSub:=by
  intro i A h
  by_cases hi:i<6
  · have h' : primitiveContext[i]?=some A:=by
      rw [parameterContext,List.getElem?_append_left (show i<primitiveContext.length from hi)] at h
      exact h
    simpa [parameterSub,hi] using primitiveRealizes i A h'
  · have h' : (List.replicate m I)[i-6]?=some A:=by
      rw [parameterContext,List.getElem?_append_right (show primitiveContext.length≤i from Nat.le_of_not_gt hi)] at h
      exact h
    have eq:A=I:=by
      simp only [List.getElem?_replicate] at h'
      split at h'
      · exact (Option.some.inj h').symm
      · contradiction
    subst A
    exact ⟨ground,baseDenote,by rw [parameterSub,ite_eq_right hi];exact .param _⟩

theorem pureOpenGenerated {g m:Nat}{t:Term}(h:GTyped g [.star] (parameterContext m) t I)(hp:Pure t):
    Generated ((erase t).sub parameterSub):=by
  have hc:ContextOK g [.star]:=by
    intro i k hi
    cases i with
    | zero=>simp at hi;subst k;exact allowedStar _
    | succ i=>simp at hi
  exact fundamental h hp hc rootEnv rfl parameterSub (parameterRealizes m) ground baseDenote

theorem pureOpenPositionWF {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}(base:BaseOrders P R)
    {g m:Nat}{t:Term}(h:GTyped g [.star] (parameterContext m) t I)(hp:Pure t):
    Good P R ((erase t).sub parameterSub):=
  generatedGood base (pureOpenGenerated h hp)

#print axioms pureOpenGenerated
#print axioms pureOpenPositionWF
end NativeLongAsk.EquationalOrders

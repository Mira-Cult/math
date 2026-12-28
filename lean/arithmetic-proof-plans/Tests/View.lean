import ArithmeticProofPlans.View

namespace ProofPlans.Tests.View
open ProofPlans.Source Z3Source

def ambientA : Fm := .eqN (.var 0) (.var 0)
def ambientGoal : Goal := ⟨[1,0],⟨[ambientA],[.all .nat ambientA]⟩⟩
def original : Checked ambientGoal :=
  ⟨.allR .nat ambientA ⟨[ambientA],[]⟩
      (.wkL (.eqN (.var 1) (.var 1)) (.eqRefl .nat (.num (.var 0)))), by decide⟩
def view : View original := (inspect original).get (by decide)
theorem eigenGoal : view.plan.obligations =
  [⟨[2,0],⟨[.eqN (.var 1) (.var 1)],[ambientA]⟩⟩] := by decide

theorem originalExact : (Plan.assemble Checked view.plan view.supplied).val = original.val := view.same

#print axioms eigenGoal
#print axioms originalExact
end ProofPlans.Tests.View

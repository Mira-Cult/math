import ProofPlans.Shared
import ArithmeticProofPlans.Source

namespace ProofPlans.Tests.Shared
open ProofPlans.Source Z3Source

def A : Fm := .all .nat (.ex .nat (.eqN (.var 0) (.var 1)))
def oneGoal : Goal := ⟨Ctx.z2,⟨[],[A]⟩⟩
def leafScript : Script :=
  .unary .allR (.unary (.exR (.num (.var 0)))
    (.close (.eqRefl .nat (.num (.var 0)))))
def leafPlan : Plan Checked oneGoal := (elaborate oneGoal leafScript).get (by decide)
def leaf : Checked oneGoal := Plan.assemble Checked leafPlan PUnit.unit

-- Nontrivial repeated four-branch argument. The repeated obligation is an
-- actual quantified numerical witness proof, not an atom or unit placeholder.
def bigGoal : Goal := ⟨Ctx.z2,⟨[],[.and (.and A A) (.and A A)]⟩⟩
def bigScript : Script := .binary .andR (.binary .andR .hole .hole) (.binary .andR .hole .hole)
def bigPlan : Plan Checked bigGoal := (elaborate bigGoal bigScript).get (by decide)
theorem fourHoles : bigPlan.obligations = [oneGoal,oneGoal,oneGoal,oneGoal] := by decide
theorem oneShared : bigPlan.namedObligations = [(0,oneGoal)] := by decide

def old : Checked bigGoal :=
  Plan.assemble Checked bigPlan (leaf,leaf,leaf,leaf,PUnit.unit)
def shared : Checked bigGoal :=
  Plan.assembleShared Checked bigPlan (leaf,PUnit.unit)

theorem exactOriginal : shared.val = old.val := by decide
theorem exactOccurrences :
    shared.val = .andR (.andR leaf.val leaf.val) (.andR leaf.val leaf.val) := by decide
theorem accepted : infer bigGoal.ctx shared.val = some bigGoal.seq := shared.property

-- Same printed closed equality under two distinct binder contexts is not
-- a duplicate, even though the very same raw eqRefl proof can check at each.
def B : Fm := .eqN .zero .zero
def scopeGoal : Goal := ⟨Ctx.z2,⟨[],[.and B (.all .nat B)]⟩⟩
def scopePlan : Plan Checked scopeGoal :=
  (elaborate scopeGoal (.binary .andR .hole (.unary .allR .hole))).get (by decide)
def low : Goal := ⟨[0,0],⟨[],[B]⟩⟩
def entered : Goal := ⟨[1,0],⟨[],[B]⟩⟩
def lowerGrade : Goal := ⟨[0],⟨[],[B]⟩⟩
theorem scopeDistinct : scopePlan.namedObligations = [(0,low),(1,entered)] := by decide
theorem gradeDistinct : unique [low,entered,low,lowerGrade,entered] = [low,entered,lowerGrade] := by decide
def scopeProof : Checked scopeGoal := Plan.assembleShared Checked scopePlan
  (⟨.eqRefl .nat (.num .zero), by decide⟩,
    ⟨.eqRefl .nat (.num .zero), by decide⟩, PUnit.unit)
theorem scopeAccepted : infer scopeGoal.ctx scopeProof.val = some scopeGoal.seq := scopeProof.property

#print axioms fourHoles
#print axioms oneShared
#print axioms exactOriginal
#print axioms exactOccurrences
#print axioms accepted
#print axioms scopeDistinct
#print axioms gradeDistinct
#print axioms scopeAccepted
end ProofPlans.Tests.Shared

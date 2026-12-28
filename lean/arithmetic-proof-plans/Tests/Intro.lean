import ArithmeticProofPlans.Intro
namespace ProofPlans.Tests.Intro
open ProofPlans.Source Z3Source

def A : Fm := .eqN (.var 0) (.var 0)
def target : Goal := ⟨Ctx.z2,⟨[],[.all .nat (.imp A (.and A A))]⟩⟩
def generated : Plan Checked target := introPlan 5 target
example : generated.obligations = [] := by decide
def actual : Checked target := Plan.assemble Checked generated PUnit.unit
example : actual.val = .allR .nat (.imp A (.and A A)) ⟨[],[]⟩
    (.impR (.andR (.id A) (.id A))) := by decide

-- The existential witness remains a genuine mathematical choice.
def needWitness : Goal := ⟨Ctx.z2,⟨[],[.all .nat (.ex .nat (.eqN (.var 0) (.var 1)))]⟩⟩
def residual : Plan Checked needWitness := introPlan 5 needWitness
example : residual.obligations =
  [⟨[1,0],⟨[],[.ex .nat (.eqN (.var 0) (.var 1))]⟩⟩] := by decide
def material : Checked needWitness := Plan.assemble Checked residual
  (⟨.exR .nat (.eqN (.var 0) (.var 1)) (.num (.var 0)) (.eqRefl .nat (.num (.var 0))), by decide⟩, PUnit.unit)

-- Exact eigenvariable capture control. The ambient antecedent at index 0
-- becomes index 1 under allR; it cannot be mistaken for the new variable.
def ambient : Goal := ⟨[1,0],⟨[A],[.all .nat A]⟩⟩
def ambientPlan : Plan Checked ambient := introPlan 5 ambient
example : ambientPlan.obligations =
  [⟨[2,0],⟨[.eqN (.var 1) (.var 1)],[A]⟩⟩] := by decide
def ambientActual : Checked ambient :=
  Plan.assemble Checked ambientPlan (⟨.wkL (.eqN (.var 1) (.var 1))
    (.eqRefl .nat (.num (.var 0))), by decide⟩, PUnit.unit)
def blockedGrade : Goal := ⟨Ctx.z1,⟨[],[.all .real .bot]⟩⟩
example : (introPlan 5 blockedGrade).obligations = [blockedGrade] := by decide
def disjunction : Goal := ⟨Ctx.z2,⟨[],[.or .bot (.neg .bot)]⟩⟩
example : (introPlan 5 disjunction).obligations = [disjunction] := by decide
example : (introPlan 0 target).obligations = [target] := by decide

#print axioms actual
#print axioms material
#print axioms ambientActual
end ProofPlans.Tests.Intro

import ArithmeticProofPlans.Authoring

namespace ProofPlans.Tests.Authoring
open Z3Source ProofPlans.Source

def formula : Fm := .all .nat (.ex .nat (.eqN (.var 0) (.var 1)))
def goal : Goal := ⟨Ctx.z2,⟨[],[.and formula formula]⟩⟩
def subGoal : Goal := ⟨Ctx.z2,⟨[],[formula]⟩⟩

-- Copyable authoring path: write rule recipe, inspect generated full goals,
-- name each proof, and finish with an exact checked dependent tuple.
def script : MacroScript :=
  .binary (.primitive .andR) .hole .hole
def authored : SharedPlan goal := (deriveShared goal script).get (by decide)
example : authored.named = [(0,subGoal)] := by decide
#eval authored.named.map (fun (i,g) => (i,g.ctx,g.seq.ant.length,g.seq.suc.length))

def witnessScript : MacroScript :=
  chain [.allR,.exR (.num (.var 0))] (.close (.primitive (.eqRefl .nat (.num (.var 0)))))
def namedWitnessPlan : SharedPlan subGoal :=
  (deriveShared subGoal witnessScript).get (by decide)
def witness : Checked subGoal := namedWitnessPlan.fill PUnit.unit
def material : Checked goal := authored.fill (witness,PUnit.unit)

def original : Pf :=
  let p := Pf.allR .nat (.ex .nat (.eqN (.var 0) (.var 1))) ⟨[],[]⟩
    (.exR .nat (.eqN (.var 0) (.var 1)) (.num (.var 0)) (.eqRefl .nat (.num (.var 0))))
  .andR p p
theorem materialExact : material.val = original := by decide

-- Refactor an actual existing proof at two selected paths; both become the
-- same full goal, but the literal original two occurrences remain.
def extracted : MacroScript := (abstractRecipe 10 [[0],[1]] original).get (by decide)
def oldPlan : SharedPlan goal := (deriveShared goal extracted).get (by decide)
example : oldPlan.plan.obligations = [subGoal,subGoal] := by decide
example : oldPlan.named = [(0,subGoal)] := by decide
def restored : Checked goal := oldPlan.fill (witness,PUnit.unit)
theorem restoredExact : restored.val = original := by decide

example : (abstractRecipe 10 [[0],[0]] original).isNone = true := by decide
example : (abstractRecipe 10 [[2]] original).isNone = true := by decide
example : (abstractRecipe 10 [[],[0]] original).isNone = true := by decide

def introGoal : Goal := ⟨Ctx.z2,⟨[],[.all .nat (.imp (.eqN (.var 0) (.var 0)) (.eqN (.var 0) (.var 0)))]⟩⟩
def generated := introShared 4 introGoal
example : generated.named = [] := by decide
def introProof : Checked introGoal := generated.fill PUnit.unit
theorem acceptedOriginal : infer goal.ctx restored.val = some goal.seq := restored.property

#print axioms materialExact
#print axioms restoredExact
#print axioms introProof
#print axioms acceptedOriginal
end ProofPlans.Tests.Authoring

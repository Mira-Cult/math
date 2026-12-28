import PRALogic.ProofAutomation
import PRALogic.ProofReflection
import PRALogic.ProofInference
import PRALogic.ProofObservation
import PRALogic.RowRoster
import PRALogic.ModelAutomation
import PRALogic.ModelAutomation.RecordProgram
import PRALogic.ModelAutomation.ProtocolPlan

/-! Optional aggregate entry point for verified PRA proof automation.
Import this module explicitly; the default PRALogic root is unchanged. -/


namespace PRALogic.Automation
open Aperture.PRA.Object Aperture.PRA.Object.Automation
open PRALogic.ModelAutomation
open Lean Elab Tactic Meta

/-- Generate exactly the recipe's object sequents, then discharge only
those immediately proved by an existing proof, reflexivity or the
bounded propositional checker. Other obligations remain visible. -/
elab "pra_recipe_auto " r:term : tactic => do
  evalTactic (← `(tactic| pra_recipe $r))
  evalTactic (← `(tactic| all_goals first | assumption | exact Derives.refl _ | pra_prop | skip))

/-- Generate the two local model clauses and monitor clauses; discharge
only conclusions that follow immediately by assumption or reflexivity
after introduction. Arithmetic goals remain unchanged on a failed try. -/
elab "protocol_auto " p:term : tactic => do
  evalTactic (← `(tactic| protocol_plan $p))
  evalTactic (← `(tactic| all_goals first
    | (unfold ProtocolPlan.MonitorLaw; intro U _ _ i x c q v; first | exact q | exact v | rfl)
    | (intros; assumption) | (intros; rfl) | skip))

/-- Print the exact remaining mathematical goals. This tactic does not
change the proof state. -/
elab "report_obligations" : tactic => do
  let gs ← getGoals
  logInfo m!"Remaining obligations: {gs.length}"
  for g in gs do
    g.withContext do
      logInfo m!"{← whnf (← g.getType)}"

/-- Check a generated-goal count in a regression or a local proof. -/
elab "expect_obligations " n:num : tactic => do
  let gs ← getGoals
  unless gs.length == n.getNat do
    throwError "Expected {n.getNat} remaining obligations, found {gs.length}"

end PRALogic.Automation

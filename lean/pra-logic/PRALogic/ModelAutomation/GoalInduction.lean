import PRALogic.Model

/-! Goal-driven front end for the original QF model induction. The predicate
is elaborated once from the goal. The existing verified `pra_matrix` tactic
constructs its admissibility proof; only zero and successor obligations
remain. Reverting an index includes its dependent local hypotheses. -/
namespace PRALogic.ModelAutomation

macro "model_induction_goal" : tactic =>
  `(tactic| (apply Aperture.PRA.Model.induction
             case h => pra_matrix))

macro "model_induction_goal" x:ident : tactic =>
  `(tactic| (revert $x
             apply Aperture.PRA.Model.induction
             case h => pra_matrix))

macro "model_induction_goal" x:ident " matrix_unfold " ds:ident+ : tactic =>
  `(tactic| (revert $x
             apply Aperture.PRA.Model.induction
             case h => unfold $ds*; pra_matrix))

macro "model_induction_goal" x:ident " model_base " b:term : tactic =>
  `(tactic| (revert $x
             apply Aperture.PRA.Model.induction
             case h => pra_matrix
             case base => exact $b))

macro "model_induction_goal" x:ident " matrix_unfold " ds:ident+ " model_base " b:term : tactic =>
  `(tactic| (revert $x
             apply Aperture.PRA.Model.induction
             case h => unfold $ds*; pra_matrix
             case base => exact $b))

end PRALogic.ModelAutomation

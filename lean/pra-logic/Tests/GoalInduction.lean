import PRALogic.ModelAutomation.GoalInduction
import PRALogic.ModelArithmetic
namespace PRALogic.ModelAutomation.GoalInductionTest
open Aperture.PRA
variable {M : Type} [Ops M] [Model M]
-- Exactly old arbitrary-model addition theorem shape, no original addAssoc.
theorem assoc (x y z : M) : x ⊕ₚ y ⊕ₚ z = x ⊕ₚ (y ⊕ₚ z) := by
  model_induction_goal z
  · rw [addZ,addZ]
  · intro i ih
    rw [addS,ih,addS,addS]
-- The local hypothesis depends on x; it becomes part of the QF predicate.
theorem positive (x : M) (h : x ≠ Z) : S (P x) = x := by
  model_induction_goal x
  · intro h; exact False.elim (h rfl)
  · intro i _ _
    rw [predS]
-- A premise that really is not admitted must fail, not create an axiom.
example (R : M → Prop) (_b : R Z) (_s : ∀ i, R i → R (S i)) : True := by
  fail_if_success
    have impossible : ∀ i, R i := by
      model_induction_goal
      · exact _b
      · exact _s
  trivial
#print axioms assoc
#print axioms positive
end PRALogic.ModelAutomation.GoalInductionTest

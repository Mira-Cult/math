import L2LogicMathlib436.ModelOpening
import L2Logic.RelationScope

set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic.L2

theorem modelBody_numClosed (R S : Nat) : (modelBody R S).freeNumVars=[] :=
  Relation.closedNumerical

theorem omegaUnclosed_numClosed : omegaUnclosed.freeNumVars=[] := modelBody_numClosed _ _

/-- The universal-closing operation in omegaSentence introduces no
extra binders: its actual compiled body has no free numeric variables. -/
theorem omegaSentence_eq : omegaSentence=omegaUnclosed := by
  simp [omegaSentence,closeNumbers,omegaUnclosed_numClosed]

#print axioms modelBody_numClosed
#print axioms omegaSentence_eq
end L2Logic.Arithmetized

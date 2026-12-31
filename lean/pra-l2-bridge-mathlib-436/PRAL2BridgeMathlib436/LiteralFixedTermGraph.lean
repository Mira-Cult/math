import PRAL2BridgeMathlib436.LiteralTermInterpreterObject
import L2Logic.AlphaEnvironment

/-! Literal object-graph evaluation of any fixed PA term under a supplied
coded numerical assignment. The assignment may contain nonstandard
numbers; correctness follows from the actual evaluator equations. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 300000
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

attribute [local irreducible] fixedEval
abbrev fixedTermEval := @fixedEval
attribute [local irreducible] graph

theorem fixedTermEvalGraph {m : Nat} (a : PR m) (t : PALogic.Spec.PA.Term) (ts : Fin m→Term)
    (ρ : Nat→PALogic.Spec.PA.Term) (lookup : ∀ x∈t.vars,D T Γ (graph (lookupPR a (constant x)) ts (ρ x))) :
    D T Γ (graph (fixedTermEval a t) ts (renameTerm ρ t)) :=
  (graphFromModelEquality (fixedEval a t) (termInterpreter a t)
    (fun _ _ _ xs=>fixedEvalInterpreter a t xs) ts (renameTerm ρ t)).mpr
      (interpreterGraph a t ts ρ lookup)

#print axioms fixedTermEvalGraph
end L2Logic.CodedOmega.Literal.L2Transfer

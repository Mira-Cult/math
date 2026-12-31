import PRAL2BridgeMathlib436.LiteralTermInterpreterModel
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
theorem graphAddInputs {m : Nat} (f g : PR m) (ts : Fin m→Term) (x y : Term)
    (df:D T Γ (graph f ts x)) (dg:D T Γ (graph g ts y)) : D T Γ (graph (add f g) ts (.add x y)) := by
  let ps : Fin 2→PR m:=Fin.cases g (Fin.cases f Fin.elim0)
  let zs : Fin 2→Term:=Fin.cases y (Fin.cases x Fin.elim0)
  have ds:∀ i,D T Γ (graph (ps i) ts (zs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Γ (graph (ps i) ts (zs i))) dg
      (fun j=>Fin.cases df (fun z=>Fin.elim0 z) j) i
  exact (graphCompValues plus ps ts zs (.add x y) ds).mpr (weaken (graphPlus x y) (by simp))

#print axioms graphAddInputs

theorem graphMulInputs {m : Nat} (f g : PR m) (ts : Fin m→Term) (x y : Term)
    (df:D T Γ (graph f ts x)) (dg:D T Γ (graph g ts y)) : D T Γ (graph (two timesPR f g) ts (.mul x y)) := by
  let ps : Fin 2→PR m:=Fin.cases f (Fin.cases g Fin.elim0)
  let zs : Fin 2→Term:=Fin.cases x (Fin.cases y Fin.elim0)
  have ds:∀ i,D T Γ (graph (ps i) ts (zs i)):=by
    intro i
    refine Fin.cases (motive:=fun i=>D T Γ (graph (ps i) ts (zs i))) df
      (fun j=>Fin.cases dg (fun z=>Fin.elim0 z) j) i
  exact (graphCompValues timesPR ps ts zs (.mul x y) ds).mpr (timesGraph x y)

#print axioms graphMulInputs

theorem zeroLiteralGraph {m : Nat} (ts : Fin m→Term) : D T Γ (graph (.zero : PR m) ts .zero) := eqRefl _
theorem successorLiteralGraph (t : Term) : D T Γ (graph .succ (fun _=>t) (.succ t)) := eqRefl _

attribute [local irreducible] graph

theorem interpreterGraph {m : Nat} (a : PR m) (t : PALogic.Spec.PA.Term) (ts : Fin m→Term)
    (ρ : Nat→PALogic.Spec.PA.Term) (lookup : ∀ x∈t.vars,D T Γ (graph (lookupPR a (constant x)) ts (ρ x))) :
    D T Γ (graph (termInterpreter a t) ts (renameTerm ρ t)) := by
  induction t with
  | var x=>exact lookup x (by simp [PALogic.Spec.PA.Term.vars])
  | zero=>exact zeroLiteralGraph ts
  | succ t ih=>
    let f:=termInterpreter a t
    have d:D T Γ (graph f ts (renameTerm ρ t)):=ih lookup
    change D T Γ (graph (inc f) ts (.succ (renameTerm ρ t)))
    exact graphCompIntro .succ (fun _=>f) ts (fun _=>renameTerm ρ t) _ (fun _=>d) (successorLiteralGraph (renameTerm ρ t))
  | add t u ih jh=>
    let f:=termInterpreter a t;let g:=termInterpreter a u
    have d:=ih (fun x hx=>lookup x (List.mem_append_left _ hx))
    have e:=jh (fun x hx=>lookup x (List.mem_append_right _ hx))
    change D T Γ (graph (add f g) ts (.add (renameTerm ρ t) (renameTerm ρ u)))
    exact graphAddInputs f g ts (renameTerm ρ t) (renameTerm ρ u) d e
  | mul t u ih jh=>
    let f:=termInterpreter a t;let g:=termInterpreter a u
    have d:=ih (fun x hx=>lookup x (List.mem_append_left _ hx))
    have e:=jh (fun x hx=>lookup x (List.mem_append_right _ hx))
    change D T Γ (graph (two timesPR f g) ts (.mul (renameTerm ρ t) (renameTerm ρ u)))
    exact graphMulInputs f g ts (renameTerm ρ t) (renameTerm ρ u) d e

#print axioms interpreterGraph
end L2Logic.CodedOmega.Literal.L2Transfer

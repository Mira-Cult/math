import PRAL2BridgeMathlib436.LiteralSyntaxGraph
import L2LogicMathlib436.ModelObjectInference

/-! Literal validity checks at an arbitrary computed code agree with
validity of the unique original graph value. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open L2Logic.ACA0.Context
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {T : L2.Form→Prop} {Γ : List L2.Form}

attribute [local instance] Classical.propDecidable

private theorem validByHeightEval {M : Type} [Ops M] [Model M] {k : Nat} (h : PR 1) (p : PR k) (xs : Fin k→M) :
    eval (ltIf .zero (one h p) (constant 1) .zero) xs =
      if at1 h (eval p xs)=Z then Z else O := by
  by_cases he : at1 h (eval p xs)=Z
  · have le : eval (one h p) xs≤ₚeval (.zero : PR k) xs:=by
      rw [oneE,Equations.zero,he]; exact leR _
    rw [ltIfNo _ _ _ _ _ le,Equations.zero,ite_eq_left he]
  · have lt : eval (.zero : PR k) xs<ₚeval (one h p) xs:=by
      rw [Equations.zero,oneE,← pos he]
      exact leSucc (leZ _)
    rw [ltIfYes _ _ _ _ _ lt,constE,ite_eq_right he]
    rfl

theorem formValidValue {k : Nat} (p : PR k) (ts : Fin k→Term) (out : Term)
    (d : D T Γ (graph p ts out)) :
    D T Γ ((formValid p).compile ts) ↔ D T Γ ((formValid (.proj 0 : PR 1)).compile (fun _=>out)) := by
  let f:=formValidProgram (.proj 0 : PR 1)
  have e : D T Γ (graph (formValidProgram p) ts (.num 1)) ↔
      D T Γ (graph (.comp f (fun _=>p)) ts (.num 1)) := by
    apply graphFromModelEquality
    intro N _ _ xs
    rw [Equations.comp]
    unfold f formValidProgram
    rw [validByHeightEval,validByHeightEval,Equations.proj]
  exact e.trans (graphCompValues f (fun _=>p) ts (fun _=>out) (.num 1) (fun _=>d))

theorem termValidValue {k : Nat} (p : PR k) (ts : Fin k→Term) (out : Term)
    (d : D T Γ (graph p ts out)) :
    D T Γ ((termValid p).compile ts) ↔ D T Γ ((termValid (.proj 0 : PR 1)).compile (fun _=>out)) := by
  let f:=termValidProgram (.proj 0 : PR 1)
  have e : D T Γ (graph (termValidProgram p) ts (.num 1)) ↔
      D T Γ (graph (.comp f (fun _=>p)) ts (.num 1)) := by
    apply graphFromModelEquality
    intro N _ _ xs
    rw [Equations.comp]
    unfold f termValidProgram
    rw [validByHeightEval,validByHeightEval,Equations.proj]
  exact e.trans (graphCompValues f (fun _=>p) ts (fun _=>out) (.num 1) (fun _=>d))

#print axioms formValidValue
#print axioms termValidValue
end L2Logic.Arithmetized

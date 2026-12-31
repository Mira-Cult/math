import PRAL2BridgeMathlib436.LiteralProofBranches
import PRAL2BridgeMathlib436.LiteralGuardTransport
import PRAL2Bridge.PredicateOrderTransfer

/-! Reading accepted arithmetic conditions into literal equalities,
strict inequalities and actual formula validity at graph values. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}
attribute [local instance] Classical.propDecidable

theorem isEqValues {k : Nat} (f g : PR k) (ts : Fin k→Term) (x y : Term)
    (h : D T Γ (graph (isEqPR f g) ts (.num 1))) (df : D T Γ (graph f ts x)) (dg : D T Γ (graph g ts y)) :
    D T Γ (.eq x y) := by
  apply graphConditionalEqValues (isEqPR f g) f g _ ts x y h df dg
  intro M _ _ xs e
  rw [isEqPRModel] at e
  by_contra no
  simp [no] at e
  exact Equations.nz Z e.symm

theorem ltTestValues {k : Nat} (f g : PR k) (ts : Fin k→Term) (x y : Term)
    (h : D T Γ (graph (ltIf f g (constant 1) .zero) ts (.num 1)))
    (df : D T Γ (graph f ts x)) (dg : D T Γ (graph g ts y)) :
    D T Γ (.lt x y) := by
  apply graphConditionalLtValues (ltIf f g (constant 1) .zero) f g _ ts x y h df dg
  intro M _ _ xs e
  rcases leOrLt (eval g xs) (eval f xs) with le|lt
  · rw [ltIfNo _ _ _ _ _ le,Equations.zero] at e
    exact False.elim (Equations.nz Z e.symm)
  · exact lt

theorem childEarlierValue (i : Nat) (ts : Fin 2→Term) (x : Term)
    (h : D T Γ (graph (bodyChildEarlier i) ts (.num 1))) (d : D T Γ (graph (bodyArg i) ts x)) :
    D T Γ (.lt x (ts 1)) :=
  ltTestValues _ (.proj 1) ts x (ts 1) h d (eqRefl _)

theorem formulaGuardValue {k : Nat} (f : PR k) (ts : Fin k→Term) (p : Term)
    (h : D T Γ (graph (nonzeroPR (one formHeightLiteral f)) ts (.num 1))) (d : D T Γ (graph f ts p)) :
    D T Γ ((formValid (.proj 0 : PR 1)).compile (fun _=>p)) := by
  apply (formValidValue f ts p d).mp
  apply graphFromModelPredicateImp (nonzeroPR (one formHeightLiteral f))
    (ltIf .zero (one formHeightLiteral f) (constant 1) .zero) _ ts h
  intro M _ _ xs eq
  rw [nonzeroPRModel] at eq
  have nz : eval (one formHeightLiteral f) xs≠Z:=by
    intro he
    rw [he] at eq
    simp only [ite_true] at eq
    exact Equations.nz Z eq.symm
  have lt : eval (.zero : PR k) xs<ₚeval (one formHeightLiteral f) xs:=by
    rw [Equations.zero,←pos nz]
    exact leSucc (leZ _)
  rw [ltIfYes _ _ _ _ _ lt,constE];rfl

#print axioms isEqValues
#print axioms childEarlierValue
#print axioms formulaGuardValue
end L2Logic.CodedOmega.Literal.L2Transfer

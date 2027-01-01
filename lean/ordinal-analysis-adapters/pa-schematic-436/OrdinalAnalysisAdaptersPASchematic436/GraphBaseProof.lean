import OrdinalAnalysisAdaptersPASchematic436.FixedTemplateCode
import OrdinalAnalysisAdaptersPAModel436.NumeralArithmeticProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- The three base descriptions of the actual PR graph compiler have
literal reflexivity proofs after graph-template printing. -/
theorem graphZeroCode {m:Nat}(o:PR k)(ts:Fin m→PR k)(u:PR k)(v:Fin k→M):
    eval (graphTemplate (.zero:PR m) o ts u) v=eval (mkEq mkZero u) v := by
  unfold graphTemplate PALogic.PRRepresentation.compile templateForm templateTerm
  simp only [Nat.lt_irrefl,dite_eq_right,ite_true, dite_false]

theorem graphSuccCode (o:PR k)(ts:Fin 1→PR k)(u:PR k)(v:Fin k→M):
    eval (graphTemplate PR.succ o ts u) v=eval (mkEq (mkSucc (ts 0)) u) v := by
  unfold graphTemplate PALogic.PRRepresentation.compile templateForm templateTerm
  rfl

theorem graphProjCode {m:Nat}(i:Fin m)(o:PR k)(ts:Fin m→PR k)(u:PR k)(v:Fin k→M):
    eval (graphTemplate (.proj i) o ts u) v=eval (mkEq (ts i) u) v := by
  unfold graphTemplate PALogic.PRRepresentation.compile templateForm templateTerm
  rw [dite_eq_left i.isLt,dite_eq_right (Nat.lt_irrefl _),ite_eq_left rfl]

theorem graphZeroProofValid {m:Nat}(o:PR k)(ts:Fin m→PR k)(v:Fin k→M):
    VProof (eval (eqReflProof mkZero) v) (eval (graphTemplate (.zero:PR m) o ts (numeralAt .zero)) v) := by
  rw [graphZeroCode]
  have eq:eval (mkEq mkZero (numeralAt .zero)) v=eval (mkEq mkZero mkZero) v:=by
    simp only [mkEq,canonFE,eq,binModel,rawModel,numeralZeroCode]
  rw [eq];exact eqReflProofValid _ v (validZero _)

theorem graphSuccProofValid (o n:PR k)(v:Fin k→M):
    VProof (eval (eqReflProof (mkSucc (numeralAt n))) v)
      (eval (graphTemplate PR.succ o (fun _=>numeralAt n) (numeralAt (inc n))) v) := by
  rw [graphSuccCode]
  have eq:eval (mkEq (mkSucc (numeralAt n)) (numeralAt (inc n))) v=
      eval (mkEq (mkSucc (numeralAt n)) (mkSucc (numeralAt n))) v:=by
    simp only [mkEq,canonFE,eq,binModel,rawModel,numeralSuccCode]
  rw [eq];exact eqReflProofValid _ v (validSucc _ v (numeralAtValid _ _))

theorem graphProjProofValid {m:Nat}(o:PR k)(i:Fin m)(ns:Fin m→PR k)(v:Fin k→M):
    VProof (eval (eqReflProof (numeralAt (ns i))) v)
      (eval (graphTemplate (.proj i) o (fun j=>numeralAt (ns j)) (numeralAt (ns i))) v) := by
  rw [graphProjCode]
  exact eqReflProofValid _ v (numeralAtValid _ _)

#print axioms graphZeroProofValid
#print axioms graphSuccProofValid
#print axioms graphProjProofValid
end PALogic.Schematic.Numeric

import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralTotalityTemplate
import PRAL2BridgeMathlib436.LiteralArithmeticReadback

/-! The exact dynamically printed program-totality formula has
literal coded-model satisfaction equivalent to the ambient evaluator
totality formula with the original numerical input parameter. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic
variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}
attribute [local instance] Classical.propDecidable

def totalityPrinter (d : PR 3) : PR 1 := (totalityCodeFamily d).program
def parameterAssignment : PR 1 := subAProg true (constant 2) numeralCodePR .zero

theorem totalitySubGuard (d : PR 3) (e : Term) :
    D T Γ (graph (subGuard true (fixedCode (totalityTemplate d)) (constant 2) numeralCodePR) (fun _=>e) (.num 1)) := by
  apply graphFromModelPredicateImp (constant 1) _ ?_ (fun _=>e)
    (graphCompIntro .succ (fun _=>.zero) (fun _=>e) (fun _=>.zero) _ (fun _=>eqRefl _) (eqRefl _))
  intro M _ _ xs _
  apply (subGuardIff true _ _ _ xs).mpr
  simp only [fixedCode,constE]
  have en : eval numeralCodePR xs=numeralM (xs 0):=by
    unfold numeralM at1
    congr 1
    funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  rw [en]
  exact ⟨fixedFormValid _,fun _=>numeralValidM _,fun h=>Equations.nz Z ((fixedFormulaSafeNumeral _ 2 (xs 0)).symm.trans h)⟩

theorem printerAsSubstitution (d : PR 3) (S : Nat) (e : Term) :
    D T Γ ((satCode S (totalityPrinter d) .zero .zero).compile (fun _=>e)) ↔
    D T Γ ((satCode S (subResult true (fixedCode (totalityTemplate d)) (constant 2) numeralCodePR) .zero .zero).compile (fun _=>e)) := by
  apply satCodeCongr
  intro M _ _ xs
  have eq:(fun i:Fin 1=>xs i)=Aperture.PRA.push (xs 0) Fin.elim0:=by
    funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  change eval (totalityCodeFamily d).program xs=_
  have h:=totalityPrinterTemplate d M (xs 0)
  unfold at1 at h
  have h':eval numeralCodePR xs=numeralM (xs 0):=by unfold numeralM at1;rw [←eq]
  rw [←eq] at h
  rw [h,subResultModel,fixedCode,constE,constE,h']


theorem printedTotalityArithmeticRead {R S : Nat} (h:InstanceRules T Γ R S) (d : PR 3) (e : Term) :
    D T Γ ((satCode S (totalityPrinter d) .zero .zero).compile (fun _=>e)) ↔
      D T Γ ((arithmeticRead (totalityTemplate d) parameterAssignment).compile (fun _=>e)) := by
  apply (printerAsSubstitution d S e).trans
  apply (computedSubstitutionIff h true (fixedCode (totalityTemplate d)) (constant 2) numeralCodePR .zero .zero (fun _=>e) (totalitySubGuard d e)).trans
  exact fixedArithmeticRead (totalityTemplate d) h parameterAssignment .zero (fun _=>e)

#print axioms printedTotalityArithmeticRead
end OrdinalProperties.Goodstein.Coded

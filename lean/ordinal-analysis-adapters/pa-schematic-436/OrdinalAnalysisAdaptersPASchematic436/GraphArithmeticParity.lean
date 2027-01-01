import OrdinalAnalysisAdaptersPASchematic436.GraphArithmeticSource
import OrdinalAnalysisAdaptersPASchematic436.GraphLawScope
import OrdinalAnalysisAdaptersPASchematic436.GraphLawCongruence
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation
open PALogic.Spec.PA Aperture.Bridge L2Logic.L2
theorem arithmeticGraphLawClosed (mul:Bool):
    (ofPA (arithmeticGraphLaw mul)).freeNumVars=[] := by
  unfold arithmeticGraphLaw
  apply finiteCloseClosed
  unfold arithmeticGraphBody
  apply graphScopeBelow
  · intro j
    refine Fin.cases ?_ (fun z=>Fin.cases ?_ (fun q=>q.elim0) z) j
    · intro i hi;change i∈(Term.var 0).vars at hi;simp [Term.vars] at hi;omega
    · intro i hi;change i∈(Term.var 1).vars at hi;simp [Term.vars] at hi;omega
  · intro i hi
    cases mul <;> simp [Term.vars] at hi <;> omega
end PALogic.PRRepresentation
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.PRRepresentation
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

def arithmeticOutput (mul:Bool)(a b:PR k):PR k:=if mul then mkMul a b else mkAdd a b
def arithmeticGraphTemplate (mul:Bool)(o a b:PR k):PR k:=
  graphTemplate (arithmeticGraphPR mul) o (Fin.cases a (Fin.cases b Fin.elim0)) (arithmeticOutput mul a b)

theorem arithmeticGraphTemplateEq (mul:Bool)(o:PR k)(E:Nat→PR k)(v:Fin k→M)
    (hE:∀i,VTerm (eval (E i) v)):
    eval (templateForm o E (arithmeticGraphBody mul)) v=
      eval (arithmeticGraphTemplate mul o (E 0) (E 1)) v := by
  unfold arithmeticGraphBody arithmeticGraphTemplate
  have h:=templateGraphEq (arithmeticGraphPR mul) o E
    (Fin.cases (.var 0) (Fin.cases (.var 1) Fin.elim0))
    (if mul then .mul (.var 0) (.var 1) else .add (.var 0) (.var 1)) v hE
  rw [h]
  apply graphTemplateCongr
  · intro i;apply templateTermValid _ _ hE
  · intro i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>z.elim0) j) i
    · exact hE 0
    · exact hE 1
  · apply templateTermValid _ _ hE
  · cases mul <;> simp only [arithmeticOutput,Bool.false_eq_true,ite_false,ite_true]
    · exact validAdd _ _ v (hE 0) (hE 1)
    · exact validMul _ _ v (hE 0) (hE 1)
  · intro i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>z.elim0) j) i
  · cases mul <;> rfl
  · rfl
#print axioms arithmeticGraphTemplateEq
end PALogic.Schematic.Numeric

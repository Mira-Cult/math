import L2LogicMathlib436.LiteralFormulaPrinter
import PRAL2BridgeMathlib436.LiteralSyntaxValidityModel
import PRAL2BridgeMathlib436.LiteralTermOccurrenceModel

/-! The actual primitive-recursive numeral-code printer computes valid,
closed numerical terms in *every* PRA model, not only at standard
natural number inputs. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.ModelArithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
variable {M : Type} [Ops M] [Model M]

def numeralM (n : M) : M := at1 numeralCodePR n

theorem numeralZeroM : numeralM (Z:M)=codeOneM 1 Z := by
  unfold numeralM at1 numeralCodePR
  rw [Equations.recZ,constE]
  change S (Z:M)=pairN (S Z) Z
  rw [pairN,addZ,addZ,triS,triZ,addZ]

theorem numeralSuccM (n : M) : numeralM (S n)=codeOneM 2 (numeralM n) := by
  unfold numeralM at1 numeralCodePR
  rw [Equations.recS,tagOne,pairE,constE,Equations.proj]
  rfl

theorem numeralValidM (n : M) : termHeightM (numeralM n)≠Z := by
  apply Model.induction (fun i=>termHeightM (numeralM i)≠Z)
  · unfold termHeightM numeralM
    pra_matrix
  · rw [numeralZeroM]
    exact termZeroValid
  · intro i ih
    rw [numeralSuccM]
    exact (termSuccValid _).mpr ih

theorem numeralEvalM (a n : M) : termEvalM a (numeralM n)=n := by
  apply Model.induction (fun i=>termEvalM a (numeralM i)=i)
  · unfold termEvalM numeralM
    pra_matrix
  · rw [numeralZeroM]
    exact termEvalZero a
  · intro i ih
    rw [numeralSuccM,termEvalSucc,ih]

#print axioms numeralValidM
#print axioms numeralEvalM
end L2Logic.CodedOmega.Literal.ModelArithmetic

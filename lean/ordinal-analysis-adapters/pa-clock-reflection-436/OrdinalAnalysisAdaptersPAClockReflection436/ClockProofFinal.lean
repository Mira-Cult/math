import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofRecursor
import OrdinalAnalysisAdaptersPAClockReflection436.ReverseSyntaxGuard

/-! Exact final checked source proof assembly for the literal reflection
matrix. The remaining local syntax normal-form equations are named
separately; no truth or transfinite induction is assumed in this layer. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open OrdinalAnalysis.PAReflection.Reverse
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M] {k:Nat}

def haltCode (n:PR k) := mkEx (constant 1) (one bodyProgramB n)
def haltCodePR : PR 1 := haltCode (.proj 0)
def finalFormPR : PR 1 := finalForm (.proj 0)
def finalProofPR (d:Templates) : PR 1 := finalProofCode d (.proj 0)
def finalLeftPR : PR 1 := impLeft finalFormPR
def finalRightPR : PR 1 := impRight' finalFormPR
def missingPR : PR 1 := missingGoal (.proj 0)

theorem bodyProgramValidB (n:M):VForm (at1 bodyProgramB n) := by
  obtain ⟨b,hb,hn⟩:=PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model.graphBodyExists haltPredTwo graphArgs (.num 1) 2 (by decide)
  have hs:=formGuardModel b hb hn n
  exact (PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model.syntaxDynamicExact _ _ _).mp hs |>.1

theorem haltCodeValid (n:M): VForm (at1 haltCodePR n) := by
  unfold haltCodePR haltCode at1 mkEx
  apply validNeg
  apply validAll
  apply validNeg
  rw [oneE,Equations.proj]
  exact bodyProgramValidB n

theorem sentenceModelExact (n:M): at1 sentencePR (at1 bodyProgramB n)=at1 (mkAll .zero haltCodePR) n := by
  unfold sentencePR at1
  change eval (pair (one formHeightPR _) _) (push (eval bodyProgramB (push n Fin.elim0)) Fin.elim0)=_
  rw [pairE,oneE]
  -- The private rawSentence constructor is the literal five-tag wrapper.
  change canonFN (eval _ (push (eval bodyProgramB (push n Fin.elim0)) Fin.elim0))=_
  simp only [haltCodePR,haltCode,mkAll,mkEx,mkNeg,canonFE,all,binModel,taggedModel,PALogic.Spec.PA.Certificate.NumericalCheck.neg,rawModel,sndPair,constE,Equations.zero,oneE,Equations.proj]
  apply congrArg canonFN
  change eval (pair (constant 5) (pair .zero (pair (constant 4) (pair (constant 5) (pair (constant 1) (pair (constant 4) (one second (.proj 0):PR 1))))))) (push (at1 bodyProgramB n) Fin.elim0)=_
  simp only [pairE,constE,Equations.zero,oneE,Equations.proj,gE]
  rfl

end OrdinalAnalysis.PAReflection.Source

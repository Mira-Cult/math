import OrdinalAnalysisAdaptersPAClockReflection436.FormulaCourseWrapper
import PALogic.NumericCheck.ReflectionInputPR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.NumericSyntax (sentencePR formHeightPR)
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}
/-- Exact model readback of the existing original reflection-input
sentence printer, with the canonical raw body read from the supplied
formula code. -/
theorem nativeSourceSentence (f:PR k)(v:Fin k→M):
    eval (one sentencePR f) v=
    eval (mkAll .zero (mkEx (constant 1) (canonF (one second f)))) v:=by
  rw [oneE]
  unfold sentencePR at1
  rw [pairE,oneE]
  simp only [mkEx,mkAll,mkNeg,canonFE,all,PALogic.Spec.PA.Certificate.NumericalCheck.neg,binModel,taggedModel,rawModel,sndPair,Equations.zero,constE,oneE,gE]
  let a:=Aperture.Code.pair (constant 5) (Aperture.Code.pair .zero
      (Aperture.Code.pair (constant 4) (Aperture.Code.pair (constant 5)
        (Aperture.Code.pair (constant 1) (Aperture.Code.pair (constant 4) (one second (.proj (0:Fin 1))))))))
  change pairN (at1 formHeightPR (eval a (push (eval f v) Fin.elim0))) (eval a (push (eval f v) Fin.elim0))=_
  simp only [a,pairE,oneE,constE,Equations.zero,Equations.proj,gE]
  rfl
#print axioms nativeSourceSentence
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

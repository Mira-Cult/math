import PAAnalysis.SigmaReceipt.SigmaReceiptComplete
import OrdinalAnalysisAdaptersPAClockReflection436.ReflectionClockFormula
import PALogic.NumericCheck.ReflectionInputPR
import PALogic.NumericCheck.PACertificateRaw
import PAAnalysis.SigmaReceipt.SigmaSyntaxTop

/-! Literal uniform reflection sentence over canonical numerical syntax.
The guard uses an independent structural certificate of Σ₁-formhood, never
a truth certificate. Its conclusion asks for a genuinely true body receipt.
This is a representation theorem, not a reduction from clock totality. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace OrdinalAnalysis.PAReflection
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Quantified
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Certificate.NumericalCheck
attribute [local irreducible] freeOnlyPR sentencePR checkedPR SigmaReceipt.syntaxPR
abbrev QF := Aperture.PRA.Quantified.Formula

def literalThree (p : PR 3) (x y z : Tm) : Tm := .three p x y z
def packedTwo : PR 2 := inc (Aperture.Code.pair (.proj 0) (inc (Aperture.Code.pair (.proj 1) .zero)))
theorem packedTwoExact (x y : Nat) : test packedTwo x y=pack [x,y] := by
  unfold packedTwo test
  simp only [runInc,runPair]
  rfl

def isOne (p : Tm) : QF := .matrix (.eq p (.succ .zero))
def reflectionFormula (verify : PR 3) : QF :=
  let syn := isOne (literalThree SigmaReceipt.syntaxPR (.var 2) .zero (.var 0))
  let free := isOne (.one (one freeOnlyPR (one second (.proj 0))) (.var 2))
  let checked := isOne (.two checkedPR (.var 1) (.one sentencePR (.var 2)))
  let witness := isOne (literalThree verify (.var 5) (.two packedTwo (.var 2) (.var 1)) (.var 0))
  .all (.all (.all (.imp syn (.imp free (.imp checked (.all (.ex (.ex witness))))))))

/-- Literal uniform reflection over the original independent syntax and truth receipt checkers. -/
def literalReflection := reflectionFormula SigmaReceipt.verifyPR

end OrdinalAnalysis.PAReflection

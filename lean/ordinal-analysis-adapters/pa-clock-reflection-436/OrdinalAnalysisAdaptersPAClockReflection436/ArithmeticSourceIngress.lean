import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticExecution
import OrdinalAnalysisAdaptersPAClockReflection436.FormulaGroundingTruth
import OrdinalAnalysisAdaptersPAModel436.SourceGroundingPrinter
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace PALogic.Spec.PA.Signed.Arithmetic
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
/-- Initial actual grounded source sequent for any of the nine pure
arithmetic Hilbert axiom tags. The original formula, not a surrogate
arithmetic proposition, is grounded by the actual PR source operation. -/
def arithmeticSourceStart (f e w:PR k):PR k:=
  let a:=positivePR (groundPR (one second f) e)
  arithNode a (prepend a w)

theorem acceptedArithmeticSourceStart (d f e w:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))
    (tag:F (G (eval d v))=lit 8∨F (G (eval d v))=lit 10∨F (G (eval d v))=lit 11∨F (G (eval d v))=lit 12∨F (G (eval d v))=lit 13∨F (G (eval d v))=lit 14∨F (G (eval d v))=lit 15∨F (G (eval d v))=lit 16∨F (G (eval d v))=lit 17):
    arithValid (eval (arithmeticSourceStart f e w) v) (eval e v):=by
  have hf:VForm (eval f v):=(proofRead h).2.2
  have hv:at1 formHeightPR (G (eval f v))≠Z:=((vFormIff _).mp hf).2
  have H:=acceptedGroundedArithmeticTruth (eval d v) (eval f v) (eval e v) h tag
  unfold arithmeticSourceStart arithNode prepend positivePR
  simp only [pairE,incE,Equations.zero,groundPrinter,oneE,gE]
  change arithValid (arithNodeM (rawPos (ground (G (eval f v)) (eval e v))) (consN (rawPos (ground (G (eval f v)) (eval e v))) (eval w v))) (eval e v)
  exact arithStart _ _ _ (memberHead _ _) (groundRangeValid _ _ hv _) H
/-- Actual bounded proof program for all arithmetic axiom branches. -/
def arithmeticSourceProof (f e w replies:PR k):PR k:=
  let p:=arithmeticSourceStart f e w
  .comp runArithPR (Fin.cases (one arithCountPR p) (Fin.cases p (Fin.cases replies (fun _=>e))))

theorem arithmeticSourceProofRead (f e w replies:PR k)(v:Fin k→M):
    eval (arithmeticSourceProof f e w replies) v=runArith (arithCount (eval (arithmeticSourceStart f e w) v)) (eval (arithmeticSourceStart f e w) v) (eval replies v) (eval e v):=by
  unfold arithmeticSourceProof runArith Preproof.at4
  rw [Equations.comp]
  congr 1
  funext i;refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun j=>Fin.cases ?_ (fun z=>Fin.elim0 z) j) j) j) i
  · rw [Fin.cases_zero,oneE];rfl
  all_goals rfl

theorem acceptedArithmeticSourceExecution (d f e w replies:PR k)(v:Fin k→M)(h:VProof (eval d v) (eval f v))
    (tag:F (G (eval d v))=lit 8∨F (G (eval d v))=lit 10∨F (G (eval d v))=lit 11∨F (G (eval d v))=lit 12∨F (G (eval d v))=lit 13∨F (G (eval d v))=lit 14∨F (G (eval d v))=lit 15∨F (G (eval d v))=lit 16∨F (G (eval d v))=lit 17):
    arithLeaf (eval (arithmeticSourceProof f e w replies) v) (eval e v):=by
  rw [arithmeticSourceProofRead];exact arithExecution _ _ _ (acceptedArithmeticSourceStart d f e w v h tag)
#print axioms acceptedArithmeticSourceStart
#print axioms acceptedArithmeticSourceExecution
end PALogic.Spec.PA.Signed.Arithmetic

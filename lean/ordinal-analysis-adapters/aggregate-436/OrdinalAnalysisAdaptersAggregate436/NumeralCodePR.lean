import OrdinalAnalysisAdaptersAggregate436.EvaluationReceiptPR
import OrdinalAnalysisAdaptersAggregate436.ErasedAdmission
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk NativeQuery.NativeAnnotationErasure
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (encode decode decoded)
open ReceiptSyntax

def bodyCodePR : PR 1 :=
  .recN (constant (tagged 0 0))
    (inc (pair (constant 2) (pair (constant (tagged 0 1)) (.proj 0))))

theorem bodyCodeExact (n : Nat) :
    unary bodyCodePR n=shapeCode (shape (iterateBody n)) := by
  induction n with
  | zero=>rfl
  | succ n ih =>
    change (inc (pair (constant 2) (pair (constant (tagged 0 1)) (.proj 0))) : PR 2).eval
      (cons (unary bodyCodePR n) (cons n Fin.elim0)) = _
    rw [runInc,runPair,runConstant,runPair,runConstant,ih]
    rfl

def numeralCodePR : PR 1 :=
  tagN 1 (pair (tagN 1 (tagN 1 bodyCodePR)) (num 0))

theorem numeralCodeExact (n : Nat) :
    unary numeralCodePR n=valueCode (eraseVal (numeral n)) := by
  simp [numeralCodePR,bodyCodeExact]
  rfl

#print axioms numeralCodeExact
end NativeLongAsk.OrderSemantic
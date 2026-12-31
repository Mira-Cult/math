import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralEvaluatorValue
import ArithmeticCoding.PairingOrder

/-! The finite-box readout is a literal primitive-recursive program,
not a second universal proof search. The evaluation certificate gives
one sufficient evaluator stage at each accepted raw pair. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 400000
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.CodedOmega L2Logic.CodedOmega.Literal L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open ModelArithmetic Aperture.PRA.Packed.Parametric
open Nat.Partrec (Code)
open Nat.Partrec.Code Denumerable OrdinalProperties.CertifiedDiagonal

/-- Arguments: pair index, input, receipt word. -/
def boxPointProgram (extra:PALogic.Spec.PA.Form) (d v:PR 3) : PR 3 :=
  let e:=one first (.proj 0)
  let p:=one second (.proj 0)
  let k:=lookupPR (.proj 2) (.proj 0)
  let value:=three v e (.proj 1) k
  ltIf e (inc (.proj 1))
    (ltIf p (inc (.proj 1)) (eqIf (two (sourceVerifierLiteral extra d) e p) (constant 1) value .zero) .zero) .zero

def boxScanProgram (extra:PALogic.Spec.PA.Form) (d v:PR 3) : PR 3 :=
  let value:=three (boxPointProgram extra d v) (.proj 1) (.proj 2) (.proj 3)
  .recN .zero (ltIf (.proj 0) value value (.proj 0))

def boxOutputProgram (extra:PALogic.Spec.PA.Form) (d v:PR 3) : PR 2 :=
  inc (three (boxScanProgram extra d v) (one boxBound (.proj 0)) (.proj 0) (.proj 1))

def boxPointValue (extra:PALogic.Spec.PA.Form) (d v:PR 3) (x w q:Nat) : Nat :=
  let e:=(Aperture.Batch.decode q).1
  let p:=(Aperture.Batch.decode q).2
  if e≤x ∧ p≤x ∧ sourceVerifier extra d e p=true then
      v.eval (v3 e x (test lookupLiteral w q)) else 0

attribute [local irreducible] PR.eval sourceVerifierLiteral
theorem boxPointExact (extra:PALogic.Spec.PA.Form) (d v:PR 3) (x w q:Nat) :
    (boxPointProgram extra d v).eval (v3 q x w)=boxPointValue extra d v x w q := by
  let ts:=v3 q x w
  let E:PR 3:=one first (.proj 0)
  let P:PR 3:=one second (.proj 0)
  let K:PR 3:=lookupPR (.proj 2) (.proj 0)
  let e:=(Aperture.Batch.decode q).1
  let p:=(Aperture.Batch.decode q).2
  let k:=test lookupLiteral w q
  let val:=three v E (.proj 1) K
  let check:=two (sourceVerifierLiteral extra d) E P
  let X:PR 3:=inc (.proj 1)
  have he:E.eval ts=e:=by
    unfold E;rw [runOne,PR.eval.eq_3];change unary first q=e;exact runFirst q
  have hp:P.eval ts=p:=by
    unfold P;rw [runOne,PR.eval.eq_3];change unary second q=p;exact runSecond q
  have hk:K.eval ts=k:=by
    unfold K lookupPR;rw [runTwo,PR.eval.eq_3,PR.eval.eq_3];rfl
  have hx:X.eval ts=x+1:=by unfold X;rw [runInc,PR.eval.eq_3];rfl
  have hv:val.eval ts=v.eval (v3 e x k):=by
    unfold val;rw [runThree,he,hk,PR.eval.eq_3]
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i
  have hc:check.eval ts=bit (sourceVerifier extra d e p):=by
    unfold check;rw [runTwo,he,hp,sourceVerifierLiteralExact]
  change (ltIf E X (ltIf P X (eqIf check (constant 1) val .zero) .zero) .zero).eval ts=_
  rw [runLt,he,hx,runLt,hp,hx,runEq,hc,runConstant,hv]
  simp only [PR.eval.eq_1]
  change _=(if e≤x ∧ p≤x ∧ sourceVerifier extra d e p=true then v.eval (v3 e x k) else 0)
  by_cases h1:e≤x <;> by_cases h2:p≤x <;> cases h3:sourceVerifier extra d e p <;>
      simp [h1,h2,bit]

#print axioms boxPointExact


end OrdinalProperties.Goodstein.Coded

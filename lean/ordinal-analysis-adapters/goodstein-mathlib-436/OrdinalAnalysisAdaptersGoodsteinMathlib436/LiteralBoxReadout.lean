import OrdinalAnalysisAdaptersGoodsteinMathlib436.LiteralBoxPoint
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

private theorem consV3 (a b c:Nat) : cons a (cons b (cons c Fin.elim0))=v3 a b c:=by
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun z=>Fin.elim0 z) k) j) i

attribute [local irreducible] PR.eval sourceVerifierLiteral

theorem boxScanExact (extra:PALogic.Spec.PA.Form) (d v:PR 3) (N x w:Nat) :
    (boxScanProgram extra d v).eval (v3 N x w)=prefixMax (fun x q=>boxPointValue extra d v x w q) x N := by
  induction N with
  | zero=>simp only [boxScanProgram,PR.eval.eq_5,v3_0,PR.eval.eq_1,prefixMax];rfl
  | succ N ih=>
    let val:PR 4:=three (boxPointProgram extra d v) (.proj 1) (.proj 2) (.proj 3)
    let prev:=(boxScanProgram extra d v).eval (v3 N x w)
    let args:Fin 4→Nat:=cons prev (cons N (cons x (cons w Fin.elim0)))
    have recEq:(boxScanProgram extra d v).eval (v3 (N+1) x w)=(ltIf (.proj 0) val val (.proj 0)).eval args:=by
      have er (a:Nat) : (fun i:Fin 2=>v3 a x w i.succ)=cons x (cons w Fin.elim0):=by
        funext i
        exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
      unfold args prev boxScanProgram
      simp only [PR.eval.eq_5,v3_0,er]
      rfl
    have ve:val.eval args=(boxPointProgram extra d v).eval (v3 N x w):=by
      unfold val
      rw [runThree]
      simp only [PR.eval.eq_3]
      change (boxPointProgram extra d v).eval (cons N (cons x (cons w Fin.elim0)))=_
      rw [consV3]
    rw [recEq,runLt,ve]
    simp only [PR.eval.eq_3]
    change (if prev < (boxPointProgram extra d v).eval (v3 N x w) then
       (boxPointProgram extra d v).eval (v3 N x w) else prev)=_
    rw [boxPointExact,prefixMax]
    unfold prev
    rw [ih]
    split <;> omega

#print axioms boxScanExact

theorem boxOutputExact (extra:PALogic.Spec.PA.Form) (d v:PR 3) (x w:Nat) :
    (boxOutputProgram extra d v).eval (v2 x w) =
      prefixMax (fun x q=>boxPointValue extra d v x w q) x (Aperture.Batch.encode x x+1)+1 := by
  rw [boxOutputProgram,runInc,runThree,runOne]
  simp only [PR.eval.eq_3,v2_0,v2_1]
  have b:unary boxBound x=Aperture.Batch.encode x x+1:=by
    unfold unary boxBound
    rw [runInc,runPair]
    simp only [PR.eval.eq_3]
    rfl
  rw [consV3]
  change (boxScanProgram extra d v).eval (v3 (unary boxBound x) x w)+1=_
  rw [b,boxScanExact]

#print axioms literalValue
#print axioms boxOutputExact
end OrdinalProperties.Goodstein.Coded

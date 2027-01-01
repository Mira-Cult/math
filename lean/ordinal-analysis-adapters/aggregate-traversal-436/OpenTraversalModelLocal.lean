import NumericBHModelArithmetic
import OpenTraversalFlatPR
import TraversalPositionReceipt
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.MarkerAddress.Model NativeQuery.RawSourceOrder NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}
attribute [local irreducible] openCanonicalTag canonicalChild childOK tailOK expTailOK

def rootTag (r : Q B) := Aperture.PRA.F (oM r)

def OpenTag (q o : Q B) := at2 openCanonicalTag o q=O

theorem openTagUnique {q a b : Q B} (h : OpenTag q a) (k : OpenTag q b) : a=b := by
  unfold OpenTag openCanonicalTag at h k
  exact leastUnique h k

inductive RowCase (k w i : Q B) (r : Q B) : Prop where
  | unit : rootTag r=Aperture.PRA.lit 1 → aM r=Z → RowCase k w i r
  | sumLeft : rootTag r=Aperture.PRA.lit 2 → aM r≠Z → tag (aM r)=Z →
      ChildData w i (qM r) (i0M r) (p0M r) (Aperture.PRA.lit 2) Z (payload (aM r)) → RowCase k w i r
  | sumRight : rootTag r=Aperture.PRA.lit 2 → aM r≠Z → tag (aM r)=O →
      ChildData w i (qM r) (i0M r) (p0M r) (Aperture.PRA.lit 2) O (payload (aM r)) → RowCase k w i r
  | product : rootTag r=Aperture.PRA.lit 3 → aM r≠Z → tag (aM r)=Aperture.PRA.lit 2 →
      ChildData w i (qM r) (i0M r) (p0M r) (Aperture.PRA.lit 2) O (child0 (aM r)) →
      ChildData w i (qM r) (i1M r) (p1M r) (Aperture.PRA.lit 2) Z (child1 (aM r)) → RowCase k w i r
  | expNil : rootTag r=Aperture.PRA.lit 4 → aM r=expNil → Child (qM r) O Z (p0M r) → RowCase k w i r
  | expCons : rootTag r=Aperture.PRA.lit 4 → aM r≠Z → tag (aM r)=Aperture.PRA.lit 4 →
      ChildData w i (qM r) (i0M r) (p0M r) O Z (child0 (aM r)) →
      TailData w i (qM r) (i1M r) (child1 (aM r)) →
      ExpTailData (aM r) → RowCase k w i r
  | indexed : rootTag r=Aperture.PRA.lit 5 → aM r≠Z → tag (aM r)=Aperture.PRA.lit 5 →
      parity (child0 (aM r))=O → ChildData w i (qM r) (i0M r) (p0M r) (Aperture.PRA.lit 2) (half (child0 (aM r))) (child1 (aM r)) → RowCase k w i r
  | atom : rootTag r=Aperture.PRA.lit 6 → aM r≠Z → tag (aM r)=Aperture.PRA.lit 5 → parity (child0 (aM r))=Z → child1 (aM r)=Z → half (child0 (aM r))<k → RowCase k w i r

theorem eqIfOne {M : Type} [Ops M] [Model M] {n : Nat} (x y a b : PR n) (xs : Fin n→M) :
    eval (eqIf x y a b) xs=O ↔
      (eval x xs=eval y xs ∧ eval a xs=O) ∨ (eval x xs≠eval y xs ∧ eval b xs=O) := by
  by_cases h:eval x xs=eval y xs
  · rw [Packed.eqIfSame _ _ _ _ _ h]
    simp [h]
  · rw [Packed.eqIfDiff _ _ _ _ _ h]
    simp [h]

theorem localCheck {k i w : Q B} (h : at2 openLocalOK i (pairN w k)=O) :
    OpenTag (qM (rowM i w)) (oM (rowM i w)) ∧ RowCase k w i (rowM i w) := by
  unfold openLocalOK at2 at h
  rw [andModel] at h
  refine ⟨?_,?_⟩
  · have e:=h.1
    simp only [twoE,rq,ra,ro,fldEval,rowEval,oneE,fE,gE,proj0Eval,proj1Eval,fstPair,sndPair] at e
    exact e
  · have e:=h.2
    -- Branch admission is a direct propositional decoding of the seven guards.
    simp only [eqIfOne,andModel,allCons,allNil,and_true,nonzeroModel,eqBitModel,childOKEval,tailOKEval,expTailEval,ltBitEval,
      twoE,pairE,rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,oneE,fE,gE,
      proj0Eval,proj1Eval,fstPair,sndPair,constantModel,Equations.zero,nilEval] at e
    rcases e with ⟨t,h⟩|⟨_,⟨t,nz,⟨st,h⟩|⟨_,⟨st,h⟩|⟨_,bad⟩⟩⟩|⟨_,⟨t,nz,st,h,k⟩|⟨_,⟨t,⟨e,h⟩|⟨_,nz,st,h,k,ex⟩⟩|⟨_,⟨t,nz,st,pa,h⟩|⟨_,⟨t,nz,st,pa,z,lt⟩|⟨_,bad⟩⟩⟩⟩⟩⟩
    · exact .unit t h
    · exact .sumLeft t nz st h
    · exact .sumRight t nz st h
    · exact False.elim (Equations.nz _ bad.symm)
    · exact .product t nz st h k
    · exact .expNil t e h
    · exact .expCons t nz st h k ex
    · exact .indexed t nz st pa h
    · exact .atom t nz st pa z lt
    · exact False.elim (Equations.nz _ bad.symm)

#print axioms localCheck
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal


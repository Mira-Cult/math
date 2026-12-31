import TraversalPathReceipt
import OrdinalAnalysisAdaptersAggregate436.AddressComparePR
import ExponentModelClosureCore
import FiniteOrderAnalysis.HenkinDefinableOrders

/-! A flat finite witness of a structural position. Rows point backwards
to already checked child positions and carry literal selected-source
paths. The pure structural order is unchanged. -/
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath
open NativeQuery.RawSourceOrder

def fld {n : Nat} (r : PR n) : Nat → PR n
  | 0 => one first r
  | i+1 => fld (one second r) i
def rq {n : Nat} (r : PR n) := fld r 0
def ra {n : Nat} (r : PR n) := fld r 1
def ro {n : Nat} (r : PR n) := fld r 2
def ri0 {n : Nat} (r : PR n) := fld r 3
def rp0 {n : Nat} (r : PR n) := fld r 4
def ri1 {n : Nat} (r : PR n) := fld r 5
def rp1 {n : Nat} (r : PR n) := fld r 6

def row {n : Nat} (i w : PR n) : PR n := hd (two (iterate tails) i w)
def width {n : Nat} (w : PR n) : PR n := one Aperture.PRA.Rows.widthCode w
def ltBit {n : Nat} (a b : PR n) : PR n := ltIf a b (constant 1) .zero

def childOK {n : Nat} (w i q j p arity index child : PR n) : PR n :=
  let r := row j w
  let key := pair q (pair arity index)
  allPR [ltBit j i, two canonicalChild p key,eqBit (rq r) (one pred (status p q)),eqBit (ra r) child]

def tailOK {n : Nat} (w i q j tail : PR n) : PR n :=
  let r := row j w
  allPR [ltBit j i,eqBit (rq r) q,eqBit (ra r) tail]

def nilCode {n : Nat} : PR n := inc (pair (constant 3) .zero)
def less {n : Nat} (a b : PR n) : PR n := two addressComparePR a b

def expTailOK {n : Nat} (a : PR n) : PR n :=
  let hd := addrChild₀ a
  let tl := addrChild₁ a
  eqIf tl nilCode (constant 1)
    (andPR (nonzeroBit tl) (andPR (eqBit (addrTag tl) (constant 4))
      (eqIf (addrChild₀ tl) hd (constant 1)
        (nonzeroBit (less (addrChild₀ tl) hd)))))

/-- The row checker uses exactly the independently defined constructor
tags, the actual source-path checker, and earlier row addresses. -/
def localOK : PR 2 :=
  let i : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  let r := row i w
  let q := rq r
  let a := ra r
  let o := ro r
  let tag := one first o
  let t := addrTag a
  let c0 := childOK w i q (ri0 r) (rp0 r)
  let c1 := childOK w i q (ri1 r) (rp1 r)
  andPR (two canonicalTag o q)
    (eqIf tag (constant 1) (eqBit a .zero)
    (eqIf tag (constant 2) (andPR (nonzeroBit a)
      (eqIf t (constant 0) (c0 (constant 2) .zero (addrPayload a))
        (eqIf t (constant 1) (c0 (constant 2) (constant 1) (addrPayload a)) .zero)))
    (eqIf tag (constant 3) (allPR [nonzeroBit a,eqBit t (constant 2),
      c0 (constant 2) (constant 1) (addrChild₀ a), c1 (constant 2) .zero (addrChild₁ a)])
    (eqIf tag (constant 4) (eqIf a nilCode (constant 1)
      (allPR [nonzeroBit a,eqBit t (constant 4),c0 (constant 1) .zero (addrChild₀ a),
        tailOK w i q (ri1 r) (addrChild₁ a),expTailOK a]))
    (eqIf tag (constant 5) (allPR [nonzeroBit a,eqBit t (constant 5),
      c0 (constant 2) (addrChild₀ a) (addrChild₁ a)]) .zero)))))

def badRow : PR 2 := eqIf localOK (constant 1) .zero (constant 1)

def goodWord {n : Nat} (w : PR n) : PR n :=
  eqBit (two (earlierAccept badRow) (width w) w) .zero

/-- A receipt consists of (flat row word, chosen row index). -/
def receiptWord {n : Nat} (r : PR n) : PR n := one first r
def receiptIndex {n : Nat} (r : PR n) : PR n := one second r
def receiptRow {n : Nat} (r : PR n) : PR n := row (receiptIndex r) (receiptWord r)

def validReceipt : PR 2 :=
  let r : PR 2 := .proj 0
  let key : PR 2 := .proj 1
  let w := receiptWord r
  let i := receiptIndex r
  let s := receiptRow r
  allPR [ltBit i (width w),goodWord w,eqBit (rq s) (one first key),eqBit (ra s) (one second key)]

def leastPosition : PR 2 := leastAccept validReceipt

def validPosition (source : Nat) : PR 1 :=
  let r : PR 1 := .proj 0
  two leastPosition r (pair (constant source) (ra (receiptRow r)))

/-- The invalid codes are an initial ordinary numerical block. Each
valid address has exactly its least accepted flat receipt. -/
def paddedPositionBefore (source : Nat) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let va := one (validPosition source) a
  let vb := one (validPosition source) b
  eqIf va (constant 1)
    (eqIf vb (constant 1) (less (ra (receiptRow a)) (ra (receiptRow b))) .zero)
    (eqIf vb (constant 1) (constant 1) (ltBit a b))

end NativeLongAsk.OrderSemantic.TraversalPosition

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.MarkerAddress.Model NativeQuery.RawSourceOrder NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}

def fldM (r : Q B) : Nat → Q B
  | 0 => Aperture.PRA.F r
  | i+1 => fldM (Aperture.PRA.G r) i
def qM (r : Q B) := fldM r 0
def aM (r : Q B) := fldM r 1
def oM (r : Q B) := fldM r 2
def i0M (r : Q B) := fldM r 3
def p0M (r : Q B) := fldM r 4
def i1M (r : Q B) := fldM r 5
def p1M (r : Q B) := fldM r 6
def rowM (i w : Q B) := Aperture.PRA.Rows.slot i w
def widthM (w : Q B) := Aperture.PRA.Rows.width w

theorem fldEval {n : Nat} (r : PR n) (i : Nat) (xs : Fin n→Q B) :
    Aperture.PRA.eval (fld r i) xs = fldM (Aperture.PRA.eval r xs) i := by
  induction i generalizing r with
  | zero => rw [fld,fldM,oneE,fE]
  | succ i ih => rw [fld,fldM,ih,oneE,gE]

theorem rowEval {n : Nat} (i w : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (row i w) xs=rowM (Aperture.PRA.eval i xs) (Aperture.PRA.eval w xs) := by
  unfold row rowM
  rw [headE,twoE,iterE]
  rfl

theorem widthEval {n : Nat} (w : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (width w) xs=widthM (Aperture.PRA.eval w xs) := by
  rw [width,oneE]
  rfl

theorem ltBitEval {n : Nat} (a b : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (ltBit a b) xs=O ↔ Aperture.PRA.eval a xs < Aperture.PRA.eval b xs := by
  unfold ltBit
  rw [ltModel,constantModel,Equations.zero,praLeBridge]
  by_cases h : Aperture.PRA.eval b xs ≤ Aperture.PRA.eval a xs
  · rw [ite_eq_left h]
    exact ⟨fun e=>(Equations.nz _ e.symm).elim,fun lt=>(not_le.mpr lt h).elim⟩
  · rw [ite_eq_right h]
    exact ⟨fun _=>not_le.mp h,fun _=>rfl⟩

theorem allCons {n : Nat} (a : PR n) (as : List (PR n)) (xs : Fin n→Q B) :
    Aperture.PRA.eval (allPR (a::as)) xs=O ↔
      Aperture.PRA.eval a xs=O ∧ Aperture.PRA.eval (allPR as) xs=O := by
  rw [allPR,andModel]
theorem allNil {n : Nat} (xs : Fin n→Q B) :
    Aperture.PRA.eval (allPR ([] : List (PR n))) xs=O := by rw [allPR,numeralModel];rfl

theorem statusEval {n : Nat} (p q : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (status p q) xs=ck sourceI (Aperture.PRA.eval p xs) (Aperture.PRA.eval q xs) := by
  unfold status;rw [twoE];rfl

theorem addrTagEval {n : Nat} (a : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (addrTag a) xs=tag (Aperture.PRA.eval a xs) := by
  rw [addrTag,oneE,oneE,predE,fE];rfl
theorem addrPayloadEval {n : Nat} (a : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (addrPayload a) xs=payload (Aperture.PRA.eval a xs) := by
  rw [addrPayload,oneE,oneE,predE,gE];rfl
theorem child0Eval {n : Nat} (a : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (addrChild₀ a) xs=child0 (Aperture.PRA.eval a xs) := by
  rw [addrChild₀,oneE,addrPayloadEval,fE];rfl
theorem child1Eval {n : Nat} (a : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (addrChild₁ a) xs=child1 (Aperture.PRA.eval a xs) := by
  rw [addrChild₁,oneE,addrPayloadEval,gE];rfl

def ChildData (w i q j p arity index addr : Q B) : Prop :=
  j<i ∧ Child q arity index p ∧ qM (rowM j w)=childTarget q p ∧ aM (rowM j w)=addr

theorem childOKEval {n : Nat} (w i q j p arity index ad : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (childOK w i q j p arity index ad) xs=O ↔
      ChildData (Aperture.PRA.eval w xs) (Aperture.PRA.eval i xs) (Aperture.PRA.eval q xs)
        (Aperture.PRA.eval j xs) (Aperture.PRA.eval p xs) (Aperture.PRA.eval arity xs)
        (Aperture.PRA.eval index xs) (Aperture.PRA.eval ad xs) := by
  unfold childOK ChildData
  simp only [allCons,allNil,and_true,ltBitEval,twoE,pairE,eqBitModel,rq,ra,fldEval,rowEval,oneE,predE,statusEval]
  rfl

def TailData (w i q j t : Q B) : Prop :=
  j<i ∧ qM (rowM j w)=q ∧ aM (rowM j w)=t

theorem tailOKEval {n : Nat} (w i q j t : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (tailOK w i q j t) xs=O ↔
      TailData (Aperture.PRA.eval w xs) (Aperture.PRA.eval i xs) (Aperture.PRA.eval q xs)
        (Aperture.PRA.eval j xs) (Aperture.PRA.eval t xs) := by
  unfold tailOK TailData
  simp only [allCons,allNil,and_true,ltBitEval,eqBitModel,rq,ra,fldEval,rowEval]
  rfl

theorem nilEval {n : Nat} (xs : Fin n→Q B) :
    Aperture.PRA.eval (nilCode : PR n) xs=expNil := by
  unfold nilCode expNil
  rw [incE,pairE,constantModel,Equations.zero]

def ExpTailData (a : Q B) : Prop :=
  child1 a=expNil ∨ (child1 a≠Z ∧ tag (child1 a)=Aperture.PRA.lit 4 ∧
      (child0 (child1 a)=child0 a ∨ Less (child0 (child1 a)) (child0 a)))

theorem expTailEval {n : Nat} (a : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (expTailOK a) xs=O ↔ ExpTailData (Aperture.PRA.eval a xs) := by
  unfold expTailOK ExpTailData
  rw [eqIfModel,nilEval,child1Eval]
  split
  next h => exact ⟨fun _=>Or.inl h,fun _=>constantModel 1 xs⟩
  next h =>
    rw [andModel,andModel,nonzeroModel,eqBitModel,eqIfModel,
      child1Eval,addrTagEval,child1Eval,constantModel,child0Eval,child1Eval,child0Eval]
    rw [constantModel,show (Aperture.PRA.lit 1:Q B)=O from rfl]
    by_cases e:child0 (child1 (Aperture.PRA.eval a xs))=child0 (Aperture.PRA.eval a xs)
    · simp only [ite_eq_left e,ite_true,eq_self,e,true_or, and_true, h,false_or]
    · rw [ite_eq_right e,nonzeroModel]
      simp only [h,e,false_or,less,twoE,child0Eval,child1Eval]
      rfl

#print axioms childOKEval
#print axioms expTailEval
end
end NativeLongAsk.OrderSemantic.TraversalPosition

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.MarkerAddress.Model NativeQuery.RawSourceOrder NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}

def rootTag (r : Q B) := Aperture.PRA.F (oM r)

inductive RowCase (w i : Q B) (r : Q B) : Prop where
  | unit : rootTag r=Aperture.PRA.lit 1 → aM r=Z → RowCase w i r
  | sumLeft : rootTag r=Aperture.PRA.lit 2 → aM r≠Z → tag (aM r)=Z →
      ChildData w i (qM r) (i0M r) (p0M r) (Aperture.PRA.lit 2) Z (payload (aM r)) → RowCase w i r
  | sumRight : rootTag r=Aperture.PRA.lit 2 → aM r≠Z → tag (aM r)=O →
      ChildData w i (qM r) (i0M r) (p0M r) (Aperture.PRA.lit 2) O (payload (aM r)) → RowCase w i r
  | product : rootTag r=Aperture.PRA.lit 3 → aM r≠Z → tag (aM r)=Aperture.PRA.lit 2 →
      ChildData w i (qM r) (i0M r) (p0M r) (Aperture.PRA.lit 2) O (child0 (aM r)) →
      ChildData w i (qM r) (i1M r) (p1M r) (Aperture.PRA.lit 2) Z (child1 (aM r)) → RowCase w i r
  | expNil : rootTag r=Aperture.PRA.lit 4 → aM r=expNil → RowCase w i r
  | expCons : rootTag r=Aperture.PRA.lit 4 → aM r≠Z → tag (aM r)=Aperture.PRA.lit 4 →
      ChildData w i (qM r) (i0M r) (p0M r) O Z (child0 (aM r)) →
      TailData w i (qM r) (i1M r) (child1 (aM r)) →
      ExpTailData (aM r) → RowCase w i r
  | indexed : rootTag r=Aperture.PRA.lit 5 → aM r≠Z → tag (aM r)=Aperture.PRA.lit 5 →
      ChildData w i (qM r) (i0M r) (p0M r) (Aperture.PRA.lit 2) (child0 (aM r)) (child1 (aM r)) → RowCase w i r

theorem proj0Eval (i w : Q B) :
    Aperture.PRA.eval (.proj 0:PR 2) (Aperture.PRA.push i (Aperture.PRA.push w Fin.elim0))=i := by rw [Equations.proj];rfl
theorem proj1Eval (i w : Q B) :
    Aperture.PRA.eval (.proj 1:PR 2) (Aperture.PRA.push i (Aperture.PRA.push w Fin.elim0))=w := by rw [Equations.proj];rfl

theorem localCheck {i w : Q B} (h : at2 localOK i w=O) :
    Tag (qM (rowM i w)) (oM (rowM i w)) ∧ RowCase w i (rowM i w) := by
  unfold localOK at2 at h
  rw [andModel] at h
  refine ⟨?_,?_⟩
  · have e := h.1
    simp only [twoE] at e
    simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at e
    exact e
  have e := h.2
  -- Decompose the exact finite constructor guard.
  simp only [eqIfModel,constantModel,Equations.zero,oneE,fE] at e
  simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at e
  split at e
  next t1 =>
    rw [eqBitModel] at e
    simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at e
    exact .unit t1 e
  next _ =>
    split at e
    next t2 =>
      rw [andModel,nonzeroModel] at e
      obtain ⟨nz,ec⟩ := e
      simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at nz
      simp only [eqIfModel,constantModel,Equations.zero] at ec
      simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at ec
      split at ec
      next st =>
        apply RowCase.sumLeft t2
        · exact nz
        · exact st
        · have h := (childOKEval _ _ _ _ _ _ _ _ _).mp ec
          simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at h
          exact h
      next _ =>
        split at ec
        next st =>
          have h := (childOKEval _ _ _ _ _ _ _ _ _).mp ec
          simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at h
          exact .sumRight t2 nz st h
        next _ => exact False.elim (Equations.nz _ ec.symm)
    next _ =>
      split at e
      next t3 =>
        simp only [allCons,allNil,and_true,nonzeroModel,eqBitModel,childOKEval] at e
        simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at e
        exact .product t3 e.1 e.2.1 e.2.2.1 e.2.2.2
      next _ =>
        split at e
        next t4 =>
          split at e
          next a => exact .expNil t4 a
          next _ =>
            simp only [allCons,allNil,and_true,nonzeroModel,eqBitModel,childOKEval,tailOKEval,expTailEval] at e
            simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at e
            exact .expCons t4 e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2
        next _ =>
          split at e
          next t5 =>
            simp only [allCons,allNil,and_true,nonzeroModel,eqBitModel,childOKEval] at e
            simp only [rq,ra,ro,ri0,rp0,ri1,rp1,fldEval,rowEval,addrTagEval,addrPayloadEval,child0Eval,child1Eval,proj0Eval,proj1Eval,constantModel,Equations.zero,nilEval] at e
            exact .indexed t5 e.1 e.2.1 e.2.2
          next _ => exact False.elim (Equations.nz _ e.symm)

#print axioms localCheck
end
end NativeLongAsk.OrderSemantic.TraversalPosition

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
noncomputable section
variable {B : Base}
attribute [local irreducible] localOK canonicalTag canonicalChild childOK testTag labelScanPR before Less badRow earlierAccept goodWord

def Good (w : Q B) := earlier badRow (widthM w) w=Z

theorem goodEval {n : Nat} (w : PR n) (xs : Fin n→Q B) :
    Aperture.PRA.eval (goodWord w) xs=O ↔ Good (Aperture.PRA.eval w xs) := by
  unfold goodWord Good earlier
  rw [eqBitModel,twoE,widthEval,Equations.zero]

theorem goodRow {w i : Q B} (h : Good w) (hi : i<widthM w) : at2 localOK i w=O := by
  have bad := earlierSound badRow (widthM w) w h i ((praLtBridge _ _).mpr hi)
  by_cases e:at2 localOK i w=O
  · exact e
  exfalso
  apply bad
  unfold badRow at2
  rw [eqIfModel,constantModel]
  exact ite_eq_right e

#print axioms goodRow
end
end NativeLongAsk.OrderSemantic.TraversalPosition

set_option autoImplicit false
set_option maxHeartbeats 60000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
noncomputable section
variable {B : Base}
attribute [local irreducible] localOK canonicalTag canonicalChild childOK testTag labelScanPR before Less badRow earlierAccept goodWord validReceipt

def ReceiptData (r q a : Q B) : Prop :=
  let w := Aperture.PRA.F r
  let i := Aperture.PRA.G r
  i<widthM w ∧ Good w ∧ qM (rowM i w)=q ∧ aM (rowM i w)=a

theorem validReceiptModel (r q a : Q B) :
    at2 validReceipt r (pairN q a)=O ↔ ReceiptData r q a := by
  unfold validReceipt ReceiptData receiptWord receiptIndex receiptRow at2
  rw [allCons,allCons,allCons,allCons]
  rw [ltBitEval,goodEval,eqBitModel,eqBitModel]
  simp only [allNil,and_true,receiptWord,receiptIndex,rq,ra,fldEval,rowEval,widthEval,oneE,fE,gE,proj0Eval,proj1Eval]
  change
    Aperture.PRA.G r<widthM (Aperture.PRA.F r) ∧ Good (Aperture.PRA.F r) ∧
      fldM (rowM (Aperture.PRA.G r) (Aperture.PRA.F r)) 0=Aperture.PRA.F (pairN q a) ∧
      fldM (rowM (Aperture.PRA.G r) (Aperture.PRA.F r)) 1=Aperture.PRA.G (pairN q a) ↔ _
  rw [fstPair,sndPair]
  rfl

#print axioms validReceiptModel
end
end NativeLongAsk.OrderSemantic.TraversalPosition

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.PRA
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
noncomputable section
variable {B : Base}
attribute [local irreducible] localOK canonicalTag canonicalChild childOK testTag labelScanPR before Less badRow earlierAccept goodWord validReceipt

def Valid (q a : Q B) : Prop := ∃ r, at2 validReceipt r (pairN q a)=O
def Family (q a b : Q B) : Prop := Valid q a ∧ Valid q b ∧ Less a b

theorem validRows {q a : Q B} (h : Valid q a) :
    ∃ w i, i<widthM w ∧ Good w ∧ qM (rowM i w)=q ∧ aM (rowM i w)=a := by
  obtain ⟨r,hr⟩ := h
  exact ⟨Aperture.PRA.F r,Aperture.PRA.G r,(validReceiptModel r q a).mp hr⟩

attribute [local irreducible] Good earlier

theorem validOfRow {w i : Q B} (hi : i<widthM w) (hw : Good w) :
    Valid (qM (rowM i w)) (aM (rowM i w)) := by
  refine ⟨pairN w i,(validReceiptModel _ _ _).mpr ?_⟩
  unfold ReceiptData
  rw [fstPair,sndPair]
  exact ⟨hi,hw,rfl,rfl⟩

theorem ChildData.valid {w i q j p arity index a : Q B} (h : ChildData w i q j p arity index a)
    (hi : i<widthM w) (hw : Good w) : Valid (childTarget q p) a := by
  have hv := validOfRow (lt_trans h.1 hi) hw
  rw [h.2.2.1,h.2.2.2] at hv
  exact hv

theorem TailData.valid {w i q j a : Q B} (h : TailData w i q j a)
    (hi : i<widthM w) (hw : Good w) : Valid q a := by
  have hv := validOfRow (lt_trans h.1 hi) hw
  rw [h.2.1,h.2.2] at hv
  exact hv

theorem validSeen : BinaryVisible B Valid := by
  intro Y a q x hr tq tx
  apply someQ
  have h := hr.next .nat
  have r := Term.here B a
  have u := termPRA2 validReceipt r (tq.old.encode tx.old)
  apply (same u (Term.fixed h O)).iffOf
  intro y
  rw [←pairCodeBridge]

theorem familySeen : TernaryVisible B Family :=
  fun hr tq ta tb => Form.conj (validSeen hr tq ta) (Form.conj (validSeen hr tq tb) (lessSeen hr ta tb))

theorem rowAt {q a : Q B} (h : Valid q a) :
    ∃ w i, i<widthM w ∧ Good w ∧ qM (rowM i w)=q ∧ aM (rowM i w)=a ∧
      Tag q (oM (rowM i w)) ∧ RowCase w i (rowM i w) := by
  obtain ⟨w,i,hi,hw,eq,ea⟩ := validRows h
  obtain ⟨ht,hc⟩ := localCheck (goodRow hw hi)
  exact ⟨w,i,hi,hw,eq,ea,eq ▸ ht,hc⟩

#print axioms goodRow
#print axioms validReceiptModel
#print axioms validSeen
#print axioms rowAt
end
end NativeLongAsk.OrderSemantic.TraversalPosition

set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.PRA Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}

def ChildAt (q arity index a : Q B) := ∃ p, Child q arity index p ∧ Valid (childTarget q p) a

theorem ChildData.at {w i q j p arity index a : Q B} (h : ChildData w i q j p arity index a)
    (hi : i<widthM w) (hw : Good w) : ChildAt q arity index a := ⟨p,h.2.1,h.valid hi hw⟩

inductive PositionView (q a : Q B) : Q B → Prop where
  | unit : a=Z → PositionView q a (Aperture.PRA.lit 1)
  | sumLeft : a≠Z → tag a=Z → ChildAt q (Aperture.PRA.lit 2) Z (payload a) →
      PositionView q a (Aperture.PRA.lit 2)
  | sumRight : a≠Z → tag a=O → ChildAt q (Aperture.PRA.lit 2) O (payload a) →
      PositionView q a (Aperture.PRA.lit 2)
  | product : a≠Z → tag a=Aperture.PRA.lit 2 →
      ChildAt q (Aperture.PRA.lit 2) O (child0 a) →
      ChildAt q (Aperture.PRA.lit 2) Z (child1 a) →
      PositionView q a (Aperture.PRA.lit 3)
  | expNil : a=expNil → PositionView q a (Aperture.PRA.lit 4)
  | expCons : a≠Z → tag a=Aperture.PRA.lit 4 →
      ChildAt q O Z (child0 a) → Valid q (child1 a) → ExpTailData a →
      PositionView q a (Aperture.PRA.lit 4)
  | indexed : a≠Z → tag a=Aperture.PRA.lit 5 →
      ChildAt q (Aperture.PRA.lit 2) (child0 a) (child1 a) →
      PositionView q a (Aperture.PRA.lit 5)

theorem positionView {q a : Q B} (h : Valid q a) :
    ∃ o, Tag q o ∧ PositionView q a (Aperture.PRA.F o) := by
  obtain ⟨w,i,hi,hw,eq,ea,ht,hc⟩ := rowAt h
  refine ⟨oM (rowM i w),ht,?_⟩
  rw [←eq,←ea]
  cases hc with
  | unit t e => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 1 from t]; exact .unit e
  | sumLeft t nz ta h => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 2 from t]; exact .sumLeft nz ta (h.at hi hw)
  | sumRight t nz ta h => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 2 from t]; exact .sumRight nz ta (h.at hi hw)
  | product t nz ta h k => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 3 from t]; exact .product nz ta (h.at hi hw) (k.at hi hw)
  | expNil t e => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 4 from t]; exact .expNil e
  | expCons t nz ta h k ex => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 4 from t]; exact .expCons nz ta (h.at hi hw) (k.valid hi hw) ex
  | indexed t nz ta h => rw [show Aperture.PRA.F (oM (rowM i w))=Aperture.PRA.lit 5 from t]; exact .indexed nz ta (h.at hi hw)

theorem positionViewAt {q a o : Q B} (h : Valid q a) (k : Tag q o) :
    PositionView q a (Aperture.PRA.F o) := by
  obtain ⟨p,hp,v⟩ := positionView h
  rw [tagUnique hp k] at v
  exact v

theorem unitView {q a k : Q B} (h : PositionView q a k) (e : k=Aperture.PRA.lit 1) : a=Z := by
  cases h <;> simp only [litEq] at e <;> first | assumption | contradiction

theorem sumView {q a k : Q B} (h : PositionView q a k) (e : k=Aperture.PRA.lit 2) :
    a≠Z ∧ (tag a=Z ∨ tag a=O) ∧ ChildAt q (Aperture.PRA.lit 2) (tag a) (payload a) := by
  cases h <;> try (simp only [litEq] at e; contradiction)
  case sumLeft nz t hc => exact ⟨nz,Or.inl t,t.symm ▸ hc⟩
  case sumRight nz t hc => exact ⟨nz,Or.inr t,t.symm ▸ hc⟩

theorem productView {q a k : Q B} (h : PositionView q a k) (e : k=Aperture.PRA.lit 3) :
    a≠Z ∧ tag a=Aperture.PRA.lit 2 ∧ ChildAt q (Aperture.PRA.lit 2) O (child0 a) ∧
      ChildAt q (Aperture.PRA.lit 2) Z (child1 a) := by
  cases h <;> try (simp only [litEq] at e; contradiction)
  case product nz t hc hd => exact ⟨nz,t,hc,hd⟩

theorem expView {q a k : Q B} (h : PositionView q a k) (e : k=Aperture.PRA.lit 4) :
    a=expNil ∨ (a≠Z ∧ tag a=Aperture.PRA.lit 4 ∧ ChildAt q O Z (child0 a) ∧
      Valid q (child1 a) ∧ ExpTailData a) := by
  cases h <;> try (simp only [litEq] at e; contradiction)
  case expNil hn=>exact Or.inl hn
  case expCons nz t hc hd data=>exact Or.inr ⟨nz,t,hc,hd,data⟩

theorem indexedView {q a k : Q B} (h : PositionView q a k) (e : k=Aperture.PRA.lit 5) :
    a≠Z ∧ tag a=Aperture.PRA.lit 5 ∧ ChildAt q (Aperture.PRA.lit 2) (child0 a) (child1 a) := by
  cases h <;> try (simp only [litEq] at e; contradiction)
  case indexed nz t hc => exact ⟨nz,t,hc⟩

#print axioms positionView
#print axioms positionViewAt
end
end NativeLongAsk.OrderSemantic.TraversalPosition

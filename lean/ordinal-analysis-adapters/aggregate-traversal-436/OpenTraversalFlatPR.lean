import OpenTraversalCheck
import TraversalPositionHost

/-! Literal primitive-recursive flat certificate checker for the
actual open traversal. Existing row layout, tags, path checks and
backward references are preserved; only even atom indices and odd
indexed-sum tags are new. The finite input arity is part of the key. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

attribute [local irreducible] sourceI openCanonicalTag canonicalChild

/-- Input: row index and packed (row word, input arity). -/
def openLocalOK : PR 2 :=
  let i : PR 2 := .proj 0
  let w := one first (.proj 1 : PR 2)
  let k := one second (.proj 1 : PR 2)
  let r := row i w
  let q := rq r
  let a := ra r
  let o := ro r
  let tag := one first o
  let t := addrTag a
  let c0 := childOK w i q (ri0 r) (rp0 r)
  let c1 := childOK w i q (ri1 r) (rp1 r)
  let index := one halfPR (addrChild₀ a)
  let parity := one parityPR (addrChild₀ a)
  NativeLongAsk.FinitePlan.Numeric.andPR (two openCanonicalTag o q)
    (eqIf tag (constant 1) (NativeLongAsk.FinitePlan.Numeric.eqBit a .zero)
    (eqIf tag (constant 2) (NativeLongAsk.FinitePlan.Numeric.andPR (NativeLongAsk.FinitePlan.Numeric.nonzeroBit a)
      (eqIf t (constant 0) (c0 (constant 2) .zero (addrPayload a))
        (eqIf t (constant 1) (c0 (constant 2) (constant 1) (addrPayload a)) .zero)))
    (eqIf tag (constant 3) (NativeLongAsk.FinitePlan.Numeric.allPR [NativeLongAsk.FinitePlan.Numeric.nonzeroBit a,NativeLongAsk.FinitePlan.Numeric.eqBit t (constant 2),
      c0 (constant 2) (constant 1) (addrChild₀ a), c1 (constant 2) .zero (addrChild₁ a)])
    (eqIf tag (constant 4) (eqIf a nilCode (two canonicalChild (rp0 r) (pair q (pair (constant 1) .zero)))
      (NativeLongAsk.FinitePlan.Numeric.allPR [NativeLongAsk.FinitePlan.Numeric.nonzeroBit a,NativeLongAsk.FinitePlan.Numeric.eqBit t (constant 4),c0 (constant 1) .zero (addrChild₀ a),
        tailOK w i q (ri1 r) (addrChild₁ a),expTailOK a]))
    (eqIf tag (constant 5) (NativeLongAsk.FinitePlan.Numeric.allPR [NativeLongAsk.FinitePlan.Numeric.nonzeroBit a,NativeLongAsk.FinitePlan.Numeric.eqBit t (constant 5),
      NativeLongAsk.FinitePlan.Numeric.eqBit parity (constant 1),c0 (constant 2) index (addrChild₁ a)])
    (eqIf tag (constant 6) (NativeLongAsk.FinitePlan.Numeric.allPR [NativeLongAsk.FinitePlan.Numeric.nonzeroBit a,NativeLongAsk.FinitePlan.Numeric.eqBit t (constant 5),
      NativeLongAsk.FinitePlan.Numeric.eqBit parity .zero,NativeLongAsk.FinitePlan.Numeric.eqBit (addrChild₁ a) .zero,ltBit index k]) .zero))))))

def openBadRow : PR 2 := eqIf openLocalOK (constant 1) .zero (constant 1)

def openGoodWord {n : Nat} (w k : PR n) : PR n :=
  NativeLongAsk.FinitePlan.Numeric.eqBit (two (earlierAccept openBadRow) (width w) (pair w k)) .zero

/-- Key: (source, (input arity, structural address)). Receipt layout
remains (flat row word, selected row index). -/
def openValidReceipt : PR 2 :=
  let r : PR 2 := .proj 0
  let key : PR 2 := .proj 1
  let w:=receiptWord r
  let i:=receiptIndex r
  let s:=receiptRow r
  let k:=one first (one second key)
  let a:=one second (one second key)
  NativeLongAsk.FinitePlan.Numeric.allPR [ltBit i (width w),openGoodWord w k,
    NativeLongAsk.FinitePlan.Numeric.eqBit (rq s) (one first key),NativeLongAsk.FinitePlan.Numeric.eqBit (ra s) a]

def openLeastPosition : PR 2 := leastAccept openValidReceipt

def OpenRowH (k w i : Nat) : Prop :=
  let r:=rowH i w
  let q:=qH r
  let a:=aH r
  let tag:=(decode (oH r)).1
  let c0:=ChildDataH w i q (i0H r) (p0H r)
  let c1:=ChildDataH w i q (i1H r) (p1H r)
  test openCanonicalTag (oH r) q=1 ∧
    ((tag=1 ∧ a=0) ∨
     (tag=2 ∧ a≠0 ∧ ((tagH a=0 ∧ c0 2 0 (payloadH a)) ∨ (tagH a=1 ∧ c0 2 1 (payloadH a)))) ∨
     (tag=3 ∧ a≠0 ∧ tagH a=2 ∧ c0 2 1 (headH a) ∧ c1 2 0 (tailH a)) ∨
     (tag=4 ∧ ((a=Address.code .expNil ∧ ChildH q 1 0 (p0H r)) ∨
       (a≠Address.code .expNil ∧ a≠0 ∧ tagH a=4 ∧ c0 1 0 (headH a) ∧ TailDataH w i q (i1H r) (tailH a) ∧ ExpTailH a))) ∨
     (tag=5 ∧ a≠0 ∧ tagH a=5 ∧ headH a%2=1 ∧ c0 2 (headH a/2) (tailH a)) ∨
     (tag=6 ∧ a≠0 ∧ tagH a=5 ∧ headH a%2=0 ∧ tailH a=0 ∧ headH a/2<k))

theorem openRowExact (k i w : Nat) : test openLocalOK i (encode w k)=1 ↔ OpenRowH k w i := by
  unfold test openLocalOK OpenRowH
  simp only [andTrue,runTwo,runEq,runOne,runFirst,runSecond,decoded,runConstant,proj0Host,proj1Host,rq,ra,ro,ri0,rp0,ri1,rp1,
    fieldEval,TraversalPositionHost.rowEval,allConsHost,allNilHost,and_true,eqBitTrue,nonzeroTrue,tagEval,payloadEval,headEval,tailEval,
    childEval,tailOKHost,expTailHost,nilCode,runInc,runPair,ltBitHost,parityPR_correct,halfPR_correct,
    show (PR.zero : PR 2).eval (cons i (cons (encode w k) Fin.elim0))=0 from rfl,
    qH,aH,oH,i0H,p0H,i1H,p1H]
  let t := (decode (field (rowH i w) 2)).1
  have ht : t=1∨t=2∨t=3∨t=4∨t=5∨t=6∨(t≠1∧t≠2∧t≠3∧t≠4∧t≠5∧t≠6) := by omega
  change test openCanonicalTag (field (rowH i w) 2) (field (rowH i w) 0)=1 ∧ _ ↔ _
  rcases ht with h|h|h|h|h|h|h
  all_goals simp only [show (decode (field (rowH i w) 2)).1=t from rfl,h,Nat.reduceEqDiff,eq_self,ite_true,ite_false,
    true_and,false_and,false_or,or_false,ne_eq]
  all_goals try simp only [andTrue,runEq,runOne,runFirst,runSecond,decoded,runConstant,proj0Host,proj1Host,allConsHost,allNilHost,and_true,eqBitTrue,nonzeroTrue,tagEval,payloadEval,headEval,tailEval,childEval,tailOKHost,expTailHost,fieldEval,TraversalPositionHost.rowEval,ltBitHost,parityPR_correct,halfPR_correct,
    show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
  all_goals try rfl
  · by_cases x:tagH (field (rowH i w) 1)=0
    · have y : tagH (field (rowH i w) 1)≠1 := by omega
      simp [x,y,childEval,runConstant,proj0Host,proj1Host,payloadEval,fieldEval,TraversalPositionHost.rowEval,runOne,runFirst,decoded,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
    · by_cases y:tagH (field (rowH i w) 1)=1 <;> simp [x,y,childEval,runConstant,proj0Host,proj1Host,payloadEval,fieldEval,TraversalPositionHost.rowEval,runOne,runFirst,decoded,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
  · by_cases x : field (rowH i w) 1=Address.code .expNil
    · simp [x,Address.code,ChildH,childKey,runTwo,runPair,runConstant,runOne,runFirst,decoded,proj0Host,proj1Host,fieldEval,TraversalPositionHost.rowEval,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
    · simp [x,show (encode 3 0+1)=Address.code .expNil from rfl,allConsHost,allNilHost,and_true,eqBitTrue,nonzeroTrue,tagEval,childEval,tailOKHost,expTailHost,headEval,tailEval,fieldEval,TraversalPositionHost.rowEval,runConstant,proj0Host,proj1Host,runOne,runFirst,decoded,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]

#print axioms openRowExact

def OpenGoodH (k w : Nat) : Prop := ∀ i<(unpack w).length,OpenRowH k w i

theorem openGoodHost (w k : Nat) : test (openGoodWord (.proj 0) (.proj 1)) w k=1 ↔ OpenGoodH k w := by
  unfold test openGoodWord OpenGoodH
  rw [eqBitTrue,runTwo,TraversalPositionHost.widthEval,runPair]
  change test (earlierAccept openBadRow) (unpack w).length (encode w k)=0 ↔ _
  rw [earlierAcceptExact]
  have bad : ∀ i,test openBadRow i (encode w k)=1 ↔ test openLocalOK i (encode w k)≠1 := by
    intro i
    unfold openBadRow test
    rw [runEq,runConstant]
    change (if test openLocalOK i (encode w k)=1 then 0 else 1)=1 ↔ _
    by_cases e : test openLocalOK i (encode w k)=1
    · rw [ite_eq_left e];simp [e];exact e
    · rw [ite_eq_right e];simp [e];exact e
  by_cases h : ∃ j<(unpack w).length,test openBadRow j (encode w k)=1
  · rw [ite_eq_left h]
    obtain ⟨j,hj,hb⟩:=h
    simp only [Nat.one_ne_zero,false_iff]
    intro good
    exact (bad j).mp hb ((openRowExact k j w).mpr (good j hj))
  · rw [ite_eq_right h]
    simp only [true_iff]
    intro j hj
    apply (openRowExact k j w).mp
    by_cases yes : test openLocalOK j (encode w k)=1
    · exact yes
    · exact (h ⟨j,hj,(bad j).mpr yes⟩).elim

def OpenReceiptH (k r q a : Nat) : Prop :=
  let w:=(decode r).1
  let i:=(decode r).2
  i<(unpack w).length ∧ OpenGoodH k w ∧ qH (rowH i w)=q ∧ aH (rowH i w)=a

theorem openReceiptExact (k r q a : Nat) :
    test openValidReceipt r (encode q (encode k a))=1 ↔ OpenReceiptH k r q a := by
  unfold test openValidReceipt OpenReceiptH
  simp only [allConsHost,allNilHost,and_true,ltBitHost,eqBitTrue,receiptWord,receiptIndex,receiptRow,
    runOne,runFirst,runSecond,proj0Host,proj1Host,decoded,TraversalPositionHost.widthEval,rq,ra,fieldEval,TraversalPositionHost.rowEval]
  have e : (openGoodWord (one first (.proj 0:PR 2)) (one first (one second (.proj 1)))).eval
      (cons r (cons (encode q (encode k a)) Fin.elim0)) =
      test (openGoodWord (.proj 0) (.proj 1)) (decode r).1 k := by
    unfold openGoodWord test
    simp only [NativeLongAsk.FinitePlan.Numeric.eqBit,runEq,runConstant,runTwo,TraversalPositionHost.widthEval,runPair,runOne,runFirst,runSecond,proj0Host,proj1Host,decoded]
    rfl
  rw [e,openGoodHost]
  rfl

#print axioms openReceiptExact
end NativeLongAsk.OrderSemantic.OpenAggregate

import TraversalPositionReceipt
import TraversalObservationReceipts
import OrdinalAnalysisAdaptersAggregate436.AddressValidityPR
import OrdinalAnalysisAdaptersAggregate436.ErasedAddresses

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk.OrderSemantic.TraversalPath
open NativeLongAsk.OrderSemantic.TraversalPosition
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric
attribute [local irreducible] sourceI rawMacro canonicalTag canonicalChild tagNumeralPR labelScanPR validReceipt badRow

def field (r : Nat) : Nat → Nat
  | 0 => (decode r).1
  | k+1 => field (decode r).2 k
def qH (r : Nat) := field r 0
def aH (r : Nat) := field r 1
def oH (r : Nat) := field r 2
def i0H (r : Nat) := field r 3
def p0H (r : Nat) := field r 4
def i1H (r : Nat) := field r 5
def p1H (r : Nat) := field r 6
def rowH (i w : Nat) := (unpack w)[i]?.getD 0
def tagH (a : Nat) := (decode (a-1)).1
def payloadH (a : Nat) := (decode (a-1)).2
def headH (a : Nat) := (decode (payloadH a)).1
def tailH (a : Nat) := (decode (payloadH a)).2

theorem fieldEval {n : Nat} (r : PR n) (i : Nat) (xs : Fin n→Nat) :
    (fld r i).eval xs=field (r.eval xs) i := by
  induction i generalizing r with
  | zero=>rw [fld,field,runOne,runFirst]
  | succ i ih=>rw [fld,field,ih,runOne,runSecond]

theorem rowEval {n : Nat} (i w : PR n) (xs : Fin n→Nat) :
    (row i w).eval xs=rowH (i.eval xs) (w.eval xs) := by
  unfold row rowH
  rw [runHd,runTwo]
  have e := dropCode (i.eval xs) (unpack (w.eval xs))
  rw [pack_unpack] at e
  rw [e,headPack]
  cases h : (unpack (w.eval xs)).drop (i.eval xs) with
  | nil =>
    have h0 : ((unpack (w.eval xs)).drop (i.eval xs))[0]?=none := by simp [h]
    simpa [List.getElem?_drop] using congrArg (Option.getD · 0) h0.symm
  | cons a as =>
    have h0 : ((unpack (w.eval xs)).drop (i.eval xs))[0]?=some a := by simp [h]
    simpa [List.getElem?_drop] using congrArg (Option.getD · 0) h0.symm

theorem widthEval {n : Nat} (w : PR n) (xs : Fin n→Nat) :
    (width w).eval xs=(unpack (w.eval xs)).length := by
  rw [width,runOne]
  change Aperture.PRA.Rows.width (w.eval xs)=_
  rw [←widthPack,pack_unpack]

theorem tagEval {n : Nat} (a : PR n) (xs : Fin n→Nat) : (addrTag a).eval xs=tagH (a.eval xs) := by
  simp only [addrTag,runOne,runFirst,runPred,tagH]
theorem payloadEval {n : Nat} (a : PR n) (xs : Fin n→Nat) : (addrPayload a).eval xs=payloadH (a.eval xs) := by
  simp only [addrPayload,runOne,runSecond,runPred,payloadH]
theorem headEval {n : Nat} (a : PR n) (xs : Fin n→Nat) : (addrChild₀ a).eval xs=headH (a.eval xs) := by
  rw [addrChild₀,runOne,runFirst,payloadEval];rfl
theorem tailEval {n : Nat} (a : PR n) (xs : Fin n→Nat) : (addrChild₁ a).eval xs=tailH (a.eval xs) := by
  rw [addrChild₁,runOne,runSecond,payloadEval];rfl

theorem ltBitHost {n : Nat} (a b : PR n) (xs : Fin n→Nat) : (ltBit a b).eval xs=1 ↔ a.eval xs<b.eval xs := by
  unfold ltBit;rw [runLt,runConstant];split <;> simp_all [PR.eval]

def ChildH (q arity n p : Nat) := test canonicalChild p (childKey q arity n)=1
def targetH (q p : Nat) := test (checkStatusPR sourceI) p q - 1

def ChildDataH (w i q j p arity n a : Nat) :=
  j<i ∧ ChildH q arity n p ∧ qH (rowH j w)=targetH q p ∧ aH (rowH j w)=a

theorem childEval {n : Nat} (w i q j p arity idx a : PR n) (xs : Fin n→Nat) :
    (childOK w i q j p arity idx a).eval xs=1 ↔
      ChildDataH (w.eval xs) (i.eval xs) (q.eval xs) (j.eval xs) (p.eval xs) (arity.eval xs) (idx.eval xs) (a.eval xs) := by
  unfold childOK ChildDataH ChildH targetH childKey
  simp only [allConsHost,allNilHost,and_true,ltBitHost,runPair,runTwo,runOne,runPred,eqBitTrue,
    rq,ra,fieldEval,rowEval,TraversalPath.status,qH,aH]

def TailDataH (w i q j a : Nat) := j<i ∧ qH (rowH j w)=q ∧ aH (rowH j w)=a

theorem tailOKHost {n : Nat} (w i q j a : PR n) (xs : Fin n→Nat) :
    (tailOK w i q j a).eval xs=1 ↔ TailDataH (w.eval xs) (i.eval xs) (q.eval xs) (j.eval xs) (a.eval xs) := by
  unfold tailOK TailDataH
  simp only [allConsHost,allNilHost,and_true,ltBitHost,eqBitTrue,rq,ra,fieldEval,rowEval]
  rfl

def ExpTailH (a : Nat) :=
  tailH a=Address.code .expNil ∨ (tailH a≠0 ∧ tagH (tailH a)=4 ∧
    (headH (tailH a)=headH a ∨ test addressComparePR (headH (tailH a)) (headH a)≠0))

theorem expTailHost {n : Nat} (a : PR n) (xs : Fin n→Nat) :
    (expTailOK a).eval xs=1 ↔ ExpTailH (a.eval xs) := by
  unfold expTailOK ExpTailH nilCode
  rw [runEq,tailEval,runInc,runPair,runConstant]
  change (if tailH (a.eval xs)=Address.code .expNil then _ else _)=1 ↔ _
  split
  next h=>simp [h,runConstant]
  next h=>
    rw [andTrue,andTrue,nonzeroTrue,eqBitTrue,runEq,runConstant,tailEval,tagEval,tailEval,
      headEval,tailEval,headEval]
    by_cases he:headH (tailH (a.eval xs))=headH (a.eval xs)
    · simp [he,h,runConstant]
    · rw [ite_eq_right he,nonzeroTrue]
      simp only [h,he,false_or,less,runTwo,headEval,tailEval]

def RowCaseH (w i : Nat) : Prop :=
  let r := rowH i w
  let q := qH r
  let a := aH r
  let k := (decode (oH r)).1
  let c0 := ChildDataH w i q (i0H r) (p0H r)
  let c1 := ChildDataH w i q (i1H r) (p1H r)
  test canonicalTag (oH r) q=1 ∧
    ((k=1 ∧ a=0) ∨
     (k=2 ∧ a≠0 ∧ ((tagH a=0 ∧ c0 2 0 (payloadH a)) ∨
       (tagH a=1 ∧ c0 2 1 (payloadH a)))) ∨
     (k=3 ∧ a≠0 ∧ tagH a=2 ∧ c0 2 1 (headH a) ∧ c1 2 0 (tailH a)) ∨
     (k=4 ∧ (a=Address.code .expNil ∨ (a≠0 ∧ tagH a=4 ∧ c0 1 0 (headH a) ∧
       TailDataH w i q (i1H r) (tailH a) ∧ ExpTailH a))) ∨
     (k=5 ∧ a≠0 ∧ tagH a=5 ∧ c0 2 (headH a) (tailH a)))

theorem rowCaseExact (i w : Nat) : test localOK i w=1 ↔ RowCaseH w i := by
  unfold test localOK RowCaseH
  simp only [andTrue,runTwo,runEq,runOne,runFirst,runConstant,proj0Host,proj1Host,rq,ra,ro,ri0,rp0,ri1,rp1,
    fieldEval,rowEval,allConsHost,allNilHost,and_true,eqBitTrue,nonzeroTrue,tagEval,payloadEval,headEval,tailEval,
    childEval,tailOKHost,expTailHost,nilCode,runInc,runPair,
    show (PR.zero : PR 2).eval (cons i (cons w Fin.elim0))=0 from rfl,
    qH,aH,oH,i0H,p0H,i1H,p1H]
  let k := (decode (field (rowH i w) 2)).1
  have ks : k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ (k≠1 ∧ k≠2 ∧ k≠3 ∧ k≠4 ∧ k≠5) := by omega
  change test canonicalTag (field (rowH i w) 2) (field (rowH i w) 0)=1 ∧ _ ↔ _
  rcases ks with h|h|h|h|h|h
  all_goals simp only [show (decode (field (rowH i w) 2)).1=k from rfl,h,Nat.reduceEqDiff,eq_self,ite_true,ite_false,
    true_and,false_and,false_or,or_false,ne_eq]
  all_goals try simp only [andTrue,runEq,runOne,runConstant,proj0Host,proj1Host,allConsHost,allNilHost,and_true,eqBitTrue,nonzeroTrue,tagEval,payloadEval,headEval,tailEval,childEval,tailOKHost,expTailHost,fieldEval,rowEval,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
  all_goals try rfl
  · by_cases x:tagH (field (rowH i w) 1)=0
    · have y : tagH (field (rowH i w) 1)≠1 := by omega
      simp [x,y,childEval,runConstant,proj0Host,proj1Host,payloadEval,fieldEval,rowEval,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
    · by_cases y:tagH (field (rowH i w) 1)=1 <;> simp [x,y,childEval,runConstant,proj0Host,proj1Host,payloadEval,fieldEval,rowEval,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]
  · change (_ ∧ (if field (rowH i w) 1=Address.code .expNil then 1 else _) = 1) ↔ _
    by_cases x:field (rowH i w) 1=Address.code .expNil
    · simp only [x,ite_true,eq_self,true_or,and_true]
    · simp only [x,ite_false,false_or,allConsHost,allNilHost,and_true,eqBitTrue,nonzeroTrue,tagEval,childEval,tailOKHost,expTailHost,headEval,tailEval,fieldEval,rowEval,runConstant,proj0Host,proj1Host,show ∀ xs : Fin 2→Nat, (PR.zero:PR 2).eval xs=0 from fun _=>rfl]


def GoodH (w : Nat) : Prop := ∀ i<(unpack w).length, RowCaseH w i

theorem goodHost (w : Nat) : unary (goodWord (.proj 0)) w=1 ↔ GoodH w := by
  unfold unary goodWord GoodH
  rw [eqBitTrue,runTwo,widthEval]
  change test (earlierAccept badRow) (unpack w).length w=0 ↔ _
  rw [earlierAcceptExact]
  have bad : ∀ i, test badRow i w=1 ↔ test localOK i w≠1 := by
    intro i
    unfold badRow test
    rw [runEq,runConstant]
    change (if test localOK i w=1 then 0 else 1)=1 ↔ _
    by_cases h:test localOK i w=1
    · rw [ite_eq_left h]; simp [h]; exact h
    · rw [ite_eq_right h]; simp [h]; exact h
  by_cases h : ∃ k<(unpack w).length,test badRow k w=1
  · rw [ite_eq_left h]
    obtain ⟨k,hk,hb⟩ := h
    simp only [Nat.one_ne_zero,false_iff]
    intro good
    exact (bad k).mp hb ((rowCaseExact k w).mpr (good k hk))
  · rw [ite_eq_right h]
    simp only [true_iff]
    intro i hi
    apply (rowCaseExact i w).mp
    by_cases yes : test localOK i w=1
    · exact yes
    · exact (h ⟨i,hi,(bad i).mpr yes⟩).elim

def ReceiptH (r q a : Nat) : Prop :=
  let w := (decode r).1
  let i := (decode r).2
  i<(unpack w).length ∧ GoodH w ∧ qH (rowH i w)=q ∧ aH (rowH i w)=a

theorem receiptExact (r q a : Nat) : test validReceipt r (encode q a)=1 ↔ ReceiptH r q a := by
  unfold test validReceipt ReceiptH
  simp only [allConsHost,allNilHost,and_true,ltBitHost,eqBitTrue,receiptWord,receiptIndex,receiptRow,
    runOne,runFirst,runSecond,proj0Host,proj1Host,decoded,widthEval,rq,ra,fieldEval,rowEval]
  -- the only non-local clause is precisely the bounded all-rows validator
  have e : (goodWord (one first (.proj 0:PR 2))).eval (cons r (cons (encode q a) Fin.elim0)) =
      unary (goodWord (.proj 0)) (decode r).1 := by
    unfold goodWord unary
    simp only [NativeLongAsk.FinitePlan.Numeric.eqBit,runEq,runConstant,runTwo,widthEval,runOne,runFirst,proj0Host,
      PR.eval,cons,Fin.cases_zero]
    split <;> rfl
  rw [e,goodHost]
  rfl

#print axioms rowCaseExact
#print axioms goodHost
#print axioms receiptExact

#print axioms childEval
#print axioms expTailHost
end NativeLongAsk.OrderSemantic.TraversalPositionHost

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.TraversalPositionHost
open NativeLongAsk NativeLongAsk.OrderSemantic.TraversalPathHost
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.TraversalPosition
open NativeQuery.NativeAnnotationErasure Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB
open NativeQuery.RawSourceOrder NativeLongAsk.ReceiptProofPlan.Numeric
open OrdinalAnalysis

def mkRow (q a o i0 p0 i1 p1 : Nat) : Nat :=
  encode q (encode a (encode o (encode i0 (encode p0 (encode i1 (encode p1 0))))))

theorem mkRowFields (q a o i0 p0 i1 p1 : Nat) :
    qH (mkRow q a o i0 p0 i1 p1)=q ∧
    aH (mkRow q a o i0 p0 i1 p1)=a ∧
    oH (mkRow q a o i0 p0 i1 p1)=o ∧
    i0H (mkRow q a o i0 p0 i1 p1)=i0 ∧
    p0H (mkRow q a o i0 p0 i1 p1)=p0 ∧
    i1H (mkRow q a o i0 p0 i1 p1)=i1 ∧
    p1H (mkRow q a o i0 p0 i1 p1)=p1 := by
  simp [qH,aH,oH,i0H,p0H,i1H,p1H,mkRow,field,decoded]

def Prefix (w w' : List Nat) := ∃ extra,w'=w++extra
theorem Prefix.refl (w : List Nat) : Prefix w w := ⟨[],by simp⟩
theorem Prefix.trans {u v w : List Nat} (hu : Prefix u v) (hv : Prefix v w) : Prefix u w := by
  obtain ⟨a,rfl⟩ := hu
  obtain ⟨b,rfl⟩ := hv
  exact ⟨a++b,by simp⟩
theorem Prefix.length {w w' : List Nat} (h : Prefix w w') : w.length≤w'.length := by
  obtain ⟨a,rfl⟩:=h
  simp
theorem Prefix.get {w w' : List Nat} (h : Prefix w w') {i : Nat} (hi : i<w.length) :
    rowH i (pack w')=rowH i (pack w) := by
  obtain ⟨a,rfl⟩ := h
  unfold rowH
  rw [unpack_pack,unpack_pack,List.getElem?_append_left hi]

theorem childPrefix {w w' : List Nat} (h : Prefix w w') {i q j p arity n a : Nat}
    (hi : i≤w.length) (hc : ChildDataH (pack w) i q j p arity n a) :
    ChildDataH (pack w') i q j p arity n a := by
  unfold ChildDataH at *
  rw [h.get (Nat.lt_of_lt_of_le hc.1 hi)]
  exact hc

theorem tailPrefix {w w' : List Nat} (h : Prefix w w') {i q j a : Nat}
    (hi : i≤w.length) (hc : TailDataH (pack w) i q j a) :
    TailDataH (pack w') i q j a := by
  unfold TailDataH at *
  rw [h.get (Nat.lt_of_lt_of_le hc.1 hi)]
  exact hc

theorem rowPrefix {w w' : List Nat} (h : Prefix w w') {i : Nat} (hi : i<w.length)
    (hr : RowCaseH (pack w) i) : RowCaseH (pack w') i := by
  unfold RowCaseH at *
  dsimp only at *
  rw [h.get hi]
  refine ⟨hr.1,?_⟩
  rcases hr.2 with ha|ha|ha|ha|ha
  · exact .inl ha
  · refine .inr (.inl ⟨ha.1,ha.2.1,?_⟩)
    rcases ha.2.2 with hc|hc
    · exact .inl ⟨hc.1,childPrefix h (Nat.le_of_lt hi) hc.2⟩
    · exact .inr ⟨hc.1,childPrefix h (Nat.le_of_lt hi) hc.2⟩
  · exact .inr (.inr (.inl ⟨ha.1,ha.2.1,ha.2.2.1,
      childPrefix h (Nat.le_of_lt hi) ha.2.2.2.1,
      childPrefix h (Nat.le_of_lt hi) ha.2.2.2.2⟩))
  · refine .inr (.inr (.inr (.inl ⟨ha.1,?_⟩)))
    rcases ha.2 with hn|hc
    · exact .inl hn
    · exact .inr ⟨hc.1,hc.2.1,childPrefix h (Nat.le_of_lt hi) hc.2.2.1,
        tailPrefix h (Nat.le_of_lt hi) hc.2.2.2.1,hc.2.2.2.2⟩
  · exact .inr (.inr (.inr (.inr ⟨ha.1,ha.2.1,ha.2.2.1,
      childPrefix h (Nat.le_of_lt hi) ha.2.2.2⟩)))

theorem rowLast (w : List Nat) (r : Nat) : rowH w.length (pack (w++[r]))=r := by
  simp [rowH,unpack_pack,List.getElem?_append_right (Nat.le_refl _)]

theorem goodAppend {w : List Nat} {r : Nat} (h : GoodH (pack w))
    (hr : RowCaseH (pack (w++[r])) w.length) : GoodH (pack (w++[r])) := by
  intro i hi
  rw [unpack_pack,List.length_append,List.length_singleton] at hi
  by_cases il:i<w.length
  · exact rowPrefix ⟨[r],rfl⟩ il (h i (by rwa [unpack_pack]))
  · have e : i=w.length := by omega
    simpa [e] using hr

structure Entry (w : List Nat) (q a : Nat) where
  index : Nat
  bound : index<w.length
  source : qH (rowH index (pack w))=q
  address : aH (rowH index (pack w))=a

def Entry.lift {w w' : List Nat} {q a : Nat} (e : Entry w q a) (h : Prefix w w') :
    Entry w' q a := ⟨e.index,Nat.lt_of_lt_of_le e.bound h.length,by rw [h.get e.bound,e.source],by rw [h.get e.bound,e.address]⟩

def lastEntry (w : List Nat) (q a o i0 p0 i1 p1 : Nat) : Entry (w++[mkRow q a o i0 p0 i1 p1]) q a :=
  ⟨w.length,by simp,by rw [rowLast]; exact (mkRowFields q a o i0 p0 i1 p1).1,
    by rw [rowLast]; exact (mkRowFields q a o i0 p0 i1 p1).2.1⟩

def Extend (w : List Nat) (q a : Nat) : Prop :=
  ∃ w', Prefix w w' ∧ GoodH (pack w') ∧ Nonempty (Entry w' q a)

theorem extendAppend {w : List Nat} (q a o i0 p0 i1 p1 : Nat)
    (h : GoodH (pack w))
    (hr : RowCaseH (pack (w++[mkRow q a o i0 p0 i1 p1])) w.length) :
    Extend w q a :=
  ⟨_,⟨_,rfl⟩,goodAppend h hr,⟨lastEntry w q a o i0 p0 i1 p1⟩⟩

theorem Entry.child {w : List Nat} {q a p arity n : Nat}
    (e : Entry w (targetH q p) a) (hp : ChildH q arity n p) :
    ChildDataH (pack w) w.length q e.index p arity n a :=
  ⟨e.bound,hp,e.source,e.address⟩

theorem Entry.tail {w : List Nat} {q a : Nat} (e : Entry w q a) :
    TailDataH (pack w) w.length q e.index a := ⟨e.bound,e.source,e.address⟩


theorem extendRow {w : List Nat} (q a o i0 p0 i1 p1 : Nat) (h : GoodH (pack w))
    (ht : test canonicalTag o q=1)
    (hr : let k := (decode o).1
      let c0 := ChildDataH (pack w) w.length q i0 p0
      let c1 := ChildDataH (pack w) w.length q i1 p1
      (k=1 ∧ a=0) ∨
      (k=2 ∧ a≠0 ∧ ((tagH a=0 ∧ c0 2 0 (payloadH a)) ∨ (tagH a=1 ∧ c0 2 1 (payloadH a)))) ∨
      (k=3 ∧ a≠0 ∧ tagH a=2 ∧ c0 2 1 (headH a) ∧ c1 2 0 (tailH a)) ∨
      (k=4 ∧ (a=Address.code .expNil ∨ (a≠0 ∧ tagH a=4 ∧ c0 1 0 (headH a) ∧
        TailDataH (pack w) w.length q i1 (tailH a) ∧ ExpTailH a))) ∨
      (k=5 ∧ a≠0 ∧ tagH a=5 ∧ c0 2 (headH a) (tailH a))) : Extend w q a := by
  apply extendAppend q a o i0 p0 i1 p1 h
  unfold RowCaseH
  dsimp only
  rw [rowLast]
  obtain ⟨eq,ea,eo,ei0,ep0,ei1,ep1⟩ := mkRowFields q a o i0 p0 i1 p1
  rw [eq,ea,eo,ei0,ep0,ei1,ep1]
  refine ⟨ht,?_⟩
  have hx : Prefix w (w++[mkRow q a o i0 p0 i1 p1]) := ⟨_,rfl⟩
  dsimp only at hr
  rcases hr with ha|ha|ha|ha|ha
  · exact .inl ha
  · refine .inr (.inl ⟨ha.1,ha.2.1,?_⟩)
    rcases ha.2.2 with hc|hc
    · exact .inl ⟨hc.1,childPrefix hx (Nat.le_refl _) hc.2⟩
    · exact .inr ⟨hc.1,childPrefix hx (Nat.le_refl _) hc.2⟩
  · exact .inr (.inr (.inl ⟨ha.1,ha.2.1,ha.2.2.1,
      childPrefix hx (Nat.le_refl _) ha.2.2.2.1,
      childPrefix hx (Nat.le_refl _) ha.2.2.2.2⟩))
  · refine .inr (.inr (.inr (.inl ⟨ha.1,?_⟩)))
    rcases ha.2 with hn|hc
    · exact .inl hn
    · exact .inr ⟨hc.1,hc.2.1,childPrefix hx (Nat.le_refl _) hc.2.2.1,
        tailPrefix hx (Nat.le_refl _) hc.2.2.2.1,hc.2.2.2.2⟩
  · exact .inr (.inr (.inr (.inr ⟨ha.1,ha.2.1,ha.2.2.1,
      childPrefix hx (Nat.le_refl _) ha.2.2.2⟩)))

theorem extendRealChild {w : List Nat} {t : Term} {v u : SValue} {a : Address} {arity n : Nat}
    (ht : TraversalPathHost.Realizes t v) (hc : ChildOf v (childLabels arity n) u)
    (build : ∀ w' : List Nat, GoodH (pack w') → ∀ s : Term, TraversalPathHost.Realizes s u → Extend w' (code s) a.code)
    (hw : GoodH (pack w)) :
    ∃ w' p, Prefix w w' ∧ GoodH (pack w') ∧ ChildH (code t) arity n p ∧
      Nonempty (Entry w' (targetH (code t) p) a.code) := by
  obtain ⟨p,hp⟩ := childCanonicalExists t v u arity n ht hc
  obtain ⟨s,es,hs⟩ := childCorrect ht hc hp
  obtain ⟨w',hpre,hg,he⟩ := build w hw s hs
  rw [es] at he
  exact ⟨w',p,hpre,hg,hp,he⟩

theorem noninc {v : Value} {A : RelationalOrder.{0}} (h : Meaning v A)
    {a b : Address} (ha : Admits v a) (hb : Admits v b) (hn : Address.before a b=false) :
    b=a ∨ Address.before b a=true := by
  let e := Classical.choice h.addressRep
  rcases (e.order.total ⟨a,ha⟩ ⟨b,hb⟩) with eq|lt|gt
  · exact .inl (congrArg Subtype.val eq).symm
  · change Address.before a b=true at lt
    rw [hn] at lt
    contradiction
  · exact .inr gt

#print axioms rowPrefix
#print axioms goodAppend
end NativeLongAsk.OrderSemantic.TraversalPositionHost

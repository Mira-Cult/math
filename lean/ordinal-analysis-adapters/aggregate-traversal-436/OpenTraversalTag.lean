import OpenTraversalReceipts
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk NativeLazyReceipt NativeQuery.NativeAnnotationErasure
open OrderTraversalShape TraversalTraceHost TraversalPathHost TraversalPath
open NativeLongAsk.ReceiptProofPlan.Numeric NativeQuery.RawSourceOrder
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch Aperture.MarkerAddress

attribute [local irreducible] sourceI labelScanPR tagNumeralPR

/-- The sole new observation is terminal tag 6, which has no replies. -/
def openTestTag {n : Nat} (tag v labels : PR n) : PR n :=
  eqIf tag (constant 6) (NativeLongAsk.FinitePlan.Numeric.andPR (NativeLongAsk.FinitePlan.Numeric.eqBit labels .zero) (one (tagNumeralPR 6) v))
    (testTag tag v labels)

def openTagAccept : PR 2 :=
  let o : PR 2 := .proj 0
  let q : PR 2 := .proj 1
  let p := one second o
  let k := status p q
  NativeLongAsk.FinitePlan.Numeric.andPR (NativeLongAsk.FinitePlan.Numeric.nonzeroBit k) (openTestTag (one first o) (one pred k) (one labelScanPR p))

def openCanonicalTag : PR 2 := leastAccept openTagAccept

def openTagReplies (k : Nat) : List Nat := if k≤1 ∨ k=6 then [] else [0]

theorem openTestTagExact {n : Nat} (tag v labels : PR n) (xs : Fin n→Nat) :
    (openTestTag tag v labels).eval xs=1 ↔ tag.eval xs≤6 ∧
      unary (tagNumeralPR (tag.eval xs)) (v.eval xs)=1 ∧
      labels.eval xs=pack ((openTagReplies (tag.eval xs)).map (fun n=>labelCode (some n))) := by
  unfold openTestTag
  rw [runEq,runConstant]
  by_cases he : tag.eval xs=6
  · rw [ite_eq_left he,andTrue,eqBitTrue,runOne,he]
    simp [openTagReplies,pack]
    constructor
    · rintro ⟨h,k⟩;exact ⟨k,h⟩
    · rintro ⟨k,h⟩;exact ⟨h,k⟩
  · rw [ite_eq_right he,testTagExact]
    have hr : tag.eval xs≤5 ↔ tag.eval xs≤6 := by omega
    rw [hr]
    by_cases h : tag.eval xs≤1 <;> simp [openTagReplies,h,he]

def openTagRecordData (q o : Nat) : Prop :=
  let k:=(decode o).1
  let p:=(decode o).2
  let s:=test (checkStatusPR sourceI) p q
  s≠0 ∧ k≤6 ∧ unary (tagNumeralPR k) (s-1)=1 ∧
    unary labelScanPR p=pack ((openTagReplies k).map (fun n=>labelCode (some n)))

theorem openTagRecordExact (q o : Nat) :
    test openTagAccept o q=1 ↔ openTagRecordData q o := by
  unfold test openTagAccept openTagRecordData
  rw [andTrue,nonzeroTrue,openTestTagExact]
  simp only [TraversalPath.status,runTwo,runOne,runFirst,runSecond,runPred,proj0Host,proj1Host]

theorem Shape.tagRepliesExact (s : Shape) : s.tagReplies=openTagReplies s.tag := by
  cases s <;> rfl

theorem Shape.tagRange (s : Shape) : s.tag≤6 := by cases s <;> simp [Shape.tag]

theorem Shape.tagRepliesZero (s : Shape) : ∀ n∈s.tagReplies,n=0 := by cases s <;> simp [Shape.tagReplies]

theorem markedCanonicalTagExists {t : Term} {m : MarkedValue} {s : Shape}
    (h : MarkedRealizes t m) (hs : ShapeTraversal s m) :
    ∃ o,test openCanonicalTag o (code t)=1 := by
  obtain ⟨u,os,run,eo,eu⟩:=h.observe hs
  obtain ⟨p,hp,el⟩:=checkedComplete run
  unfold openCanonicalTag
  apply leastAcceptExists
  refine ⟨encode s.tag (rawWord p),(openTagRecordExact _ _).mpr ?_⟩
  unfold openTagRecordData
  simp only [decoded,checkStatusExact,hp,Nat.add_sub_cancel]
  refine ⟨Nat.succ_ne_zero _,s.tagRange,(tagNumeralExact _ _).mpr eu,?_⟩
  rw [labelScanExact]
  change pack ((rowLabels p).filter (fun x=>decide (x≠0))).reverse=_
  rw [←el,labelProjection,eo,s.tagRepliesExact]
  unfold openTagReplies
  split <;> rfl

theorem markedCanonicalTagCorrect {t : Term} {m : MarkedValue} {s : Shape} {o : Nat}
    (h : MarkedRealizes t m) (hs : ShapeTraversal s m)
    (ho : test openCanonicalTag o (code t)=1) :
    (decode o).1=s.tag := by
  have he := (openTagRecordExact _ _).mp ((leastAcceptExact openTagAccept _ _).mp ho).1
  obtain ⟨p,hp⟩:=rawWordSurj (decode o).2
  unfold openTagRecordData at he
  dsimp only at he
  rw [←hp,checkStatusExact,labelScanExact] at he
  cases hc : check sourceI (code t) p with
  | none=>simp [hc] at he
  | some out=>
    simp only [hc,Nat.add_sub_cancel] at he
    obtain ⟨_,_,hshape,hlabels⟩:=he
    obtain ⟨u,os,run,eu,el⟩:=checkedSound hc
    rw [←eu] at hshape
    have eshape := (tagNumeralExact _ _).mp hshape
    have elabel : replies os=openTagReplies (decode o).1 := by
      apply labelsFromPath el
      -- The required label word is the same for the reversed list.
      have e : (openTagReplies (decode o).1).reverse=openTagReplies (decode o).1 := by unfold openTagReplies;split <;> rfl
      rw [e,labelScanExact]
      exact hlabels
    obtain ⟨w,ws,ref,er,ew⟩:=h.observe hs
    have uv:=Full.tagUnique run ref (S.nativeValue (numValue _) eshape)
      (S.nativeValue (numValue _) ew)
      (fun n hn=>by rw [elabel] at hn; unfold openTagReplies at hn; split at hn <;> simp_all)
      (fun n hn=>s.tagRepliesZero n (er ▸ hn))
    have e:=congrArg shape uv.1
    rw [eshape,ew] at e
    exact numeralShapeInj e

#print axioms openTagRecordExact
#print axioms markedCanonicalTagExists
#print axioms markedCanonicalTagCorrect
end NativeLongAsk.OrderSemantic.OpenAggregate

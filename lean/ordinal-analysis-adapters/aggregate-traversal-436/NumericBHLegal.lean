import NumericBHCompare

/-! Literal raw finite-tree admission. Child validity is a one-tree
course recursion; pair order checks use the independent total BH
comparison program. All pairs of argument positions are checked,
without assuming transitivity on invalid codes. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

def badArgumentPairPR : PR 2 :=
  let w:=one first (.proj 1:PR 2)
  let i:=one second (.proj 1:PR 2)
  let j:PR 2:=.proj 0
  ltIf i j (eqIf (two bhComparePR (two tupleLookup i w) (two tupleLookup j w))
    (constant 1) .zero (constant 1)) .zero

def badArgumentRowPR : PR 2 :=
  let i : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  two (earlierAccept badArgumentPairPR) (width w) (pair w i)

def orderedArgumentsPR : PR 1 :=
  eqIf (two (earlierAccept badArgumentRowPR) (width (.proj 0)) (.proj 0)) .zero (constant 1) .zero

theorem badArgumentPairExact (w : List Nat) (i j : Nat) :
    test badArgumentPairPR j (encode (pack w) i)=1 ↔
      i<j ∧ ¬numericLess ((w[i]?).getD 0) ((w[j]?).getD 0) := by
  unfold test badArgumentPairPR
  rw [runLt,runEq,runTwo,runTwo,runTwo]
  simp only [runOne,runFirst,runSecond,decoded,proj0Host,proj1Host,runConstant,zeroEvalHost,tupleLookupExact,numericLess]
  by_cases h:i<j <;> by_cases g:test bhComparePR ((w[i]?).getD 0) ((w[j]?).getD 0)=1 <;> simp [h,g]

theorem badArgumentRowExact (w : List Nat) (i : Nat) :
    test badArgumentRowPR i (pack w)=1 ↔
      ∃ j<w.length,i<j ∧ ¬numericLess ((w[i]?).getD 0) ((w[j]?).getD 0) := by
  unfold test badArgumentRowPR
  rw [runTwo,earlierAcceptExact,runPair]
  simp only [TraversalPositionHost.widthEval,proj0Host,proj1Host,unpack_pack,badArgumentPairExact]
  split <;> simp_all

theorem orderedArgumentsExact (w : List Nat) :
    unary orderedArgumentsPR (pack w)=1 ↔ ∀ i<w.length,∀ j<w.length,
      i<j→numericLess ((w[i]?).getD 0) ((w[j]?).getD 0) := by
  unfold unary orderedArgumentsPR
  rw [runEq,runTwo,earlierAcceptExact,runConstant]
  simp only [TraversalPositionHost.widthEval,projUnaryHost,zeroEvalHost,unpack_pack,badArgumentRowExact]
  classical
  by_cases h:∃ i<w.length,∃ j<w.length,i<j ∧ ¬numericLess ((w[i]?).getD 0) ((w[j]?).getD 0)
  · simp [h]
  · simp [h]
    intro i hi j hj hij
    exact Classical.byContradiction fun he=>h ⟨i,hi,j,hj,hij,he⟩

/-- In a one-tree course, reject a child whose earlier legal bit is zero.
Input is (index, packed (child word, (current code, table))). -/
def badLegalChildPR : PR 2 :=
  let i:PR 2:=.proj 0
  let w:=one first (.proj 1:PR 2)
  let a:=one first (one second (.proj 1:PR 2))
  let state:=one second (one second (.proj 1:PR 2))
  let c:=two tupleLookup i w
  eqIf (lookupPrev state a c) (constant 1) .zero (constant 1)

def bhLegalStep (g n : Nat) : PR 2 :=
  let a : PR 2 := .proj 0
  let w:=nodeChildren a
  let r:=nodeLabel a
  let bad:=two (earlierAccept badLegalChildPR) (width w) (pair w (pair a (.proj 1)))
  NativeLongAsk.FinitePlan.Numeric.allPR [
    NativeLongAsk.FinitePlan.Numeric.nonzeroBit a,
    one (flatLabelPR g n) r,
    NativeLongAsk.FinitePlan.Numeric.eqBit (one first r) (width w),
    one orderedArgumentsPR w,
    NativeLongAsk.FinitePlan.Numeric.eqBit bad .zero]

def bhLegalPR (g n : Nat) : PR 1 := coursePR (bhLegalStep g n)

def numericLegal (g n a : Nat) : Prop := unary (bhLegalPR g n) a=1

theorem badLegalChildExact (w : List Nat) (i a state : Nat) :
    test badLegalChildPR i (encode (pack w) (encode a state))=1 ↔
      ((unpack state)[a-1-(w[i]?).getD 0]?).getD 0≠1 := by
  unfold test badLegalChildPR
  rw [runEq,lookupPrevExact,runTwo]
  simp only [runOne,runFirst,runSecond,decoded,proj0Host,proj1Host,runConstant,zeroEvalHost,tupleLookupExact]
  split <;> simp_all

theorem badLegalChildrenExact (w : List Nat) (a state : Nat) :
    test (earlierAccept badLegalChildPR) w.length (encode (pack w) (encode a state))=0 ↔
      ∀ i<w.length,((unpack state)[a-1-(w[i]?).getD 0]?).getD 0=1 := by
  rw [earlierAcceptExact]
  simp [badLegalChildExact]

attribute [local irreducible] flatLabelPR orderedArgumentsPR badLegalChildPR bhLegalStep

theorem bhLegalNodeStepExact (g n r : Nat) (w : List Nat) (state : Nat) :
    test (bhLegalStep g n) (indexedNodeCode r w) state=1 ↔
      unary (flatLabelPR g n) r=1∧labelArity r=w.length∧
      (∀ i<w.length,∀ j<w.length,i<j→numericLess ((w[i]?).getD 0) ((w[j]?).getD 0))∧
      ∀ i<w.length,((unpack state)[indexedNodeCode r w-1-(w[i]?).getD 0]?).getD 0=1 := by
  unfold test bhLegalStep nodeLabel nodeChildren labelArity
  simp only [allConsHost,allNilHost,and_true,nonzeroTrue,eqBitTrue,runOne,runFirst,runSecond,runPred,
    TraversalPositionHost.widthEval,proj0Host,proj1Host,runTwo,runPair,zeroEvalHost]
  unfold indexedNodeCode
  simp only [Nat.add_sub_cancel,decoded,unpack_pack]
  rw [orderedArgumentsExact,badLegalChildrenExact]
  exact ⟨fun h=>h.2,fun h=>⟨Nat.add_one_ne_zero _,h⟩⟩

theorem legalLookup (g n : Nat) {a x : Nat} (h : x<a) :
    ((unpack (pack (valueTable (bhLegalStep g n) a)))[a-1-x]?).getD 0=
      unary (bhLegalPR g n) x := by
  rw [unpack_pack,valueTableLookup _ _ _ h]
  unfold bhLegalPR
  rw [coursePRExact]
  rfl

theorem numericLegalNodeExact (g n r : Nat) (w : List Nat) :
    numericLegal g n (indexedNodeCode r w) ↔
      unary (flatLabelPR g n) r=1 ∧ labelArity r=w.length ∧
      (∀ i<w.length,∀ j<w.length,i<j→numericLess ((w[i]?).getD 0) ((w[j]?).getD 0))∧
      ∀ x∈w,numericLegal g n x := by
  unfold numericLegal bhLegalPR
  rw [coursePRExact,bhLegalNodeStepExact]
  constructor
  · rintro ⟨hr,hl,ho,hc⟩
    refine ⟨hr,hl,ho,?_⟩
    intro x hx
    obtain ⟨i,hi,e⟩:=List.mem_iff_getElem.mp hx
    have h:=hc i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some,e,legalLookup _ _ (indexedChildLt hx)] at h
    exact h
  · rintro ⟨hr,hl,ho,hc⟩
    refine ⟨hr,hl,ho,?_⟩
    intro i hi
    rw [List.getElem?_eq_getElem hi,Option.getD_some,legalLookup _ _ (indexedChildLt (List.getElem_mem hi))]
    exact hc w[i] (List.getElem_mem hi)

theorem numericLegalNotZero {g n a : Nat} (h : numericLegal g n a) : a≠0 := by
  unfold numericLegal bhLegalPR at h
  rw [coursePRExact] at h
  unfold test bhLegalStep at h
  rw [allConsHost,nonzeroTrue] at h
  exact h.1

theorem indexedNodeRecode {a : Nat} (ha : a≠0) :
    indexedNodeCode (decode (a-1)).1 (unpack (decode (a-1)).2)=a := by
  unfold indexedNodeCode
  rw [pack_unpack,encoded]
  omega

#print axioms numericLegalNodeExact
#print axioms numericLegalNotZero
end NativeLongAsk.OrderSemantic.OpenAggregate

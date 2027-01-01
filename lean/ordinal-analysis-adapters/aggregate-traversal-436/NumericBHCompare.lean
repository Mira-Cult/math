import NumericTraceCrossRanks

/-! Literal PR comparison of raw finite ordinary indexed collapse trees.
A node is one plus the Cantor pair of its numerical trace label and
packed list of child codes. A pair-of-trees course table supplies
only smaller comparison cells; the relative label comparison is the
actual independent aggregate trace pair program. None of the routines
receives an ordinal, proof or semantic rank. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open TraversalPositionHost TraversalPosition TraversalPathHost TraversalPath
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.KB Aperture.MarkerAddress

def indexedNodeCode (label : Nat) (children : List Nat) := encode label (pack children)+1

def nodeLabel {n : Nat} (a : PR n) := one first (one pred a)
def nodeChildren {n : Nat} (a : PR n) := one second (one pred a)

theorem memberLtPack {w : List Nat} {x : Nat} (h : x∈w) : x<pack w := by
  induction w with
  | nil=>simp at h
  | cons a w ih=>
    rcases List.mem_cons.mp h with rfl|h
    · have e:=encodeGeLeft x (pack w);simp [pack];omega
    · have e:=encodeGeRight a (pack w);have lt:=ih h;simp [pack];omega

theorem indexedChildLt {l : Nat} {w : List Nat} {x : Nat} (hx : x∈w) : x<indexedNodeCode l w := by
  have e:=encodeGeRight l (pack w)
  have lt:=memberLtPack hx
  unfold indexedNodeCode
  omega

theorem encodePairLeftStrict {a b c : Nat} (h : a<b) : encode a c<encode b c := by
  unfold encode
  have ht:=triMono (a+c+1) (b+c) (by omega)
  rw [tri] at ht;omega

theorem encodePairRightStrict {a b c : Nat} (h : a<b) : encode c a<encode c b := by
  unfold encode
  have ht:=triMono (c+a) (c+b) (by omega)
  omega

/-- Previous pair-table comparison, context is (current time, table). -/
def bhPreviousPR : PR 3 :=
  lookupPrev (one second (.proj 2)) (one first (.proj 2)) (pair (.proj 0) (.proj 1))

theorem bhPreviousExact (a b time state : Nat) :
    eval3 bhPreviousPR a b (encode time state)=prevResult time state a b := by
  unfold eval3 bhPreviousPR prevResult
  rw [lookupPrevExact,runOne,runSecond,runOne,runFirst,runPair]
  change (unpack (decode (encode time state)).2)[(decode (encode time state)).1-1-encode a b]?.getD 0=_
  rw [decoded]

/-- Failure of the child-below-opposite-parent guard. Index and packed
(word, (opposite parent, comparison context)). -/
def missingBelowPR : PR 2 :=
  let w:=one first (.proj 1:PR 2)
  let b:=one first (one second (.proj 1:PR 2))
  let c:=one second (one second (.proj 1:PR 2))
  eqIf (threeComp bhPreviousPR (two tupleLookup (.proj 0) w) b c)
    (constant 1) .zero (constant 1)

theorem missingBelowExact (w : List Nat) (i b time state : Nat) :
    test missingBelowPR i (encode (pack w) (encode b (encode time state)))=1 ↔
    prevResult time state ((w[i]?).getD 0) b≠1 := by
  unfold test missingBelowPR
  rw [runEq,threeCompExact,runTwo]
  simp only [runOne,runFirst,runSecond,decoded,runConstant,proj0Host,proj1Host,zeroEvalHost]
  rw [tupleLookupExact,bhPreviousExact]
  by_cases h:prevResult time state ((w[i]?).getD 0) b=1 <;> simp [h]

def allBelowPR {n : Nat} (w b c : PR n) :=
  eqIf (two (earlierAccept missingBelowPR) (width w) (pair w (pair b c))) .zero (constant 1) .zero

def someNotBelowPR {n : Nat} (w b c : PR n) :=
  two (earlierAccept missingBelowPR) (width w) (pair w (pair b c))

def bhCompareStep : PR 2 :=
  let a:=one first (.proj 0:PR 2)
  let b:=one second (.proj 0:PR 2)
  let A:=nodeChildren a
  let B:=nodeChildren b
  let c:=pair (.proj 0:PR 2) (.proj 1)
  let u:=PR.comp (crossRankPR bhPreviousPR) (Fin.cases (width A) (Fin.cases A (Fin.cases B (Fin.cases c Fin.elim0))))
  let v:=PR.comp (crossRankPR bhPreviousPR) (Fin.cases (width B) (Fin.cases B (Fin.cases A (Fin.cases c Fin.elim0))))
  let tr:=PR.comp flatLabelPairPR (Fin.cases (nodeLabel a) (Fin.cases (nodeLabel b) (Fin.cases u (Fin.cases v Fin.elim0))))
  chooseZero a .zero (chooseZero b .zero
    (eqIf tr (constant 1) (eqIf (allBelowPR A b c) (constant 1) (constant 1) (someNotBelowPR B a c))
      (someNotBelowPR B a c)))

def bhComparePR : PR 2 := one (coursePR bhCompareStep) (pair (.proj 0) (.proj 1))

def priorCrossRank (time state : Nat) (w z : List Nat) (i : Nat) :=
  i+occurrenceRank (fun a b=>prevResult time state a b=1) z ((w[i]?).getD 0)

def numericBHRule (time state a b : Nat) : Prop :=
  let r:=(decode (a-1)).1
  let s:=(decode (b-1)).1
  let w:=unpack (decode (a-1)).2
  let z:=unpack (decode (b-1)).2
  a≠0∧b≠0∧
    ((eval4 flatLabelPairPR r s (pack ((List.range w.length).map (priorCrossRank time state w z))) (pack ((List.range z.length).map (priorCrossRank time state z w)))=1 ∧
      ∀ i<w.length,prevResult time state ((w[i]?).getD 0) b=1) ∨
     ∃ j<z.length,prevResult time state ((z[j]?).getD 0) a≠1)

theorem belowFailureEval (w b time state : Nat) :
    test (earlierAccept missingBelowPR) (unpack w).length (encode w (encode b (encode time state))) =
      if ∃ i<(unpack w).length,prevResult time state (((unpack w)[i]?).getD 0) b≠1 then 1 else 0 := by
  rw [earlierAcceptExact]
  have e (i : Nat) : test missingBelowPR i (encode w (encode b (encode time state)))=1 ↔
      prevResult time state (((unpack w)[i]?).getD 0) b≠1 := by
    have h:=missingBelowExact (unpack w) i b time state
    rwa [pack_unpack] at h
  simp only [e]

theorem crossRankNumExact (w z time state : Nat) :
    eval4 (crossRankPR bhPreviousPR) (unpack w).length w z (encode time state)=
      pack ((List.range (unpack w).length).map (priorCrossRank time state (unpack w) (unpack z))) := by
  have h:=crossRankFullExact bhPreviousPR (unpack w) (unpack z) (encode time state)
  rw [pack_unpack,pack_unpack] at h
  refine h.trans ?_
  congr 1
  apply List.map_congr_left
  intro i _
  unfold crossRank priorCrossRank
  rw [rankCountFilter _ _ _ _ _ (Nat.le_refl _),List.take_length]
  simp only [bhPreviousExact]

attribute [local irreducible] crossRankPR bhPreviousPR missingBelowPR flatLabelPairPR

theorem bhCompareStepExact (time state : Nat) :
    test bhCompareStep time state=1 ↔ numericBHRule time state (decode time).1 (decode time).2 := by
  unfold test bhCompareStep numericBHRule allBelowPR someNotBelowPR nodeChildren nodeLabel
  simp only [runChoose,runEq,runConstant,eval4Comp,runOne,runFirst,runSecond,runPred,runPair,runTwo,
    TraversalPositionHost.widthEval,proj0Host,proj1Host,zeroEvalHost]
  rw [crossRankNumExact,crossRankNumExact,belowFailureEval,belowFailureEval]
  by_cases ha:(decode time).1=0
  · simp [ha]
  by_cases hb:(decode time).2=0
  · simp [hb]
  simp only [ite_eq_right ha,ite_eq_right hb]
  split <;> rename_i ht
  · split <;> rename_i h
    · have bad : ¬ (∀ i<(unpack (decode ((decode time).1-1)).2).length,
          prevResult time state (((unpack (decode ((decode time).1-1)).2)[i]?).getD 0) (decode time).2=1) := by
        intro hall
        obtain ⟨i,hi,hne⟩:=h
        exact hne (hall i hi)
      simp [ha,hb,ht,bad]
    · simp at h
      simp [ha,hb,ht,h]
      exact .inl h
  · simp [ha,hb,ht]


theorem encodeSumStrict {a b c d : Nat} (h : a+b<c+d) : encode a b<encode c d := by
  unfold encode
  have ht:=triMono (a+b+1) (c+d) (by omega)
  rw [tri] at ht
  omega

def numericLess (a b : Nat) : Prop := test bhComparePR a b=1

instance : DecidableRel numericLess := fun _ _=>inferInstanceAs (Decidable (_=_))

theorem bhLookupExact {time x y : Nat} (h : encode x y<time) :
    prevResult time (pack (valueTable bhCompareStep time)) x y=test bhComparePR x y := by
  unfold prevResult
  rw [unpack_pack,valueTableLookup _ _ _ h]
  unfold bhComparePR test
  rw [runOne,runPair]
  change _=unary (coursePR bhCompareStep) (encode x y)
  rw [coursePRExact]
  rfl

def actualCrossRank (w z : List Nat) (i : Nat) :=
  i+occurrenceRank numericLess z ((w[i]?).getD 0)

theorem courseCrossRank (time : Nat) (w z : List Nat) (i : Nat) (hi : i<w.length)
    (h : ∀ x∈z,∀ y∈w,encode x y<time) :
    priorCrossRank time (pack (valueTable bhCompareStep time)) w z i=actualCrossRank w z i := by
  unfold priorCrossRank actualCrossRank occurrenceRank
  apply congrArg (fun n=>i+n)
  apply congrArg List.length
  apply List.filter_congr
  intro x hx
  rw [List.getElem?_eq_getElem hi]
  simp only [Option.getD_some]
  have e : prevResult time (pack (valueTable bhCompareStep time)) x w[i]=1 ↔ numericLess x w[i] := by
    unfold numericLess
    rw [bhLookupExact (h x hx w[i] (List.getElem_mem hi))]
  by_cases h' : numericLess x w[i]
  · have g:=e.mpr h'
    simp [g,h']
  · have g : ¬prevResult time (pack (valueTable bhCompareStep time)) x w[i]=1:=fun h=>h' (e.mp h)
    simp [g,h']

def BHRule (r s : Nat) (w z : List Nat) : Prop :=
  (eval4 flatLabelPairPR r s (pack ((List.range w.length).map (actualCrossRank w z)))
      (pack ((List.range z.length).map (actualCrossRank z w)))=1 ∧
    ∀ x∈w,numericLess x (indexedNodeCode s z)) ∨
  ∃ y∈z,¬numericLess y (indexedNodeCode r w)

theorem bhCompareRuleExact (r s : Nat) (w z : List Nat) :
    numericLess (indexedNodeCode r w) (indexedNodeCode s z) ↔ BHRule r s w z := by
  let a:=indexedNodeCode r w
  let b:=indexedNodeCode s z
  let time:=encode a b
  have e : test bhComparePR a b = test bhCompareStep time (pack (valueTable bhCompareStep time)) := by
    unfold bhComparePR test
    rw [runOne,runPair]
    change unary (coursePR bhCompareStep) time=_
    exact coursePRExact _ _
  unfold numericLess
  change test bhComparePR a b=1 ↔ _
  rw [e,bhCompareStepExact]
  unfold time
  rw [decoded]
  unfold numericBHRule
  change a≠0 ∧ b≠0 ∧ _ ↔ _
  have an : a≠0:=by unfold a indexedNodeCode;omega
  have bn : b≠0:=by unfold b indexedNodeCode;omega
  simp only [an,bn,true_and]
  unfold a b indexedNodeCode
  simp only [Nat.add_sub_cancel,decoded,unpack_pack,Nat.add_one_ne_zero,true_and]
  have hA : ∀ x∈w, x<a := fun _ hx=>indexedChildLt hx
  have hB : ∀ y∈z, y<b := fun _ hy=>indexedChildLt hy
  have hcross (x : Nat) (hx : x∈w) (y : Nat) (hy : y∈z) : encode x y<time :=
    encodeSumStrict (by have :=hA x hx;have :=hB y hy;omega)
  have hrev (x : Nat) (hx : x∈z) (y : Nat) (hy : y∈w) : encode x y<time :=
    encodeSumStrict (by have :=hB x hx;have :=hA y hy;omega)
  have ha' : (List.range w.length).map (priorCrossRank time (pack (valueTable bhCompareStep time)) w z)
      =(List.range w.length).map (actualCrossRank w z) := by
    apply List.map_congr_left
    intro i hi
    exact courseCrossRank _ _ _ _ (List.mem_range.mp hi) hrev
  have hb' : (List.range z.length).map (priorCrossRank time (pack (valueTable bhCompareStep time)) z w)
      =(List.range z.length).map (actualCrossRank z w) := by
    apply List.map_congr_left
    intro i hi
    exact courseCrossRank _ _ _ _ (List.mem_range.mp hi) hcross
  change a≠0∧b≠0∧((eval4 flatLabelPairPR r s
      (pack ((List.range w.length).map (priorCrossRank time (pack (valueTable bhCompareStep time)) w z)))
      (pack ((List.range z.length).map (priorCrossRank time (pack (valueTable bhCompareStep time)) z w)))=1 ∧
      ∀ i<w.length,prevResult time (pack (valueTable bhCompareStep time)) ((w[i]?).getD 0) b=1) ∨
    ∃ j<z.length,prevResult time (pack (valueTable bhCompareStep time)) ((z[j]?).getD 0) a≠1) ↔ BHRule r s w z
  rw [ha',hb']
  unfold BHRule
  have haGuard : (∀ i<w.length,prevResult time (pack (valueTable bhCompareStep time)) ((w[i]?).getD 0) b=1) ↔
      ∀ x∈w,numericLess x b := by
    constructor
    · intro h x hx
      obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
      have v:=h i hi
      rw [List.getElem?_eq_getElem hi,Option.getD_some,he,bhLookupExact (encodeSumStrict (by have:=hA x hx;omega))] at v
      exact v
    · intro h i hi
      rw [List.getElem?_eq_getElem hi,Option.getD_some,bhLookupExact (encodeSumStrict (by have:=hA w[i] (List.getElem_mem hi);omega))]
      exact h w[i] (List.getElem_mem hi)
  have hbGuard : (∃ j<z.length,prevResult time (pack (valueTable bhCompareStep time)) ((z[j]?).getD 0) a≠1) ↔
      ∃ y∈z,¬numericLess y a := by
    constructor
    · rintro ⟨j,hj,h⟩
      rw [List.getElem?_eq_getElem hj,Option.getD_some,bhLookupExact (encodeSumStrict (by have:=hB z[j] (List.getElem_mem hj);omega))] at h
      exact ⟨z[j],List.getElem_mem hj,h⟩
    · rintro ⟨y,hy,h⟩
      obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp hy
      refine ⟨j,hj,?_⟩
      rw [List.getElem?_eq_getElem hj,Option.getD_some,he,bhLookupExact (encodeSumStrict (by have:=hB y hy;omega))]
      exact h
  rw [haGuard,hbGuard]
  unfold a b
  constructor
  · exact fun h=>h.2.2
  · intro h;exact ⟨an,bn,h⟩

#print axioms indexedChildLt
#print axioms missingBelowExact
#print axioms bhCompareStepExact
#print axioms bhCompareRuleExact
end NativeLongAsk.OrderSemantic.OpenAggregate

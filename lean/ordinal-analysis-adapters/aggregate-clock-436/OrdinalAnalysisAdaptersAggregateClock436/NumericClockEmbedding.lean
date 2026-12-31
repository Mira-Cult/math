import OrdinalAnalysisAdaptersAggregateClock436.ClockEmbedding
import OrdinalAnalysisAdaptersAggregateClock436.HistoryAddressPR
import OrdinalAnalysisAdaptersAggregate436.NumericReceiptNotation
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation
open Aperture.Bridge Aperture.Code Aperture.KB

theorem fixedClockSourceNumeric (g d : Nat) :
    ∃ tree : Aggregate.Tree (formation g) root,
      (∀ n,NumericAdmits (sourceValue ((semanticAlgebra g).evaluateTree tree)) (unary (fixedHistoryAddressPR g d) n)) ∧
      Function.Injective (unary (fixedHistoryAddressPR g d)) ∧
      ∀ i j,Address.numericBefore (unary (fixedHistoryAddressPR g d) i) (unary (fixedHistoryAddressPR g d) j)=
        earlier (Aperture.Graded.cap g d true) i j := by
  obtain ⟨tree,ht⟩ := fixedClockSourceAddresses g d
  have e : ∀ n,unary (fixedHistoryAddressPR g d) n=(paddedHistoryAddress (Aperture.Graded.cap g d true) n).code :=
    fixedHistoryAddressPRExact g d
  refine ⟨tree,?_,?_,?_⟩
  · intro n
    rw [e]
    exact ⟨_,Address.decodeCode _,ht n⟩
  · intro i j h
    rw [e,e] at h
    exact paddedHistoryInjective _ (Address.codeInjective h)
  · intro i j
    rw [e,e,Address.numericBeforeExact,paddedHistoryBefore]

/-- Exact all-natural comparator lower for the actual independently
generated stage's canonical numerical receipt presentation. The
output function is host-level, as in the preceding structural
domination theorem. All root and address receipt predicates are
the original literal PR validators. -/
theorem fixedClockReceiptEmbedding (g d : Nat) :
    ∃ (b : Nat) (t : Term) (r : Nat) (f : Nat→Nat),
      ordinarySemanticStage g b=some t ∧
      test (leastAccept evalPairPR) r (stageTaskCode t)=1 ∧
      Function.Injective f ∧
      (∀ n,unary (positionValidPR (receiptValue r)) (f n)=1) ∧
      ∀ i j,test (paddedReceiptBeforePR (receiptValue r)) (f i) (f j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0 := by
  obtain ⟨b,p,hp,f,hinj,hvalid,horder⟩ := fixedClockAggregateEmbedding g d
  obtain ⟨ht,he,hm,hrep,hwf⟩ := ordinaryStageAddresses hp
  obtain ⟨r,hr⟩ := stageLeastReceipt he
  have hcode := stageReceiptOutput he hr
  have hz : ∀ n,∃ z : ReceiptPosition (potentialValue p),z.addr=(f n).code :=
    fun n=>ReceiptPosition.addrSurj _ ⟨f n,Address.decodeCode _,hvalid n⟩
  let z := fun n=>Classical.choose (hz n)
  have ez : ∀ n,(z n).addr=(f n).code := fun n=>Classical.choose_spec (hz n)
  refine ⟨b,ordinaryWrap p.term,r,fun n=>(z n).val,ht,hr,?_,?_,?_⟩
  · intro i j h
    apply hinj
    apply Address.codeInjective
    rw [←ez,←ez]
    exact congrArg ReceiptPosition.addr (Subtype.ext h)
  · intro n
    rw [hcode]
    exact (z n).property
  · intro i j
    rw [hcode]
    have hx : paddedReceiptLT (valueCode (eraseVal (potentialValue p))) (z i).val (z j).val ↔
        earlier (Aperture.Graded.cap g d true) i j=true := by
      have vi := (z i).property
      have vj := (z j).property
      change unary (positionValidPR (valueCode (eraseVal (potentialValue p)))) (z i).val=1 at vi
      change unary (positionValidPR (valueCode (eraseVal (potentialValue p)))) (z j).val=1 at vj
      unfold paddedReceiptLT
      simp [vi,vj,show (Aperture.Batch.decode (z i).val).1=(f i).code from ez i,
        show (Aperture.Batch.decode (z j).val).1=(f j).code from ez j,Address.numericBeforeExact,horder]
    have htest := (paddedReceiptBeforeExact _ _ _).trans hx
    rcases paddedReceiptComparisonBit (valueCode (eraseVal (potentialValue p))) (z i).val (z j).val with h|h
    · have hn : ¬earlier (Aperture.Graded.cap g d true) i j=true := fun q=>by have e:=htest.mpr q;omega
      simp [h,hn]
    · rw [h]
      simp [htest.mp h]

#print axioms fixedClockSourceNumeric
#print axioms fixedClockReceiptEmbedding
end NativeLongAsk.OrderSemantic
import OrdinalAnalysisAdaptersAggregateClock436.NumericClockEmbedding
import OrdinalAnalysisAdaptersAggregate436.CertifiedPositionSearch
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk OrdinalAnalysis OrderFormation
open Aperture.Bridge Aperture.Code Aperture.KB
open Aperture.Batch (decode)

/-- Executable numerical map into a fixed pure source expression.
The code parameters are ordinary naturals; the proof of search
termination is erased. This is not the later arbitrary host
embedding into a synthesized potential stage. -/
def clockSourceReceiptSearch (g d value : Nat)
    (h : ∀ n,∃ r,test admissionPairPR r (admissionTaskCode value (unary (fixedHistoryAddressPR g d) n))=1) :
    Nat→Nat :=
  fun n=>certifiedPositionSearch value (unary (fixedHistoryAddressPR g d) n) (h n)

theorem clockSourceReceiptDecode (g d value : Nat)
    (h : ∀ n,∃ r,test admissionPairPR r (admissionTaskCode value (unary (fixedHistoryAddressPR g d) n))=1) (n : Nat) :
    (decode (clockSourceReceiptSearch g d value h n)).1=unary (fixedHistoryAddressPR g d) n :=
  certifiedPositionDecode _ _ _

/-- A literal recursive source-receipt embedding for each fixed
clock width. The finite source expression may be chosen at the
mathematical formation level; with its actual erased value code
as a numerical input, the image computation itself is uniform and
executes bounded PR history coding followed by unbounded receipt
search. The same claim is not made of the final aggregate stage map. -/
theorem fixedClockExecutableSource (g d : Nat) :
    ∃ (tree : Aggregate.Tree (formation g) root) (r : Nat),
      test (leastAccept evalPairPR) r (stageTaskCode (treeTerm tree))=1 ∧
      ∃ h : ∀ n,∃ q,test admissionPairPR q
        (admissionTaskCode (receiptValue r) (unary (fixedHistoryAddressPR g d) n))=1,
      Function.Injective (clockSourceReceiptSearch g d (receiptValue r) h) ∧
      (∀ n,unary (positionValidPR (receiptValue r)) (clockSourceReceiptSearch g d (receiptValue r) h n)=1) ∧
      ∀ i j,test (paddedReceiptBeforePR (receiptValue r))
        (clockSourceReceiptSearch g d (receiptValue r) h i) (clockSourceReceiptSearch g d (receiptValue r) h j)=
        if earlier (Aperture.Graded.cap g d true) i j then 1 else 0 := by
  obtain ⟨tree,ht,hinj,horder⟩ := fixedClockSourceNumeric g d
  let v := sourceValue ((semanticAlgebra g).evaluateTree tree)
  have hv : Eval (treeTerm tree) primitiveEnv v := sourceEval _
  let e : ∃ w,Eval (treeTerm tree) primitiveEnv w := ⟨v,hv⟩
  let r:=certifiedEvalSearch (treeTerm tree) e
  have hr : test (leastAccept evalPairPR) r (stageTaskCode (treeTerm tree))=1 := certifiedEvalAccepted _ _
  have hc : receiptValue r=valueCode (eraseVal v) := certifiedEvalValue e hv
  have h : ∀ n,∃ q,test admissionPairPR q (admissionTaskCode (receiptValue r) (unary (fixedHistoryAddressPR g d) n))=1 := by
    intro n;rw [hc];exact admissionCandidateExists (ht n)
  let f:=clockSourceReceiptSearch g d (receiptValue r) h
  have hf : ∀ n,unary (positionValidPR (receiptValue r)) (f n)=1 :=
    fun n=>certifiedPositionValid _ _ (h n) (admissionSyntaxValid (ht n))
  have he : ∀ n,(decode (f n)).1=unary (fixedHistoryAddressPR g d) n :=
    clockSourceReceiptDecode g d _ h
  refine ⟨tree,r,hr,h,?_,hf,?_⟩
  · intro i j hij
    change f i=f j at hij
    exact hinj (by rw [←he,←he,hij])
  · intro i j
    have hx : paddedReceiptLT (receiptValue r) (f i) (f j)↔
        earlier (Aperture.Graded.cap g d true) i j=true := by
      simp [paddedReceiptLT,hf i,hf j,he,horder]
    have htest:=(paddedReceiptBeforeExact _ _ _).trans hx
    rcases paddedReceiptComparisonBit (receiptValue r) (f i) (f j) with h0|h1
    · have hn : ¬earlier (Aperture.Graded.cap g d true) i j=true := fun q=>by have e:=htest.mpr q;omega
      change test (paddedReceiptBeforePR (receiptValue r)) (f i) (f j)=_
      simp [h0,hn]
    · change test (paddedReceiptBeforePR (receiptValue r)) (f i) (f j)=_
      rw [h1];simp [htest.mp h1]

#print axioms fixedClockExecutableSource
end NativeLongAsk.OrderSemantic
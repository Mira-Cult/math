import NativeReceiptRelationalProof
import NativeReceiptAlignment
import RawSourceAccessibility
import SelectedReceipt

/-! The restored syntactic receipt proof and present PR implementation
have literally equal programs, not merely equivalent host functions.
The two code tree datatypes are private to their respective libraries;
their numerical term encodings agree by direct constructor induction. -/
namespace NativeQuery.NativeSourceReceiptExact

open NativeLongAsk
open Aperture.Bridge Aperture.Code
open NativeLongAsk.FinitePlan.Numeric
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem sourcePrEq :
    ReceiptProofPlan.Numeric.sourceRelPR = NativeLongAsk.FinitePlan.Numeric.sourceRelPR := rfl

theorem macroPrEq :
    ReceiptProofPlan.Numeric.macroPR NativeLongAsk.quietPR ReceiptProofPlan.Numeric.sourceRelPR =
      NativeLongAsk.FinitePlan.Numeric.macroPR HistoricalCodec.quietPR sourceRelPR := rfl

/-- Actual literal canonical numerical receipt for every source Selected
step; no extra bound or type premise. -/
theorem receiptComplete : NativeQuery.RawSourceAccessibility.ReceiptComplete := by
  intro t o u h
  obtain ⟨r,rfl,rfl,rfl,hr⟩ := NativeQuery.SelectedReceipt.sourceReceipt h
  refine ⟨ReceiptProofPlan.Numeric.sourceCode r,?_,?_,?_,?_⟩
  · rw [←flagSourceEq]
    apply (ReceiptProofPlan.Numeric.actualSyntaxFlagExact _ _).mpr
    simp [ReceiptProofPlan.Numeric.sourceCode,ReceiptProofPlan.Numeric.tree_roundtrip,
      ReceiptProofPlan.Numeric.syntaxValid]
  · rw [←sourcePrEq,ReceiptProofPlan.Numeric.actualSourceExact,hr]
    rfl
  · have hf := (ReceiptProofPlan.Numeric.sourceReceiptFields r).1
    change unary ReceiptProofPlan.Numeric.leftPR _ = ReceiptProofPlan.Numeric.tCode r.before at hf
    rwa [leftEq',termCodeEq] at hf
  · have hf := (ReceiptProofPlan.Numeric.sourceReceiptFields r).2.1
    change unary ReceiptProofPlan.Numeric.leftPR
      (unary ReceiptProofPlan.Numeric.rightPR _) = ReceiptProofPlan.Numeric.tCode r.after at hf
    rwa [leftEq',rightEq',termCodeEq] at hf

theorem typedAcc {k : Nat} (hk : 2 ≤ k) (t : Term) (a : Ty)
    (ht : RawTypedFwd k (fun _=>0) [] t a) (hs : tmScoped 0 0 t) :
    Acc NativeQuery.RawSourceAccessibility.StepRel t :=
  NativeQuery.RawSourceAccessibility.typedRootAcc receiptComplete hk t a ht hs

#print axioms sourcePrEq
#print axioms flagSourceEq
#print axioms macroPrEq
#print axioms receiptComplete
#print axioms typedAcc
end
end NativeQuery.NativeSourceReceiptExact

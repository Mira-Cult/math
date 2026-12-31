import NativeReceiptMacroProof
import NativeReceiptSyntaxProof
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

abbrev Old := NativeLongAsk.ReceiptProofPlan.Numeric.Tree
abbrev New := HistoricalCodec.Tree

theorem kindCodeEq (k : Kind) :
    ReceiptProofPlan.Numeric.treeCode (ReceiptProofPlan.Numeric.encKind k) =
      HistoricalCodec.treeCode (HistoricalCodec.encKind k) := by
  induction k <;> simp [ReceiptProofPlan.Numeric.encKind,ReceiptProofPlan.Numeric.treeCode,
    HistoricalCodec.encKind,HistoricalCodec.treeCode,←ReceiptProofPlan.Numeric.batch_triangle, *]

theorem tyCodeEq (a : Ty) :
    ReceiptProofPlan.Numeric.treeCode (ReceiptProofPlan.Numeric.encTy a) =
      HistoricalCodec.treeCode (HistoricalCodec.encTy a) := by
  induction a <;> simp [ReceiptProofPlan.Numeric.encTy,ReceiptProofPlan.Numeric.treeCode,
    ReceiptProofPlan.Numeric.encNat,HistoricalCodec.encTy,HistoricalCodec.treeCode,
    HistoricalCodec.encNat,←ReceiptProofPlan.Numeric.batch_triangle,kindCodeEq, *]

theorem termCodeEq (t : Term) :
    ReceiptProofPlan.Numeric.tCode t = HistoricalCodec.tCode t := by
  unfold ReceiptProofPlan.Numeric.tCode HistoricalCodec.tCode
  induction t <;> simp [ReceiptProofPlan.Numeric.encTerm,ReceiptProofPlan.Numeric.treeCode,
    ReceiptProofPlan.Numeric.encNat,HistoricalCodec.encTerm,HistoricalCodec.treeCode,
    HistoricalCodec.encNat,←ReceiptProofPlan.Numeric.batch_triangle,kindCodeEq,tyCodeEq, *]

theorem flagSourceEq :
    ReceiptProofPlan.Numeric.syntaxFlagPR .source = NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .source := rfl

theorem flagTermEq :
    ReceiptProofPlan.Numeric.syntaxFlagPR .term = NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .term := rfl

theorem flagMacroEq :
    ReceiptProofPlan.Numeric.syntaxFlagPR .macro = NativeLongAsk.FinitePlan.Numeric.syntaxFlagPR .macro := rfl

theorem leftEq' : ReceiptProofPlan.Numeric.leftPR = NativeLongAsk.FinitePlan.Numeric.leftPR := rfl
theorem rightEq' : ReceiptProofPlan.Numeric.rightPR = NativeLongAsk.FinitePlan.Numeric.rightPR := rfl

theorem quietPrEq :
    NativeLongAsk.quietPR = HistoricalCodec.quietPR := rfl


#print axioms flagSourceEq
#print axioms quietPrEq
#print axioms termCodeEq
end
end NativeQuery.NativeSourceReceiptExact

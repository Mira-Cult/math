import NativeMacroReceiptExact

/-! Current source-mode interface from the restored historical exact
PR proof; no duplication of numerical correctness lemmas. -/
namespace NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.ModeProof
open NativeLongAsk Aperture.Bridge Aperture.Code
open NativeQuery.NativeSourceReceiptExact NativeQuery.NativeMacroReceiptExact

theorem historicalQuietIff (t : Term) :
    unary HistoricalCodec.quietPR (HistoricalCodec.tCode t)=1 ↔
      ¬ ∃ u, Selected t none u := by
  rw [←quietPrEq,←termCodeEq,NativeLongAsk.quietPR_exact]
  constructor
  · intro h
    have a : NativeLongAsk.ReceiptProofPlan.quiet t = true := by
      cases h' : NativeLongAsk.ReceiptProofPlan.quiet t <;> simp [NativeLongAsk.ReceiptProofPlan.Numeric.bCode,h'] at h ⊢
    exact fun ⟨u,hu⟩ => (NativeQuery.NativeMacroReceiptExact.quietIff t).1 a u hu
  · intro h
    have a := (NativeQuery.NativeMacroReceiptExact.quietIff t).2 (fun u hu=>h ⟨u,hu⟩)
    simp [NativeLongAsk.ReceiptProofPlan.Numeric.bCode,a]

theorem historicalActiveIff (t : Term) (n : Nat) :
    unary HistoricalCodec.activePR (HistoricalCodec.tCode t)=1 ↔
      ∃ u, Selected t (some n) u := by
  have e : HistoricalCodec.activePR = NativeLongAsk.activePR := rfl
  rw [e,←termCodeEq,NativeLongAsk.activePR_exact]
  constructor
  · intro h
    have a : NativeLongAsk.ReceiptProofPlan.active t = true := by
      cases h' : NativeLongAsk.ReceiptProofPlan.active t <;> simp [NativeLongAsk.ReceiptProofPlan.Numeric.bCode,h'] at h ⊢
    exact NativeLongAsk.mode_total t (some n) ((NativeLongAsk.activeMode t).1 a)
  · rintro ⟨u,hu⟩
    have a := (NativeLongAsk.activeMode t).2 (NativeLongAsk.mode_selected hu)
    simp [NativeLongAsk.ReceiptProofPlan.Numeric.bCode,a]

#print axioms historicalQuietIff
#print axioms historicalActiveIff
end NativeLongAsk.FinitePlan.Numeric.HistoricalCodec.ModeProof

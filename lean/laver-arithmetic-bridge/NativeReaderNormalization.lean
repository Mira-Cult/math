import NativeSourceReceiptExact

/-! Initial normalization is derived from the actual numeric order on
all source steps; the proof no longer requires an externally supplied
finite trace. -/
namespace NativeQuery.ReaderNormalization
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Term Ty Selected)
open NativeQuery.RawSourceAccessibility
open NativeQuery.NativeSourceReceiptExact

theorem silentTrace (t : Term) (ha : Acc StepRel t) :
    ∃ u : Term, LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode u) ∧
      (∀ v, ¬ Selected u none v) ∧ Acc StepRel u := by
  induction ha with
  | intro t hacc ih =>
    by_cases h : ∃ v, Selected t none v
    · obtain ⟨v,hv⟩ := h
      obtain ⟨u,ht,hn,ha⟩ := ih v ⟨none,hv⟩
      exact ⟨u,.step (receiptComplete hv) ht,hn,ha⟩
    · exact ⟨t,.nil _,(fun v hv => h ⟨v,hv⟩),.intro t hacc⟩

theorem initialReceipt {k : Nat} (hk : 2 ≤ k) (t : Term) (a : Ty)
    (ht : RawTypedFwd k (fun _=>0) [] t a) (hs : tmScoped 0 0 t) :
    ∃ q : Term, LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode q) ∧
      (∀ v, ¬ Selected q none v) ∧ Acc StepRel q :=
  silentTrace t (typedAcc hk t a ht hs)

#print axioms initialReceipt
end NativeQuery.ReaderNormalization

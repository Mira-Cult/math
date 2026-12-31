import NativeReaderNormalization
import ReaderRankUpper

/-! Optional comparison of normalized native readers with the operational
  graded-clock ceiling. The native algebraic calibration uses the
  independent arithmetic normalization module instead. -/
namespace NativeQuery.ReaderRoot
open NativeLongAsk.FinitePlan.Numeric
open NativeLongAsk (Term Ty Selected)
open NativeQuery.RawSourceAccessibility NativeQuery.ReaderRankUpper NativeQuery.ReaderNormalization
open Aperture.Tree Aperture.Levels

theorem strictAllTyped {k : Nat} (hk : 2 ≤ k) (t : Term) (a : Ty)
    (ht : RawTypedFwd k (fun _=>0) [] t a) (hs : tmScoped 0 0 t) (full : Bool) :
    ∃ q : Term, LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode q) ∧
      (∀ v, ¬ Selected q none v) ∧ Acc StepRel q ∧
      ∃ i : Present k, ∃ e : i.code = receiptProgram (HistoricalCodec.tCode q),
      Earlier (readerTree i _ e) (level k full) := by
  obtain ⟨q,hq,hn,ha⟩ := initialReceipt hk t a ht hs
  exact ⟨q,hq,hn,ha,readerStrict hk t a ht hs q hq full⟩

#print axioms strictAllTyped
end NativeQuery.ReaderRoot

import NativeFiniteScope
import NativeChronologicalOracle
import NativeReaderNormalization

namespace NativeQuery.NativeReaderClosedness
open NativeLongAsk (Term CN)
open NativeLongAsk.FinitePlan.Numeric
open NativeQuery.AddressedTypeTranslation NativeQuery.NativeChronologicalOracle

theorem castGrade {k k' : Nat} {t : Term} {a : NativeLongAsk.Ty}
    (h : RawTypedFwd k (fun _=>0) [] t a) (e : k=k') :
    RawTypedFwd k' (fun _=>0) [] t a := e ▸ h

theorem readerClosed {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    RawTypedFwd n (fun _=>0) [] (proofReader i).term CN ∧
      tmScoped 0 0 (proofReader i).term := by
  let t := (proofReader i).term
  change RawTypedFwd n (fun _=>0) [] t CN ∧ tmScoped 0 0 t
  have h : RawTypedFwd (n-2+2) (context (n-2) []) [] t CN := readerTyped i
  obtain ⟨ht,hs⟩ := closedFromFinite h
  exact ⟨castGrade ht (Nat.sub_add_cancel (Aperture.Tier.Native.Ask.Static.twoSorts i)),hs⟩

theorem readerTerminates {n : Nat} (i : Aperture.Tier.Source.Target.Input n) :
    ∃ q : Term, LiteralSourceTrace (HistoricalCodec.tCode (proofReader i).term) (HistoricalCodec.tCode q) ∧
      (∀ v, ¬ NativeLongAsk.Selected q none v) ∧ Acc NativeQuery.RawSourceAccessibility.StepRel q := by
  let t := (proofReader i).term
  change ∃ q : Term, LiteralSourceTrace (HistoricalCodec.tCode t) (HistoricalCodec.tCode q) ∧
      (∀ v, ¬ NativeLongAsk.Selected q none v) ∧ Acc NativeQuery.RawSourceAccessibility.StepRel q
  have h : RawTypedFwd n (fun _=>0) [] t CN ∧ tmScoped 0 0 t := readerClosed i
  exact NativeQuery.ReaderNormalization.initialReceipt (Aperture.Tier.Native.Ask.Static.twoSorts i) t CN h.1 h.2

#print axioms readerClosed
#print axioms readerTerminates
end NativeQuery.NativeReaderClosedness

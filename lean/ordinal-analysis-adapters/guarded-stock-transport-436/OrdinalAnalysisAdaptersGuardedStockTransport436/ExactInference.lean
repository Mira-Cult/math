import OrdinalAnalysisAdaptersGuardedStockTransport436.Transport

/-! Exact raw source inference including failed admission; the target
does not silently change the source theorem into some other theorem. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.GuardedStockTransport
open OrdinalAnalysis Capability.Reduction
open RichGentzen Z3Source
open StockSponsor.Live.Gentzen (Input)
open GuardedTerminal (controller target machine ordinary)

theorem inferenceCommutes {k : Nat} (h : 1<k) :
    SourceInferenceCommutes (source k h) (target h) (translation h) := by
  intro p
  change (sourceInfer k p).map translated = QuietTerminal.inferred (proofMap h p)
  cases p with
  | original p =>
    cases e : atomInfer k p with
    | none =>
      rw [sourceInfer,e,proofMap,inputNone h e]
      change none = (if invalidCertificate.audit k (ordinary h).goal then some (ordinary h).goal else none)
      rw [invalidAudit h]
      rfl
    | some j =>
      let i := Input.closedInput h (Fm.eqN j.1 j.2) p ((atomInferExact _ _ _).mp e)
      have hi : input h p=some i := inputSome h e
      have gj := inputGoal h e hi
      rw [sourceInfer,e,proofMap,hi]
      change some (translated j) = some i.goal
      rw [gj]
  | certified p t =>
    cases e : atomInfer k p with
    | none =>
      rw [sourceInfer,e,proofMap,inputNone h e]
      change none = (if invalidCertificate.audit k (ordinary h).goal then some (ordinary h).goal else none)
      rw [invalidAudit h]
      rfl
    | some j =>
      let i := Input.closedInput h (Fm.eqN j.1 j.2) p ((atomInferExact _ _ _).mp e)
      have hi : input h p=some i := inputSome h e
      have gj := inputGoal h e hi
      rw [sourceInfer,e,proofMap,hi]
      change (if t.audit k (translated j) then some j else none).map translated =
        (if t.audit k i.goal then some i.goal else none)
      rw [gj]
      split <;> rfl

#print axioms inferenceCommutes
end OrdinalAnalysisAdapters.GuardedStockTransport

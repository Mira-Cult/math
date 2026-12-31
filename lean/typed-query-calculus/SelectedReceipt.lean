import NativeLongAskStepCheck

namespace NativeQuery.SelectedReceipt
open NativeLongAsk

/-- Every actual selected reduction has a finite verifier certificate;
    its endpoint and reply are exactly those of the source step. -/
theorem verifyComplete {t o u} (h : Selected t o u) :
    ∃ c : StepCode, verifyStep t c = some ⟨o,⟨u,h⟩⟩ := by
  induction h with
  | beta hv =>
    rename_i a b x
    refine ⟨.beta,?_⟩
    have hval : isValue x = true := by cases hv <;> rfl
    simp [verifyStep,hval]
  | typeBeta =>
    exact ⟨.typeBeta,by simp [verifyStep]⟩
  | reply n hv =>
    rename_i f
    refine ⟨.reply n,?_⟩
    have hval : isValue f = true := by cases hv <;> rfl
    simp [verifyStep,hval]
  | appL h ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨.appL c,by simp [verifyStep,hc]⟩
  | appR hv h ih =>
    rename_i f a b o
    obtain ⟨c,hc⟩ := ih
    have hval : isValue f = true := by cases hv <;> rfl
    exact ⟨.appR c,by simp [verifyStep,hval,hc]⟩
  | spec h ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨.spec c,by simp [verifyStep,hc]⟩
  | ask h ih =>
    obtain ⟨c,hc⟩ := ih
    exact ⟨.ask c,by simp [verifyStep,hc]⟩

theorem sourceReceipt {t o u} (h : Selected t o u) :
    ∃ r : SourceReceipt, r.before = t ∧ r.after = u ∧ r.label = o ∧ r.ok = true := by
  obtain ⟨c,hc⟩ := verifyComplete h
  refine ⟨⟨t,u,o,c⟩,rfl,rfl,rfl,?_⟩
  simp [SourceReceipt.ok,stepResult,hc]

#print axioms verifyComplete
#print axioms sourceReceipt
end NativeQuery.SelectedReceipt

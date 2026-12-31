import NativeLongAskStepCheck

/-! Deterministic selected source mode and total existence at the nominated observation. Independent of any coded receipt or arithmetic theory. -/
namespace NativeLongAsk
def labelMode : Option Nat→Nat | none=>1 | some _=>2

def sourceMode : Term→Nat
  | .var _ | .lam .. | .gen .. => 0
  | .app f a =>
    if isValue f then
      if isValue a then match f with | .lam .. => 1 | _=>0
      else sourceMode a
    else sourceMode f
  | .spec f _ => if isValue f then match f with | .gen .. => 1 | _=>0 else sourceMode f
  | .ask f => if isValue f then 2 else sourceMode f

theorem Selected.notValue {t o u} (h : Selected t o u) : isValue t=false := by
  cases h <;> rfl

theorem mode_selected {t o u} (h : Selected t o u) : sourceMode t=labelMode o := by
  induction h with
  | beta hv => cases hv <;> rfl
  | typeBeta => rfl
  | reply n hv => cases hv <;> rfl
  | appL h ih => simp [sourceMode,h.notValue,ih]
  | appR hv h ih =>
    cases hv <;> unfold sourceMode <;> rw [h.notValue] <;> simpa [isValue] using ih
  | spec h ih => simp [sourceMode,h.notValue,ih]
  | ask h ih => simp [sourceMode,h.notValue,ih]

theorem mode_total (t : Term) (o : Option Nat) (h : sourceMode t=labelMode o) :
    ∃ u, Selected t o u := by
  induction t with
  | var i => cases o <;> simp [sourceMode,labelMode] at h
  | lam a b ih => cases o <;> simp [sourceMode,labelMode] at h
  | gen k b ih => cases o <;> simp [sourceMode,labelMode] at h
  | app f a ihf iha =>
    simp only [sourceMode] at h
    cases hf : isValue f with
    | false =>
      rw [hf] at h; simp at h
      obtain ⟨u,hu⟩ := ihf h
      exact ⟨_,.appL hu⟩
    | true =>
      cases ha : isValue a with
      | false =>
        simp [hf,ha] at h
        obtain ⟨u,hu⟩ := iha h
        exact ⟨_,.appR (valueOf hf) hu⟩
      | true =>
        simp [hf,ha] at h
        cases f <;> cases o <;> simp [labelMode] at h
        exact ⟨_,.beta (valueOf ha)⟩
  | spec f a ih =>
    simp only [sourceMode] at h
    cases hf : isValue f with
    | false =>
      simp [hf] at h
      obtain ⟨u,hu⟩ := ih h
      exact ⟨_,.spec hu⟩
    | true =>
      simp [hf] at h
      cases f <;> cases o <;> simp [labelMode] at h
      exact ⟨_,.typeBeta _ _ _⟩
  | ask f ih =>
    simp only [sourceMode] at h
    cases hf : isValue f with
    | false =>
      simp [hf] at h
      obtain ⟨u,hu⟩ := ih h
      exact ⟨_,.ask hu⟩
    | true =>
      simp [hf] at h
      cases o with
      | none => contradiction
      | some n => exact ⟨_,.reply n (valueOf hf)⟩

end NativeLongAsk

import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelActions
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

theorem observeLevel {k : Nat} {Γ : List Ty} {v : Checked Γ O} (hv : Within k v) : Within k (observe v) :=
  Within.tick (Within.app hv (Within.num 0))

theorem numeralMakerLevel {k : Nat} (hk : 1≤k) : Within k numeralMaker := by
  have hS := padLevel (k:=k) StepForm 1 (by decide) (by simp [valueType,Ty.level])
  have hB := padLevel (k:=k) NumBodyForm 1 (by decide) (by simp [valueType,Ty.level])
  unfold numeralMaker
  level_solve
  all_goals first | rfl | trivial | (simp [X,F,NumBody,Ty.level,valueType] <;> omega)

theorem rawPortGroundLevel (k : Nat) : Within k rawPortGround := by unfold rawPortGround; level_solve

theorem rawPortRequestLevel {k : Nat} (hk : 1≤k) : Within k rawPortRequest := by
  have hN := padLevel (k:=k) Form.numeral 0 (by decide) (by simpa [Form.numeral,valueType,Ty.level] using hk)
  have hF := padLevel (k:=k) (.arr Form.numeral .out) 0 (by decide) (by simpa [Form.numeral,valueType,Ty.level] using hk)
  have hM := numeralMakerLevel hk
  unfold rawPortRequest
  apply Within.lam (by simpa [Form.numeral,valueType,Ty.level] using hk)
  apply Within.tick
  apply Within.lam (by simp [Ty.level])
  apply Within.letIn Within.draw
  apply Within.letIn
  · level_solve
    all_goals first | rfl | trivial | (simp [Form.numeral,valueType,Ty.level] <;> omega)
  · exact observeLevel (Within.top (pf:=valueTypePF .out 0 (by decide)) (by simp [valueType,Ty.level]))

theorem portGroundLevel (k : Nat) : Within k portGround :=
  Within.app (padLevel .out 0 (by decide) (by simp [valueType,Ty.level])) (rawPortGroundLevel k)

theorem portRequestLevel {k : Nat} (hk : 1≤k) : Within k portRequest :=
  Within.app (padLevel Form.request 0 (by decide) (by simpa [Form.request,Form.numeral,valueType,Ty.level] using hk)) (rawPortRequestLevel hk)

#print axioms numeralMakerLevel
#print axioms portRequestLevel
end Aperture.Graded.Port.DirectReader

import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelBase
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

macro "level_step" : tactic => `(tactic|
  first | assumption | exact Within.num _ | exact Within.draw | apply Within.var | apply Within.top | apply Within.lam | apply Within.app | apply Within.letIn | apply Within.tick | apply Within.weaken | apply Within.recur | apply Within.gen | apply Within.spec | apply Within.appendEnv | apply Within.castType | apply Within.castEnv | apply Within.ifZero)
macro "level_solve" : tactic => `(tactic| (repeat' level_step) <;> (try solve | simp only [Ty.level,valueType,Nat.zero_max,Nat.max_zero] at * <;> omega))

theorem defaultValLevel {k : Nat} (a : Form) (z : Nat) (h : a.fits z)
    (Γ : List Ty) (D : (i : Fin z) → Checked Γ (.var i.val))
    (ha : (valueType a).level≤k) (hd : ∀ i, Within k (D i)) : Within k (defaultVal a z h Γ D) := by
  induction a generalizing z Γ with
  | out => unfold defaultVal; level_solve
  | slot i => unfold defaultVal; exact hd _
  | arr a b ia ib =>
    simp only [valueType,Ty.level] at ha
    unfold defaultVal
    apply Within.lam (by omega)
    apply ib
    · omega
    · intro i; exact Within.weaken (hd i) _
  | closed b ih =>
    simp only [valueType,Ty.level,Nat.zero_max] at ha
    unfold defaultVal
    apply Within.gen
    · simpa [Ty.level] using ha
    · apply Within.lam (by simp [Ty.level])
      apply ih
      · omega
      · intro i; apply Within.castType; exact Within.top (by simp [Ty.level])
  | fold b ih =>
    simp only [valueType,Ty.level,Nat.zero_max] at ha
    unfold defaultVal
    apply Within.gen
    · simpa [Ty.level] using ha
    · apply Within.lam (by simp [Ty.level])
      apply ih
      · omega
      · intro i; apply Within.castType; exact Within.top (by simp [Ty.level])

theorem selfInst (b : Form) (h : b.fits 1) :
  (Ty.arr (.var 0) (valueType b)).instantiate (.var 0) = Ty.arr (.var 0) (valueType b) :=
  substClosed (Ty.arr (.var 0) (valueType b)) 1 ⟨by change 0<1;omega,valueTypeClosed _ _ h⟩ _ (by intro i hi; cases i with | zero => rfl | succ i => omega)

theorem padLevel {k : Nat} (a : Form) (z : Nat) (h : a.fits z)
    (ha : (valueType a).level≤k) : Within k (pad a z h) := by
  induction a generalizing z with
  | out | slot => unfold pad; level_solve
  | arr a b ia ib =>
    simp only [valueType,Ty.level] at ha
    unfold pad
    have h1 := ia z ((Bool.and_eq_true _ _).mp h).1 (by omega)
    have h2 := ib z ((Bool.and_eq_true _ _).mp h).2 (by omega)
    level_solve
    all_goals (try simp only [Ty.level,valueType,Nat.zero_max,Nat.max_zero] at *) <;> omega
  | closed b ih =>
    simp only [valueType,Ty.level,Nat.zero_max] at ha
    unfold pad
    have hB := ih 1 h (by omega)
    level_solve
    all_goals
      first | omega | (rw [selfInst b h]; simp only [Ty.level,Nat.zero_max]; omega)
  | fold b ih =>
    obtain ⟨hb,_⟩ := (Bool.and_eq_true _ _).mp h
    simp only [valueType,Ty.level,Nat.zero_max] at ha
    unfold pad
    have hB := ih 1 hb (by omega)
    level_solve
    all_goals
      first | omega | (rw [selfInst b hb]; simp only [Ty.level,Nat.zero_max]; omega)

#print axioms defaultValLevel
#print axioms padLevel
end Aperture.Graded.Port.DirectReader

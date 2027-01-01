import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelForm
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

theorem padByShapeLevel {k : Nat} {a : Form} (w : WireShape a) (z : Nat) (h : a.fits z)
    (ha : (valueType a).level≤k) : Within k (padByShape w z h) := by
  induction w generalizing z with
  | blank a => exact padLevel _ _ _ ha
  | marked a => unfold padByShape; level_solve
  | @arr a b wa wb ia ib =>
    simp only [valueType,Ty.level] at ha
    have h1 := ia z ((Bool.and_eq_true _ _).mp h).1 (by omega)
    have h2 := ib z ((Bool.and_eq_true _ _).mp h).2 (by omega)
    unfold padByShape; level_solve
    all_goals (try simp only [Ty.level,valueType,Nat.zero_max,Nat.max_zero] at *) <;> omega
  | @closed b wb ih => exact padLevel _ _ _ ha
  | @fold b wb ih => exact padLevel _ _ _ ha

theorem wireDirLevel {k : Nat} {a : Form} (w : WireShape a) (dir : Bool) (z : Nat) (h : a.fits z)
    (ha : (valueType a).level≤k) : Within k (wireTermDir w dir z h) := by
  induction w generalizing z dir with
  | blank a => exact Within.lam (pf:=valueTypePF a z h) ha (Within.tick (Within.top (pf:=valueTypePF a z h) ha))
  | marked a =>
    have hp := padLevel a z h ha
    unfold wireTermDir; level_solve
  | @arr a b wa wb ia ib =>
    have hP := padLevel (.arr a b) z h ha
    have hQ := padByShapeLevel (.arr wa wb) z h ha
    have hF : Within k (if dir then pad (.arr a b) z h else padByShape (.arr wa wb) z h) := by split <;> assumption
    have hG : Within k (if dir then padByShape (.arr wa wb) z h else pad (.arr a b) z h) := by split <;> assumption
    simp only [valueType,Ty.level] at ha
    have h1 := ia (!dir) z ((Bool.and_eq_true _ _).mp h).1 (by omega)
    have h2 := ib dir z ((Bool.and_eq_true _ _).mp h).2 (by omega)
    unfold wireTermDir
    level_solve
    all_goals (try simp only [Ty.level,valueType,Nat.zero_max,Nat.max_zero] at *) <;> omega
  | @closed b wb ih =>
    have hP := padLevel (.closed b) z h ha
    simp only [valueType,Ty.level,Nat.zero_max] at ha
    have hB := ih dir 1 h (by omega)
    unfold wireTermDir; level_solve
    all_goals first | omega | (rw [selfInst b h]; simp only [Ty.level,Nat.zero_max]; omega)
  | @fold b wb ih =>
    have hP := padLevel (.fold b) z h ha
    obtain ⟨hb,_⟩ := (Bool.and_eq_true _ _).mp h
    simp only [valueType,Ty.level,Nat.zero_max] at ha
    have hB := ih dir 1 hb (by omega)
    unfold wireTermDir; level_solve
    all_goals first | omega | (rw [selfInst b hb]; simp only [Ty.level,Nat.zero_max]; omega)

#print axioms padByShapeLevel
#print axioms wireDirLevel
end Aperture.Graded.Port.DirectReader

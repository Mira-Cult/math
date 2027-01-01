import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderDirected
import ParameterFreeReaders.ChronologicalLevel
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

def Within (k : Nat) {Γ : List Ty} {A : Ty} (x : Checked Γ A) : Prop := LevelTyped k Γ x.term A

theorem plainLevel (a : Form) (h : a.plain) : (valueType a).level=0 := by
  induction a with
  | out | slot => rfl
  | arr a b ia ib =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
    simp [valueType,Ty.level,ia ha,ib hb]
  | closed | fold => contradiction

theorem valueLevel (a : Form) (z : Nat) (h : a.fits z) : (valueType a).level≤a.level+1 := by
  induction a generalizing z with
  | out | slot => simp [valueType,Ty.level,Form.level]
  | arr a b ia ib =>
    obtain ⟨ha,hb⟩ := (Bool.and_eq_true _ _).mp h
    simp only [valueType,Ty.level,Form.level]
    exact Nat.max_le.mpr ⟨Nat.le_trans (ia _ ha) (Nat.add_le_add_right (Nat.le_max_left _ _) 1), Nat.le_trans (ib _ hb) (Nat.add_le_add_right (Nat.le_max_right _ _) 1)⟩
  | closed b ih => simpa [valueType,Ty.level,Form.level] using Nat.add_le_add_right (ih 1 h) 1
  | fold b ih =>
    obtain ⟨hb,hp⟩ := (Bool.and_eq_true _ _).mp h
    simp [valueType,Ty.level,Form.level,plainLevel b hp]

theorem formAtLevel {m d z : Nat} {a : Form} (h : a.check m d z) : AtLevel (m+1) (valueType a) := by
  obtain ⟨hf,hl,_⟩:=Form.checked.mp h
  exact ⟨valueTypePF _ _ hf,Nat.le_trans (valueLevel _ _ hf) (Nat.add_le_add_right hl 1)⟩

theorem typeRenLevel (a : Ty) (σ : Nat→Nat) : (a.rename σ).level=a.level := by
  induction a generalizing σ with
  | nat | var => rfl
  | arr a b ia ib => simp [Ty.rename,Ty.level,ia,ib]
  | all a ih => simp [Ty.rename,Ty.level,ih]

namespace Within
variable {k : Nat} {Γ Δ : List Ty} {A B : Ty}

theorem num (n : Nat) : Within k (Checked.num (Γ:=Γ) n) := LevelTyped.num
theorem draw : Within k (Checked.draw (Γ:=Γ)) := LevelTyped.draw
theorem var {i : Nat} {h : Γ[i]?=some A} {pf : A.parameterFree} (hl : A.level≤k) : Within k (Checked.var i h pf) := LevelTyped.var h ⟨pf,hl⟩
theorem top {pf : A.parameterFree} (hl : A.level≤k) : Within k (Checked.top (Γ:=Γ) pf) := LevelTyped.var rfl ⟨pf,hl⟩
theorem lam {pf : A.parameterFree} {b : Checked (A::Γ) B} (hl : A.level≤k) (hb : Within k b) : Within k (Checked.lam pf b) := LevelTyped.lam ⟨pf,hl⟩ hb
theorem app {f : Checked Γ (.arr A B)} {x : Checked Γ A} (hf : Within k f) (hx : Within k x) : Within k (Checked.app f x) := LevelTyped.app hf hx
theorem letIn {x : Checked Γ A} {b : Checked (A::Γ) B} (hx : Within k x) (hb : Within k b) : Within k (Checked.letIn x b) := LevelTyped.app (LevelTyped.lam hx.atLevel hb) hx
theorem weaken {x : Checked Γ A} (hx : Within k x) (B : Ty) : Within k (x.weaken B) := hx.weakenTerm B
theorem tick {x : Checked Γ A} (hx : Within k x) : Within k (Checked.tick x) := letIn draw (weaken hx .nat)
theorem gen {hc : A.closedAt 1} {x : Checked (Γ.map (Ty.rename Nat.succ)) A} (hl : A.level+1≤k) (hx : Within k x) : Within k (Checked.gen hc x) := LevelTyped.gen hc hl hx
theorem spec {D : Ty} {hd : D.parameterFree} {hr : (A.instantiate D).parameterFree} {x : Checked Γ (.all A)}
    (hD : D.level≤k) (hR : (A.instantiate D).level≤k) (hx : Within k x) : Within k (Checked.spec D hd hr x) := LevelTyped.spec ⟨hd,hD⟩ ⟨hr,hR⟩ hx
theorem appendEnv {x : Checked [] A} (hx : Within k x) (Γ : List Ty) : Within k (Checked.appendEnv x Γ) := hx.closedInContext Γ
theorem castType {x : Checked Γ A} (h : A=B) (hx : Within k x) : Within k (Checked.castType h x) := by cases h; exact hx
theorem castEnv {x : Checked Γ A} (h : Γ=Δ) (hx : Within k x) : Within k (Checked.castEnv h x) := by cases h; exact hx
theorem recur {n : Checked Γ .nat} {z : Checked Γ A} {s : Checked Γ (.arr .nat (.arr A A))}
    (hn : Within k n) (hz : Within k z) (hs : Within k s) : Within k (Checked.recur n z s) := LevelTyped.recur hn hz hs

theorem ifZero {n : Checked Γ .nat} {z s : Checked Γ A} (hn : Within k n) (hz : Within k z) (hs : Within k s) : Within k (Checked.ifZero n z s) := by
  unfold Checked.ifZero
  apply app
  · apply recur hn
    · apply lam (by simp [Ty.level]); exact weaken hz _
    · apply lam (by simp [Ty.level]); apply lam
      · simpa [Ty.level] using hz.atLevel.2
      · apply weaken; apply weaken; apply lam (by simp [Ty.level]); exact weaken hs _
  · exact num 0
end Within

#print axioms valueLevel
#print axioms Within.ifZero
end Aperture.Graded.Port.DirectReader

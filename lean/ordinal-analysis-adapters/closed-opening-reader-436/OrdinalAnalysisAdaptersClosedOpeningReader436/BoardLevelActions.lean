import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardLevelWire
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders Checked

theorem feedTermLevel {k : Nat} {Γ : List Ty} (A D : Form) (z : Nat)
    (ha : A.fits z) (hd : D.fits z) (f : Checked Γ (valueType (.arr D A))) (x : Checked Γ (valueType D))
    (hf : Within k f) (hx : Within k x) : Within k (feedTerm A D z ha hd f x) := by
  have hF := hf.atLevel.2
  have hP := padLevel (.arr D A) z (by simp [Form.fits,ha,hd]) hF
  simp only [valueType,Ty.level] at hF
  unfold feedTerm; level_solve
  all_goals (try simp only [Ty.level,valueType,Nat.zero_max,Nat.max_zero] at *) <;> omega

theorem bindArrowLevel {k : Nat} {Γ : List Ty} (A B : Form) (z : Nat)
    (ha : A.fits z) (hb : B.fits z) (body : Checked (valueType A::Γ) (valueType B))
    (hl : (valueType (.arr A B)).level≤k) (hB : Within k body) : Within k (bindArrow A B z ha hb body) := by
  have hP := padLevel (.arr A B) z (by simp [Form.fits,ha,hb]) hl
  simp only [valueType,Ty.level] at hl
  unfold bindArrow; level_solve
  all_goals omega

theorem bindClosedLevel {k : Nat} {Γ : List Ty} (B : Form) (z : Nat) (hb : B.fits 1)
    (body : Checked (.var 0::Γ.map (Ty.rename Nat.succ)) (valueType B))
    (hl : (valueType (.closed B)).level≤k) (hB : Within k body) : Within k (bindClosed B z hb body) := by
  have hP := padLevel (.closed B) z hb hl
  simp only [valueType,Ty.level,Nat.zero_max] at hl
  unfold bindClosed; level_solve
  all_goals omega

theorem bindFoldLevel {k : Nat} {Γ : List Ty} (B : Form) (z : Nat) (hb : B.fits 1) (hp : B.plain)
    (body : Checked (.var 0::Γ.map (Ty.rename Nat.succ)) (valueType B))
    (hl : (valueType (.fold B)).level≤k) (hB : Within k body) : Within k (bindFold B z hb hp body) := by
  have hP := padLevel (.fold B) z (by simp [Form.fits,hb,hp]) hl
  simp only [valueType,Ty.level,Nat.zero_max] at hl
  unfold bindFold; level_solve
  all_goals omega

theorem openingLevel {k : Nat} {Γ : List Ty} (B D : Form) (z : Nat)
    (hb : B.fits 1) (hd : D.fits z) (hp : (Form.plug D B).fits z)
    (f : Checked Γ (.all (.arr (.var 0) (valueType B)))) (dd : Checked Γ (valueType D))
    (hi : Within k f) (hj : Within k dd) (hR : (valueType (Form.plug D B)).level≤k) : Within k (openingTerm B D z hb hd hp f dd) := by
  unfold openingTerm
  apply Within.app _ hj
  apply Within.castType
  apply Within.spec hj.atLevel.2 _ hi
  rw [instantiatedBody B D hb]
  exact Nat.max_le.mpr ⟨hj.atLevel.2,hR⟩

theorem sealClosedDirLevel {k : Nat} {Γ : List Ty} (B D : Form) (z : Nat)
    (hb : B.fits 1) (hd : D.fits z) (hp : (Form.plug D B).fits z)
    (f : Checked Γ (valueType (.closed B))) (dd : Checked Γ (valueType D))
    (hi : Within k f) (hj : Within k dd) (hR : (valueType (Form.plug D B)).level≤k) : Within k (sealClosedDir B D z hb hd hp f dd) := by
  have hl := hi.atLevel.2
  have hP := padLevel (.closed B) z hb hl
  have hw := wireDirLevel (markedShape D B) false z hp hR
  unfold sealClosedDir
  apply Within.letIn hi
  apply Within.tick
  apply Within.app (Within.appendEnv hw _)
  apply openingLevel _ _ _ _ _ _ _ _ _ (Within.weaken hj _) hR
  exact Within.app (Within.appendEnv hP _) (Within.top (pf:=valueTypePF (.closed B) z hb) hl)

theorem sealFoldDirLevel {k : Nat} {Γ : List Ty} (B D : Form) (z : Nat)
    (hb : B.fits 1) (hpB : B.plain) (hd : D.fits z) (hp : (Form.plug D B).fits z)
    (f : Checked Γ (valueType (.fold B))) (dd : Checked Γ (valueType D))
    (hi : Within k f) (hj : Within k dd) (hR : (valueType (Form.plug D B)).level≤k) : Within k (sealFoldDir B D z hb hpB hd hp f dd) := by
  have hl := hi.atLevel.2
  have hP := padLevel (.fold B) z (by simp [Form.fits,hb,hpB]) hl
  have hw := wireDirLevel (markedShape D B) false z hp hR
  unfold sealFoldDir
  apply Within.letIn hi
  apply Within.tick
  apply Within.app (Within.appendEnv hw _)
  apply openingLevel _ _ _ _ _ _ _ _ _ (Within.weaken hj _) hR
  exact Within.app (Within.appendEnv hP _) (Within.top (pf:=valueTypePF (.fold B) z (by simp [Form.fits,hb,hpB])) hl)

theorem predecessorLevel {k : Nat} {Γ : List Ty} (n : Checked Γ .nat) (hn : Within k n) : Within k (predecessor n) := by unfold predecessor; level_solve

theorem selectListLevel {k : Nat} {Γ : List Ty} {A : Ty} (n : Checked Γ .nat)
    (xs : List (Checked Γ A)) (fallback : Checked Γ A) (hn : Within k n)
    (hx : ∀ x∈xs, Within k x) (hf : Within k fallback) : Within k (selectList n xs fallback) := by
  induction xs generalizing n with
  | nil => exact hf
  | cons x xs ih =>
    unfold selectList
    exact Within.ifZero hn (hx _ (by simp)) (ih _ (predecessorLevel _ hn) (fun a ha=>hx a (by simp [ha])))

theorem chooseMenuLevel {k : Nat} {Γ : List Ty} {A : Ty} (xs : List (Checked Γ A)) (fallback : Checked Γ A)
    (hx : ∀ x∈xs, Within k x) (hf : Within k fallback) : Within k (chooseMenu xs fallback) := by
  unfold chooseMenu
  apply Within.letIn Within.draw
  apply selectListLevel
  · exact Within.top (by simp [Ty.level])
  · intro x h
    obtain ⟨y,hy,rfl⟩:=List.mem_map.mp h
    exact Within.weaken (hx y hy) _
  · exact Within.weaken hf _

#print axioms sealClosedDirLevel
#print axioms sealFoldDirLevel
#print axioms chooseMenuLevel
end Aperture.Graded.Port.DirectReader

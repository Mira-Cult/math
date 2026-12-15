import ApertureHeightRoles

/-! k=4 discriminator. Two class inputs answer identically on the
    newest real, but the same retained hyperclass separates them. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram

def coord (R C F : Nat) : Store 1 :=
  Bridge.cons R (Bridge.cons C (fun _ => F))

theorem four (M : Henkin 4) :
    ∃ R X C D F G H,
      (∀ z, ¬Member M .nat z R ∧ Member M .nat z X) ∧
      (∀ z, ¬Fiber M .real C R z ∧ ¬Fiber M .real D R z) ∧
      (∀ z, ¬Fiber M .real C X z ∧ Fiber M .real D X z) ∧
      Read M G .zero (coord R C F) ∧ Cons M G (coord R D F) H ∧
      (∀ z, ¬Selected M G 1 .zero z ∧ ¬Selected M H 1 .zero z) ∧
      (∀ i z, ¬Selected M G 2 i z ∧ Selected M H 2 i.succ z) := by
  have all : Test M .nat (fun _ => True) :=
    (Form.eq M (s := .nat) (by decide) (Atom.zero _) (Atom.zero _)).iffOf
      (fun _ => ⟨fun _ => trivial,fun _ => Equal.refl (by decide) .zero⟩)
  obtain ⟨R,e⟩ := Test.comprehension (s := .nat) (P := fun _ => ¬True) (by decide) all.neg
  obtain ⟨X,u⟩ := Test.comprehension (s := .nat) (P := fun _ => True) (by decide) all
  have q : Uniform M .real (fun Y _ => Member M .nat .zero Y) :=
    fun _ y _ => Form.mem M (s := .nat) (by decide) (.zero _) y
  have t : Uniform M .real (fun _ _ => Member M .nat .zero R) :=
    fun a _ _ => Form.mem M (s := .nat) (by decide) (.zero _) (a .real R)
  obtain ⟨C,c,_⟩ := Uniform.graph (s := .real) (M := M) (R := fun _ _ => Member M .nat .zero R) t (by decide) (by decide)
  obtain ⟨D,d,_⟩ := Uniform.graph (s := .real) (M := M) (R := fun Y _ => Member M .nat .zero Y) q (by decide) (by decide)
  have hi : Uniform M .cls (fun Y z => Fiber M .real Y X z) :=
    fun a y z => Form.fiber M (s := .real) (by decide) y (a .real X) z
  obtain ⟨F,f,_⟩ := Uniform.graph (s := .cls) (M := M) (R := fun Y z => Fiber M .real Y X z) hi (by decide) (by decide)
  obtain ⟨G,g⟩ := fillAll M (by decide) (coord R C F)
  obtain ⟨H,h⟩ := extend M (by decide) G (coord R D F)
  have E (z) : ¬ Member M .nat z R := fun p => (e z).mp p trivial
  have U (z) : Member M .nat z X := (u z).mpr trivial
  have off (Y z) : ¬ Fiber M .real C Y z := fun p => E _ ((c Y z).mp p)
  have same (z) : ¬ Fiber M .real D R z := fun p => E _ ((d R z).mp p)
  have on (z) : Fiber M .real D X z := (d X z).mpr (U _)
  refine ⟨R,X,C,D,F,G,H,fun z => ⟨E z,U z⟩,fun z => ⟨off R z,same z⟩,
    fun z => ⟨off X z,on z⟩,g _,h,?_,?_⟩
  · intro z
    change ¬Apply M .nat (G 0) (G 1) .zero z ∧ ¬Apply M .nat (H 0) (H 1) .zero z
    erw [applyAt (by decide) (g .zero 0),familyAt (by decide) (g .zero 1),
      applyAt (by decide) (h.here 0),familyAt (by decide) (h.here 1)]
    exact ⟨off R z,same z⟩
  · intro i z
    change ¬Apply M .real (G 1) (G 2) i z ∧ Apply M .real (H 1) (H 2) i.succ z
    erw [applyAt (by decide) (g .zero 1),familyAt (by decide) (g i 2),
      freshAt (by decide) (h 1) (h 2),familyAt (by decide) (g i 2)]
    exact ⟨fun p => off X z ((f C z).mp p),(f D z).mpr (on z)⟩

end Aperture.Names.Mixed.Height

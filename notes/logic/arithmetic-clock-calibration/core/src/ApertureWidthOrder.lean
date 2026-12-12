import ApertureOmegaFront

/-! A rootless order at a *fixed* grade. The first digit is the
width, not a choice of a new grade. The two successor codes reconstruct
the width tags of the existing all-width PR recognizer. -/
namespace Aperture.Levels.Widths
open Tree Descent Bridge Batch

def earlier (g : Nat) (y x : Nat) :=
  (decode y).1 < (decode x).1 ∨
  (decode y).1 = (decode x).1 ∧
    (Graded.Code.historyOrder g (decode x).1).lt (decode y).2 (decode x).2

theorem atIndex (g : Nat) (r y s x : Nat) :
    earlier g (encode r y) (encode s x) ↔
      r < s ∨ r = s ∧ (Graded.Code.historyOrder g s).lt y x := by
  simp only [earlier,decoded]

theorem wellFounded (g : Nat) : WellFounded (earlier g) := by
  have p : ∀ r x, Acc (earlier g) (encode r x) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r old =>
      intro x
      induction x using (Graded.Code.historyOrder g r).wf.induction with
      | h x ih =>
        apply Acc.intro
        intro y h
        rw [←encoded y] at h ⊢
        rcases (atIndex _ _ _ _ _).mp h with s|⟨e,t⟩
        · exact old _ s _
        · rw [e]; exact ih _ t
  exact ⟨fun x => encoded x ▸ p (decode x).1 (decode x).2⟩

theorem transitive {g : Nat} {x y z : Nat}
    (p : earlier g x y) (q : earlier g y z) : earlier g x z := by
  rcases p with h|⟨e,h⟩ <;> rcases q with t|⟨f,t⟩
  · exact Or.inl (Nat.lt_trans h t)
  · exact Or.inl (f ▸ h)
  · exact Or.inl (e.symm ▸ t)
  · rw [f] at h
    exact Or.inr ⟨e.trans f,(Graded.Code.historyOrder _ _).trans h t⟩

theorem linear (g : Nat) (x y : Nat) : x = y ∨ earlier g x y ∨ earlier g y x := by
  rcases Nat.lt_trichotomy (decode x).1 (decode y).1 with e|e|e
  · exact Or.inr (Or.inl (Or.inl e))
  · rcases (Graded.Code.historyOrder g (decode y).1).total (decode x).2 (decode y).2 with h|h|h
    · exact Or.inl ((encoded x).symm.trans (by rw [e,h,encoded]))
    · exact Or.inr (Or.inl (Or.inr ⟨e,h⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨e.symm,by rw [e]; exact h⟩))
  · exact Or.inr (Or.inr (Or.inl e))

noncomputable def widths (g : Nat) : Order where
  lt := earlier g
  test := fun _ _ => Classical.propDecidable _
  irrefl := fun _ h => Or.elim h (Nat.lt_irrefl _)
    (fun t => (Graded.Code.historyOrder _ _).irrefl _ t.2)
  trans := transitive
  total := linear g
  wf := wellFounded g

def fork (p : PR 2) : PR 2 :=
  Code.ltIf (Omega.key 0) (Omega.key 1) (Code.inc .zero)
    (Code.eqIf (Omega.key 0) (Omega.key 1)
      p .zero)

def bare (g : Nat) := fork (Omega.along (Graded.Wide.program g) (Code.inc (.proj 0)))

theorem compareAt (g d y e x : Nat) :
    test (bare g) (encode d y) (encode e x) =
      if d < e then 1 else if d = e then test (Graded.Code.program g e) y x else 0 := by
  have h (u v : Nat) : test (bare g) u v =
      if (decode u).1 < (decode v).1 then 1 else if (decode u).1 = (decode v).1 then
        test (Graded.Wide.program g) (u+1) (v+1) else 0 := by
    unfold test bare fork Omega.along
    rw [Code.runLt,Code.runEq,Omega.keyCode,Omega.keyCode,Code.runTwo,Code.runInc,Code.runOne,Code.runOne]; rfl
  rw [h]
  simp only [decoded]
  by_cases p : d = e
  · subst d
    simp only [Nat.lt_irrefl,ite_false,ite_true]
    simpa only [Graded.Wide.rowRun,Graded.Wide.row] using Graded.Wide.fixedSlice g e y x
  · rw [ite_eq_right p,ite_eq_right p]

theorem characterized (g y x : Nat) :
    test (bare g) y x = if (widths g).lt y x then 1 else 0 := by
  rw [←encoded y,←encoded x,compareAt,Graded.Code.decides]
  simp only [widths,earlier,decoded]
  split <;> split <;> simp_all

theorem component (g d : Nat) :
    descent (Graded.Code.historyOrder g d) ≼ descent (widths g) :=
  Omega.descends (encode d) fun h =>
    (atIndex g _ _ _ _).mpr (Or.inr ⟨rfl,h⟩)

end Aperture.Levels.Widths

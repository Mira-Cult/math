import FiniteOrderAnalysis.Internal.ApertureHeightLaunch

/-! The least-number principle for genuine formulas at arbitrary
model indices. In particular, the least digit in an occupied column
is not assumed to be a standard numeral. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {i t x y : N}

def Lt (M : Henkin (vmax+3)) (x y : N) := ∃ t, Offset M t x y

theorem ltVisible (M : Henkin (vmax+3)) : Binary M (Lt M) := by
  intro Y a x y _ e h
  exact Form.some (s := .nat) (F := fun t z => Offset M t (x z) (y z)) numerals
    (Form.offset M (by omega) (.fresh _ _) e.old h.old)

theorem ltNext (M : Henkin (vmax+3)) (i : N) : Lt M i i.succ :=
  ⟨_,startOffset M (by omega) i⟩

theorem ltZero (M : Henkin (vmax+3)) (i : N) : ¬Lt M i .zero := by
  rintro ⟨t,e⟩
  exact notZero M (by omega) _ (Equal.symm (by omega) e)

theorem casesNum (M : Henkin (vmax+3)) (i : N) :
    Equal M i .zero ∨ ∃ t : N, Equal M i t.succ := by
  let P (i : N) := Equal M i .zero ∨ ∃ t : N, Equal M i t.succ
  have q : Test M .nat P := Form.disj
    (Form.eq M (s := .nat) numerals (.fresh _ _) (.zero _))
    (Form.some (s := .nat) (a := ext .nat base) (F := fun t y => Equal M y.1 t.succ)
      numerals
      (Form.eq M (s := .nat) numerals (.old (.fresh _ _)) (.next (.fresh _ _))))
  exact Test.induct (by omega) q (Or.inl (Equal.refl (by omega) _))
    (fun t _ => Or.inr ⟨t,Equal.refl (by omega) _⟩) i

theorem ltStep (p : Lt M x y.succ) : Equal M y x ∨ Lt M x y := by
  obtain ⟨t,e⟩ := p
  have v : Test M .nat (fun i => Offset M i x y.succ) :=
    Form.offset M (by omega) (.fresh _ _) (.old (.fixed .nat x)) (.old (.fixed .nat y.succ))
  rcases casesNum M t with h|⟨i,h⟩
  · exact Or.inl (endOffset M (by omega) _ _ (Test.subst (P := fun a => Offset M a x y.succ) numerals v h e))
  · exact Or.inr ⟨i,(offsetStep M (by omega) _ _ _).mp (Test.subst (P := fun a => Offset M a x y.succ) numerals v h e)⟩

theorem least {P : N → Prop} (v : Unary M P) (l : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, Lt M y x → ¬P y := by
  apply Classical.byContradiction
  intro none
  let F (n : N) := ∀ y, Lt M y n → ¬P y
  have q : Test M .nat F := by
    refine Form.every (s := .nat) (a := ext .nat base) (F := fun y u =>
      Lt M y u.1 → ¬P y) numerals ?_
    have b := (root.next .nat).next .nat
    exact Form.arr (ltVisible M b (.fresh _ _) (.old (.fresh _ _))) (v b (.fresh _ _)).neg
  have full : ∀ n, F n := by
    apply Test.induct (by omega) q
    · exact fun y h => (ltZero M y h).elim
    intro n ih y h e
    rcases ltStep h with u|u
    · have z : Test M .nat P := v (root.next _) (.fresh _ _)
      exact none ⟨n,Test.subst numerals z (Equal.symm (by omega) u) e,ih⟩
    · exact ih y u e
  obtain ⟨x,e⟩ := l
  exact full x.succ x (ltNext M x) e

end Aperture.Names.Mixed.Height

import FiniteOrderAnalysis.Internal.ApertureOmegaClip

/-! Selection in an arbitrary diagram. No internal enumeration of
programs: one of the finitely many written calls is selected at the
least occupied first coordinate. -/
namespace Aperture.Names.Mixed.Numerics.Cut
open Z3Source Z3Source.Diagram Bridge Formula Levels.Omega

noncomputable section
variable {B : Base} {m : Nat}
open scoped Classical

theorem keyVal (i : Fin 2) (xs : Args B 2) :
    eval B (key i) xs = first (xs i) := by
  rw [Levels.Omega.key,evOne,evProj]; rfl

theorem columnVal (j : Nat) (y x : Q B) :
    two (column j) y x = two (Graded.Wide.program (j+1)) (second y) (second x) := by
  unfold two column
  rw [evTwo,evOne,evOne,evProj,evProj]; rfl

theorem chooseColumn (m : Nat) (a : Q B) :
    ∃ j, j ≤ m ∧ ∀ y x : Q B, first x = a →
      two (valve m) y x = two (Graded.Wide.program (j+1)) (second y) (second x) := by
  induction m with
  | zero => exact ⟨0,Nat.le_refl _,fun y x _ => columnVal 0 y x⟩
  | succ m ih =>
    have e (y x : Q B) (p : first x = a) : two (valve (m+1)) y x =
        if a = numeral B (m+1) then two (column (m+1)) y x else two (valve m) y x := by
      rw [← p]
      unfold two
      rw [valve,eqIf,keyVal,evConst]; rfl
    by_cases h : a = numeral B (m+1)
    · refine ⟨m+1,Nat.le_refl _,fun y x p => ?_⟩
      rw [e y x p,ite_eq_left h,columnVal]
    · obtain ⟨j,u,t⟩ := ih
      refine ⟨j,Nat.le_succ_of_le u,fun y x p => ?_⟩
      rw [e y x p,ite_eq_right h,t _ _ p]

theorem peel {x y : Q B} (h : two (clip m) y x = S 0)
    (l : ¬first y < first x) :
    first y = first x ∧ two (valve m) y x = S 0 := by
  have e : two (clip m) y x = if first y < first x then S 0 else
      if first y = first x then two (valve m) y x else 0 := by
    unfold two clip
    rw [ltIf,eqIf,keyVal,keyVal,evInc,evZero]; rfl
  rw [e,ite_eq_right l] at h
  split at h
  · exact ⟨by assumption,h⟩
  · exact (S_ne_zero _ h.symm).elim

def Occupied (M : Henkin (m+3)) (G : Nat) (z : NumTm) :=
  ∃ x, Height.Image M G x ∧ first (Colours.val M x) = Colours.val M z

theorem seen (M : Henkin (m+3)) (G : Nat) : Height.Unary M (Occupied M G) := by
  intro Y a z h v
  refine Form.some (s := .nat) (F := fun x b => Height.Image M G x ∧
    first (Colours.val M x) = Colours.val M (z b)) Height.numerals ?_
  exact Form.conj (Height.imageVisible M G (h.next .nat) (.fresh _ _))
    (same (Term.here (Colours.model M) _).first (Term.atom v.old))

theorem minimum {M : Henkin (m+3)} {G : Nat} {d : Nat}
    (c : Chain M (clip d) G) :
    ∃ (a : Q (Colours.model M)) (i x : NumTm), M.truth (record G i x) ∧
      first (Colours.val M x) = a ∧
      ∀ k y, M.truth (record G k y) → ¬first (Colours.val M y) < a := by
  obtain ⟨x,t⟩ := c.1.1 .zero
  obtain ⟨z,⟨y,⟨i,e⟩,b⟩,h⟩ := Height.least (seen M G)
    ⟨raw (first (Colours.val M x)),x,⟨.zero,t⟩,(lit_raw _).symm⟩
  refine ⟨Colours.val M z,i,y,e,b,?_⟩
  intro k v u w
  exact h (raw (first (Colours.val M v))) (Colours.val_lt.mpr (by
    rw [Colours.val_raw]; exact w)) ⟨v,⟨k,u⟩,(lit_raw _).symm⟩

end
end Aperture.Names.Mixed.Numerics.Cut

import AperturePortCuts

/-! At and above the grid, raising rows of the initial grid segment
absorbs the entire invalid prefix. Positions outside the segment are
unchanged, including every point of any terminal finite tail. -/
namespace Aperture.PositivePort.Rows
open Bridge Code Batch Descent Tree Segment
variable {A W : Order} {k : Nat} {p : PR 3}

def shift (x : Nat) := encode ((decode x).1 + 1) (decode x).2

theorem shiftUp (w : Grid W) : Up W W shift := by
  intro x y e
  have a := (row w (decode x).1 (decode x).2 (decode y).1 (decode y).2).mp (by
    rw [encoded,encoded];exact e)
  rw [shift,shift,row w]
  omega

theorem row0 (w : Grid W) (x y : Nat) : W.lt (encode 0 x) (shift y) :=
  (row w _ _ _ _).mpr (.inl (Nat.zero_lt_succ _))

theorem outside (t : Block W A) (x : Nat) (h : ¬ ∃ i, t.seq i = x) (j : Nat) :
    A.lt (t.seq j) x := by
  rcases A.total (t.seq j) x with e|e|e
  · exact (h ⟨j,e⟩).elim
  · exact e
  · exact (h (t.closed e)).elim

open scoped Classical in
noncomputable def raiseRow (t : Block W A) (x : Nat) :=
  if h : ∃ i, t.seq i = x then t.seq (shift (Classical.choose h)) else x

theorem move (t : Block W A) (i) :
    raiseRow t (t.seq i) = t.seq (shift i) := by
  unfold raiseRow
  split
  next h => rw [inject t.strict (Classical.choose_spec h)]
  next h => exact (h ⟨i,rfl⟩).elim

theorem stay (t : Block W A) {x} (h : ¬ ∃ i, t.seq i = x) :
    raiseRow t x = x := by
  unfold raiseRow
  split
  · contradiction
  · rfl

theorem up (w : Grid W) (t : Block W A) : Up A A (raiseRow t) := by
  intro x y v
  by_cases h : ∃ i, t.seq i = y
  · obtain ⟨j,rfl⟩ := h
    obtain ⟨i,rfl⟩ := t.closed v
    rw [move,move]
    exact t.strict (shiftUp w ((reflected t.strict _ _).mp v))
  · rw [stay t h]
    by_cases r : ∃ i, t.seq i = x
    · obtain ⟨i,rfl⟩ := r
      rw [move]
      exact outside t _ h _
    · rw [stay t r];exact v

theorem free (w : Grid W) (t : Block W A) (n x : Nat) :
    A.lt (t.seq (encode 0 n)) (raiseRow t x) := by
  by_cases r : ∃ i, t.seq i = x
  · obtain ⟨i,rfl⟩ := r
    rw [move]; exact t.strict (row0 w _ _)
  · rw [stay t r]; exact outside t _ r _

theorem large (g : 2 ≤ k) (s : Checked k p) (l : Laws p) (w : Grid W)
    (e : descent W ≼ descent (source g s l)) {q} (h : Recoded k p q) :
    Same (descent (source g s l)) (descent (Levels.order (portInput l h))) := by
  classical
  obtain ⟨t⟩ := starts e
  refine ⟨?_,?_⟩
  · rw [← sameGuide g s l h]
    exact guideLe _ _
  · let f (x) := if Valid p x then raiseRow t (decode x).1 else t.seq (encode 0 x)
    have v : Up (Levels.order (portInput l h)) (source g s l) f := by
      intro x y r
      change test (comparator p) x y = 1 at r
      rcases (standard l _ _).mp r with ⟨u,z,a⟩|⟨u,z⟩|⟨u,z,a⟩
      · simp only [f,ite_eq_right u,ite_eq_right z]
        exact t.strict ((row w _ _ _ _).mpr (.inr ⟨rfl,a⟩))
      · simp only [f,ite_eq_right u,ite_eq_left z]
        exact free w t _ _
      · simp only [f,ite_eq_left u,ite_eq_left z]
        exact up w t a
    exact Segment.fits v

end Aperture.PositivePort.Rows

namespace Aperture.PositivePort
open Bridge Code Descent Tree Segment Tier.Source
variable {k : Nat} {p : PR 3}

theorem sameRank (g : 2 ≤ k) (s : Checked k p) (l : Laws p) :
    ∃ i : Levels.Present k, Same (descent (source g s l)) (descent (Levels.order i)) := by
  obtain ⟨j,w⟩ := Rows.presentation g first
  by_cases e : descent (Levels.order j) ≼ descent (source g s l)
  · obtain ⟨q,h⟩ := transfer g s
    exact ⟨portInput l h,Rows.large g s l w e h⟩
  · exact Rows.small g w e

/-- A genuine order isomorphism, not only two rank bounds. This proof
is nonuniform: the small case uses a cut of the grid as an existential
parameter, not an algorithm for deciding which side of the grid we are on. -/
theorem sameOrder (g : 2 ≤ k) (s : Checked k p) (l : Laws p) :
    ∃ i : Levels.Present k, Nonempty (Identical (source g s l) (Levels.order i)) := by
  obtain ⟨i,e⟩ := sameRank g s l
  exact ⟨i,matched e⟩

theorem sameReader (g : 2 ≤ k) (s : Checked k p) (l : Laws p) :
    ∃ i : Levels.Present k, ∃ m : Identical (source g s l) (Levels.order i),
      guide m.go (Target.tree i.toInput false) = descent (source g s l) ∧
      guide m.back (descent (source g s l)) = Target.tree i.toInput false := by
  obtain ⟨i,⟨m⟩⟩ := sameOrder g s l
  refine ⟨i,m,?_⟩
  rw [(Target.orderCap i.toInput (Levels.order i) (fun _ _ => Iff.rfl)).1]
  refine ⟨guideEq _ _ _ m.rel,guideEq _ _ _ ?_⟩
  intro x y
  rw [← m.rel,m.right,m.right]

end Aperture.PositivePort

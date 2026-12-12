import AperturePortRestrict

/-! Realize every infinite initial order type without increasing the number
of stock sorts. The small case is a grid cut. Otherwise a grid inside
the desired order absorbs all points discarded by the supplied cut. -/
namespace Aperture.PositivePort
open Bridge Code Batch Descent Tree Segment
variable {A B W : Order} {k : Nat}

theorem Restrict.large (g : 2 ≤ k) (i : Levels.Present k) (x : Nat)
    (s : Same (descent A) (position (Levels.order i) x))
    (w : Rows.Grid W) (r : descent W ≼ descent A) :
    Same (descent A) (descent (Levels.order (input i x g))) := by
  classical
  obtain ⟨t⟩ := starts r
  have e : descent A ≼ descent (Levels.order i) :=
    Tree.trans s.1 (point _ _).le
  obtain ⟨u⟩ := starts e
  refine ⟨?_,?_⟩
  · apply Segment.fits (f := u.seq)
    intro a b h
    exact (edge i x _ _).mpr (.inr (.inr ⟨u.last s a,u.last s b,u.strict h⟩))
  · let v (b) := if h : (Levels.order i).lt b x then Classical.choose (u.all s h) else 0
    have inv {b} (h : (Levels.order i).lt b x) : u.seq (v b) = b := by
      dsimp only [v]
      rw [dite_eq_left h]
      exact Classical.choose_spec (u.all s h)
    let f (b) := if (Levels.order i).lt b x then Rows.raiseRow t (v b)
      else t.seq (encode 0 b)
    apply Segment.fits (f := f)
    intro a b h
    rcases (edge i x _ _).mp h with ⟨d,l,z⟩|⟨d,l⟩|⟨d,l,z⟩
    · simp only [f,ite_eq_right d,ite_eq_right l]
      exact t.strict ((Rows.row w _ _ _ _).mpr (.inr ⟨rfl,z⟩))
    · simp only [f,ite_eq_right d,ite_eq_left l]
      exact Rows.free w t _ _
    · simp only [f,ite_eq_left d,ite_eq_left l]
      apply Rows.up w t
      rw [← reflected u.strict,inv d,inv l]
      exact z

theorem initialStock (g : 2 ≤ k) (i : Levels.Present k) (x : Nat)
    (s : Same (descent A) (position (Levels.order i) x)) :
    StockType k A := by
  obtain ⟨j,w⟩ := Rows.presentation g first
  by_cases r : descent (Levels.order j) ≼ descent A
  · exact ⟨_,matched (Restrict.large g i x s w r)⟩
  · obtain ⟨t,h⟩ := Rows.small g w r
    exact ⟨t,matched h⟩

theorem lowerClosed (g : 2 ≤ k) (b : StockType k B) (r : descent A ≼ descent B) :
    StockType k A := by
  obtain ⟨i,⟨m⟩⟩ := b
  have e : descent A ≼ descent (Levels.order i) :=
    Tree.trans r (Segment.fits (f := m.go) (fun {_ _} v => (m.rel _ _).mpr v))
  by_cases h : descent (Levels.order i) ≼ descent A
  · exact ⟨i,matched ⟨e,h⟩⟩
  · obtain ⟨x,s⟩ := (initial (Levels.order i) _).mp h
    exact initialStock g i x s

/-- The checked stock order types are exactly all infinite order types
strictly below the fixed level. A is on all naturals; presentations up
to order isomorphism, not necessarily via a computable permutation. -/
theorem exactSpectrum (kg : 3 ≤ k) (A : Order) (full : Bool) :
    Earlier (descent A) (Levels.level k full) ↔ StockType k A := by
  constructor
  · intro v
    obtain ⟨i,h⟩ := Classical.not_forall.mp (mt (Levels.strict kg full _).mpr v)
    obtain ⟨x,s⟩ := (initial (Levels.order i) _).mp h
    exact initialStock (by omega) i x s
  · rintro ⟨i,⟨m⟩⟩ v
    exact Levels.proper kg i full
      (Tree.trans v (Segment.fits (f := m.go) (fun {_ _} e => (m.rel _ _).mpr e)))

theorem positiveSpectrum (kg : 3 ≤ k) (A : Order) (full : Bool) :
    Earlier (descent A) (Levels.level k full) ↔ PositiveType (show 2 ≤ k by omega) A :=
  (exactSpectrum kg A full).trans (orderTypes _ A)

theorem unionSpectrum (A : Order) (full : Bool) :
    Earlier (descent A) (Levels.horizon full) ↔ ∃ k, 3 ≤ k ∧ StockType k A := by
  constructor
  · intro v
    obtain ⟨k,e⟩ := Classical.not_forall.mp (mt (Levels.horizonSpec full _).mpr v)
    by_cases kg : 3 ≤ k
    · exact ⟨k,kg,(exactSpectrum kg A full).mp (fun h => e (fun _ => h))⟩
    · exact (e (fun t => (kg t).elim)).elim
  · rintro ⟨k,kg,t⟩ h
    exact (exactSpectrum kg A full).mpr t ((Levels.horizonSpec full _).mp h k kg)

theorem unionPositive (A : Order) (full : Bool) :
    Earlier (descent A) (Levels.horizon full) ↔
      ∃ k, ∃ kg : 3 ≤ k, PositiveType (show 2 ≤ k by omega) A := by
  rw [unionSpectrum]
  constructor
  · rintro ⟨k,g,t⟩;exact ⟨k,g,(orderTypes _ A).mp t⟩
  · rintro ⟨k,g,t⟩;exact ⟨k,g,(orderTypes (k := k) (by omega) A).mpr t⟩

end Aperture.PositivePort

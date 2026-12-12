import AperturePortBounds
import ApertureOrder

/-! Order comparison directly from the position and descent trees.
An initial-segment embedding is constructed by matching positions. -/
namespace Aperture.PositivePort.Segment
open Descent Tree
variable {A B : Order} {f : Nat → Nat}

def Up (A B : Order) (f : Nat → Nat) :=
  ∀ ⦃x y⦄, A.lt x y → B.lt (f x) (f y)

theorem reflected (h : Up A B f) (x y : Nat) : B.lt (f x) (f y) ↔ A.lt x y := by
  refine ⟨fun v => ?_,fun e => h e⟩
  rcases A.total x y with rfl|t|u
  · exact (B.irrefl _ v).elim
  · exact t
  · exact (B.irrefl _ (B.trans v (h u))).elim

theorem inject (h : Up A B f) {x y} (e : f x = f y) : x=y := by
  rcases A.total x y with t|t|t
  · exact t
  · have l := h t; rw [e] at l; exact (B.irrefl _ l).elim
  · have l := h t; rw [e] at l; exact (B.irrefl _ l).elim

theorem fits (h : Up A B f) : descent A ≼ descent B := by
  rw [← guideEq A B f (reflected h)]
  exact guideLe _ _

theorem point (A : Order) (x : Nat) : Earlier (position A x) (descent A) :=
  lowerSegment A (rootCovers A) (x := x) True.intro

theorem unique (A : Order) {x y} (h : Same (position A x) (position A y)) : x=y := by
  rcases A.total x y with t|t|t
  · exact t
  · exact ((reflects A _ _).mp t h.2).elim
  · exact ((reflects A _ _).mp t h.1).elim

structure Block (A B : Order) where
  seq : Nat → Nat
  eq : ∀ i, Same (position A i) (position B (seq i))

theorem starts (h : descent A ≼ descent B) : Nonempty (Block A B) := by
  have e : ∀ i, ∃ j, Same (position A i) (position B j) :=
    fun i => (initial B _).mp fun u => point A i (Tree.trans h u)
  exact ⟨⟨fun i => Classical.choose (e i),fun i => Classical.choose_spec (e i)⟩⟩

theorem Block.strict (t : Block A B) : Up A B t.seq := by
  intro x y e
  apply (reflects B _ _).mpr
  exact fun v => (reflects A _ _).mp e
    (Tree.trans (t.eq y).1 (Tree.trans v (t.eq x).2))

theorem Block.cover (t : Block A B) (y : Nat) (h : Earlier (position B y) (descent A)) :
    ∃ x, t.seq x = y := by
  obtain ⟨x,a,b⟩ := (initial A _).mp h
  exact ⟨x,unique B ⟨Tree.trans (t.eq x).2 b,Tree.trans a (t.eq x).1⟩⟩

theorem Block.closed (t : Block A B) {y i} (v : B.lt y (t.seq i)) : ∃ j, t.seq j = y := by
  exact t.cover _ fun e => (reflects B _ _).mp v
    (Tree.trans (t.eq i).2 (Tree.trans (point A i).le e))

theorem Block.last (t : Block A B) {u} (h : Same (descent A) (position B u)) (x) :
    B.lt (t.seq x) u := by
  apply (reflects B _ _).mpr
  exact fun e => point A x (Tree.trans h.1 (Tree.trans e (t.eq x).2))

theorem Block.all (t : Block A B) {u} (h : Same (descent A) (position B u)) {x}
    (v : B.lt x u) : ∃ j, t.seq j = x :=
  t.cover _ fun e => (reflects B _ _).mp v (Tree.trans h.2 e)

theorem Block.inverse (t : Block A B) (f : Nat → Nat) {C : Order} (v : Up C B f)
    (h : ∀ i, ∃ j, t.seq j = f i) :
    ∃ g, Up C A g := by
  let g i := Classical.choose (h i)
  have e : ∀ i, t.seq (g i) = f i := fun i => Classical.choose_spec (h i)
  refine ⟨g,?_⟩
  intro i j l
  rw [← reflected t.strict,e,e]
  exact v l

structure Identical (A B : Order) where
  go : Nat → Nat
  back : Nat → Nat
  left : ∀ x, back (go x) = x
  right : ∀ x, go (back x) = x
  rel : ∀ x y, B.lt (go x) (go y) ↔ A.lt x y

theorem matched (h : Same (descent A) (descent B)) : Nonempty (Identical A B) := by
  obtain ⟨t⟩ := starts h.1
  have all := fun y => t.cover y (fun e => point B y (Tree.trans h.2 e))
  let g y := Classical.choose (all y)
  have r : ∀ y, t.seq (g y) = y := fun y => Classical.choose_spec (all y)
  exact ⟨⟨t.seq,g,fun x => inject t.strict (r (t.seq x)),r,reflected t.strict⟩⟩

end Aperture.PositivePort.Segment

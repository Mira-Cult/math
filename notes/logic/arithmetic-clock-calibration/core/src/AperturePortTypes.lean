import AperturePortLarge

namespace Aperture.PositivePort
open Descent Tree
variable {k : Nat}

def StockType (k : Nat) (A : Order) :=
  ∃ i : Levels.Present k, Nonempty (Segment.Identical A (Levels.order i))

def PositiveType (g : 2 ≤ k) (A : Order) :=
  ∃ (p : Bridge.PR 3) (h : Checked k p) (l : Laws p),
    Nonempty (Segment.Identical A (source g h l))

theorem orderTypes (g : 2 ≤ k) (A : Order) :
    StockType k A ↔ PositiveType g A := by
  constructor
  · rintro ⟨i,u⟩
    have s := padChecked g i.code ⟨i.proof,i.checked⟩
    have l : Laws (pad i.code) := {
      irreflexive := fun x e => i.irreflexive x ((padRun _ _ _).mp e)
      trans := fun a b => (padRun _ _ _).mpr (i.transitive
        ((padRun _ _ _).mp a) ((padRun _ _ _).mp b))
      linear := fun x y => by rw [padRun,padRun];exact i.linear x y }
    refine ⟨_,s,l,?_⟩
    rw [show source g s l = Levels.order i from orderExt (padRun i.code)]
    exact u
  · rintro ⟨p,s,l,⟨t⟩⟩
    obtain ⟨i,⟨v⟩⟩ := sameOrder g s l
    refine ⟨i,⟨⟨fun x => v.go (t.go x),fun x => t.back (v.back x),?_,?_,?_⟩⟩⟩
    · intro x;rw [v.left,t.left]
    · intro x;rw [t.right,v.right]
    · intro x y;exact (v.rel _ _).trans (t.rel x y)

end Aperture.PositivePort

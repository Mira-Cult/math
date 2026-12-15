import AperturePortLarge
import AperturePortEncoding

namespace Aperture.PositivePort.Encoding
open Z3Source Bridge Descent Segment Tier.Source
variable {k : Nat} {p : PR 3} {r : Fm}

theorem sameRelation (g : 2 ≤ k) (h : Proved k (WO r))
    (w : Proved k (link (positive p) r)) (l : Laws p)
    (R : Nat → Nat → Prop) (e : ∀ y x, R y x ↔ E p y x) :
    ∃ i : Levels.Present k, ∃ f u : Nat → Nat,
      (∀ x, u (f x) = x) ∧ (∀ x, f (u x) = x) ∧
      (∀ y x, test i.code (f y) (f x) = 1 ↔ R y x) ∧
      guide f (Target.tree i.toInput false) = descent (source g (certified g h w) l) ∧
      guide u (descent (source g (certified g h w) l)) = Target.tree i.toInput false := by
  obtain ⟨i,m,a,b⟩ := sameReader g (certified g h w) l
  exact ⟨i,m.go,m.back,m.left,m.right,fun y x => (m.rel y x).trans (e y x).symm,a,b⟩

end Aperture.PositivePort.Encoding

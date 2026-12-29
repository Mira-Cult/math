import FiniteOrderAnalysis.Internal.ApertureDiagramSiblings

/-! OrderLaws now hold unconditionally for the actual PR checker, even with an arbitrary coded transition family. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {M : Henkin 3} {d : Nat} {F : Code.Family}

def cones (M : Henkin 3) (F : Code.Family) (d : Nat) : Board.Cones where
  root := .zero
  inside w x := room F d (val M w) (val M x)
  child w i v := edge F d (val M w) (val M i) (val M v)

theorem laws (M : Henkin 3) (F : Code.Family) (d : Nat) :
    Board.OrderLaws M (cones M F d) (Board.Earlier M (Code.checkerCode F d)) where
  edge := Board.earlierVisible _ _
  inside := by
    intro Y a w x p h t
    exact seenRoom F d p (Term.atom (B := model M) h) (Term.atom t)
  child := by
    intro Y a w i v p h t r
    exact seenEdge F d p (Term.atom (B := model M) h) (Term.atom t) (Term.atom r)
  ordinary := by
    intro a b ha hb r
    exact val_lt.mpr ((less_invalid (mt rootRoom.mpr hb) (mt rootRoom.mpr ha)).mp
      ((earlier_iff F d b a).mp r))
  invalid := by
    intro a b ha r
    exact mt rootRoom.mp (invalid_down (mt rootRoom.mpr ha) ((earlier_iff F d b a).mp r))
  smaller := fun _ _ _ _ e h => smaller e h
  split := by
    intro w a b u v l
    obtain ⟨j,t,p,q⟩ := splitRoom (F := F) (d := d) (w := val M w) u v
      ((earlier_iff F d b a).mp l)
    refine ⟨raw j,raw t,?_⟩
    change edge _ _ _ (val M (raw j)) (val M (raw t)) ∧
      room _ _ (val M (raw t)) _
    rw [val_raw,val_raw]; exact ⟨p,q⟩
  compare := by
    intro w i v a b e u h l
    rcases compareRoom (F := F) (d := d) (w := val M w) (i := val M i)
      (v := val M v) e u h ((earlier_iff F d b a).mp l) with ok|⟨j,t,s,p,q⟩
    · exact Or.inl ok
    refine Or.inr ⟨raw j,raw t,?_⟩
    change Board.Lt M (raw j) i ∧ edge _ _ _ (val M (raw j)) (val M (raw t)) ∧
      room _ _ (val M (raw t)) _
    rw [val_lt,val_raw,val_raw]; exact ⟨s,p,q⟩

theorem concrete (M : Henkin 3) (d : Nat) :
    Board.OrderLaws M (cones M Code.transition d) (Board.Earlier M (Code.program d)) :=
  laws M Code.transition d

end
end Aperture.Names.Mixed.Numerics

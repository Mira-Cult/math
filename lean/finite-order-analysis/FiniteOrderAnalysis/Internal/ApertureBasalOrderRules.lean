import FiniteOrderAnalysis.Internal.ApertureBasalSiblings

/-! OrderLaws now hold unconditionally for the actual PR checker, at each grade and width. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical

variable {M : Henkin (vmax+2)} {d : Nat} {F : Nat}

def cones (M : Henkin (vmax+2)) (F : Nat) (d : Nat) : Basal.Cones where
  root := .zero
  inside w x := room F d (val M w) (val M x)
  child w i v := edge F d (val M w) (val M i) (val M v)

theorem laws (M : Henkin (vmax+2)) (F : Nat) (d : Nat) :
    Basal.OrderLaws M (cones M F d) (Basal.Earlier M (Graded.Code.program F d)) where
  edge := Basal.earlierVisible _ _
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
    change Basal.Lt M (raw j) i ∧ edge _ _ _ (val M (raw j)) (val M (raw t)) ∧
      room _ _ (val M (raw t)) _
    rw [val_lt,val_raw,val_raw]; exact ⟨s,p,q⟩

end
end Aperture.Names.Mixed.Numerics.BasalColours

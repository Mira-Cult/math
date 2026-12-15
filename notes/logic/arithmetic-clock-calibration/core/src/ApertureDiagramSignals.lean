import ApertureDiagramRegisters

/-! The ten required visibility tests use actual formula witnesses over quotient register values. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {Y : Type} {a : Y → Assign.Map} {f g h : Y → Q B}
  {M : Henkin 3} {U : NumTm → NumTm → Prop}

theorem seenColour (c : Bool) (p : Rich a) (x : Term a f) :
    Form B.table a (fun y => colour (f y)=c) := by
  have e := same x.head (Term.fixed p 0)
  cases c
  · exact e.iffOf fun y => by simp [colour]
  · exact e.neg.iffOf fun y => by simp [colour]

theorem seenRead (c : Bool) (p : Rich a) (x : Term a f) (i : Term a g) (u : Term a h) :
    Form B.table a (fun y => read c (f y) (g y) (h y)) :=
  (same x.second (Term.fixed p 0)).neg.conj
    ((seenColour c p x.second).conj
      ((same x.second.tail.first i).conj (same x.second.tail.second u)))

theorem seenPool (x : Term a f) (y : Term a g) :
    Form B.table a (fun t => pool (f t) (g t)) := by
  unfold pool
  refine someQ (F := fun t i => i<first (f t) ∧ item (second (f t)) i=g t) ?_
  exact (seenLt (Term.here B _) x.first.old).conj
    (same (x.second.old.item (Term.here B _)) y.old)

theorem seenPut (p : Rich a) (t : Nat) (x : Term a f) (l : Term a g) :
    Term a (fun y => put t (f y) (g y)) :=
  ((Term.fixed p (numeral B t)).encode x).push l

theorem seenRun {x : Y → NumTm} {k : Y → Q (model M)} (t : Board.Binary M U)
    (p : Rich a) (u : Atom a .nat x) (v : Term a k) :
    Form M a (fun y => U (x y) (raw (k y))) := by
  refine (seenTest t p (Term.atom u) v).iffOf fun y => ?_
  have e := testVal t (x y) (raw (k y))
  rw [val_raw] at e
  exact e

theorem visible (t : Board.Binary M U) : Board.Visible M (ops M U) where
  atoms := by
    intro c Y a f i u p s v w
    exact seenRead c p (Term.atom (B := model M) s) (Term.atom v) (Term.atom w)
  pool := by
    intro Y a l y _ x z
    exact seenPool (Term.atom (B := model M) x) (Term.atom z)
  run := t
  call := by
    intro Y a f x k p u v w
    exact seenRun t p v (seenPut p 3 (Term.atom u) (Term.atom w))
  opening := by
    intro Y a x k p v w
    exact seenRun t p v (seenPut p 4 (Term.fixed p 0) (Term.atom w))
  loop := by
    intro Y a n f x k p s u v w
    exact seenRun t p v (seenPut p 8 ((Term.atom s).encode (Term.atom u)) (Term.atom w))
  build := by
    intro Y a n l x k p s u v w
    exact seenRun t p v (seenPut p 1 ((Term.atom s).encode (Term.atom u)) (Term.atom w))
  endM := by
    intro Y a u p x
    exact same (Term.atom (B := model M) x).first.first (Term.fixed p _)
  gate := by
    intro Y a u f p x y
    exact (same (Term.atom (B := model M) x).first.first (Term.fixed p _)).conj
      (same (Term.atom (B := model M) x).first.second (Term.atom y))
  ask := by
    intro Y a f x k p u v w
    exact seenRun t p v (seenPut p 10 (Term.atom u) (Term.atom w))

end
end Aperture.Names.Mixed.Numerics.Machine

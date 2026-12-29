import FiniteOrderAnalysis.Internal.ApertureDiagramWord

/-! The literal iterator and saturation of pair-coded scans. No external well-founded induction on model codes. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}

def loop (p : PR 1) (i s : Q B) := two (Code.iterate p) i s

theorem Term.loop (p : PR 1) (u : Term a f) (v : Term a g) :
    Term a (fun y => Numerics.loop p (f y) (g y)) := Term.two (Code.iterate p) u v

@[simp] theorem loop_zero (p : PR 1) (s : Q B) : loop p 0 s = s := by
  rw [loop,two,Code.iterate,evBase,evProj]; rfl

theorem loop_s (p : PR 1) (i s : Q B) : loop p (S i) s = one p (loop p i s) := by
  rw [loop,two,Code.iterate,evStep,evOne,evProj]; rfl

theorem loopStep (p : PR 1) (i s : Q B) : loop p (S i) s = loop p i (one p s) := by
  refine inductionQ (P := fun j => loop p (S j) s = loop p j (one p s)) ?_ ?_ ?_ i
  · apply same <;> apply Term.loop <;> num_expr
  · rw [loop_s,loop_zero,loop_zero]
  · intro j h; rw [loop_s,h,loop_s p j]

theorem loop_add (p : PR 1) (i j s : Q B) :
    loop p (i+j) s = loop p j (loop p i s) := by
  refine inductionQ (P := fun t => loop p (i+t) s = loop p t (loop p i s)) ?_ ?_ ?_ j
  · apply same <;> apply Term.loop <;> num_expr
  · simp
  · intro t h; rw [add_s,loop_s,h,loop_s]

theorem frozen {p : PR 1} {s : Q B} (h : one p s=s) (i : Q B) : loop p i s=s := by
  refine inductionQ (P := fun t => loop p t s=s) ?_ (loop_zero _ _) ?_ i
  · apply same
    · apply Term.loop <;> num_expr
    · num_expr
  · intro t e; rw [loop_s,e,h]

def Shortens (B : Base) (p : PR 1) :=
  ∀ i s : Q B, one p (encode i s) = encode i s ∨
    ∃ j t, j<i ∧ one p (encode i s) = encode j t

theorem stationary {p : PR 1} (a : Shortens B p) (n i s : Q B) (h : i≤n) :
    one p (loop p n (encode i s)) = loop p n (encode i s) := by
  refine inductionQ (P := fun n => ∀ i s, i≤n →
    one p (loop p n (encode i s)) = loop p n (encode i s)) ?_ ?_ ?_ n i s h
  · apply allQ; apply allQ; apply Form.arr
    · apply seenLe <;> num_expr
    · apply same
      · apply Term.one; apply Term.loop
        · num_expr
        · apply Term.encode <;> num_expr
      · apply Term.loop
        · num_expr
        · apply Term.encode <;> num_expr
  · intro x y e
    rw [loop_zero]
    rcases a x y with r|⟨j,t,l,_⟩
    · exact r
    · exact (no_lt_zero _ (lt_le_trans l e)).elim
  · intro m u x y e
    rcases a x y with r|⟨j,t,l,w⟩
    · rw [frozen r,r]
    · rw [loopStep,w]
      exact u j t (le_of_lt_s (lt_le_trans l e))

def scan (p : PR 1) (i s : Q B) := loop p i (encode i s)

theorem overshoot {p : PR 1} (a : Shortens B p) {n i : Q B} (s : Q B) (h : i≤n) :
    loop p n (encode i s) = scan p i s := by
  obtain ⟨u,rfl⟩ := h
  rw [loop_add, frozen (stationary a i i s (le_refl _))]; rfl

theorem scan_step {p : PR 1} (a : Shortens B p) {i w s t : Q B}
    (e : one p (encode (push i w) s) = encode w t) :
    scan p (push i w) s = scan p w t := by
  change loop p (S (encode i w)) _ = _
  rw [loopStep,e]
  exact overshoot a t (second_le _ _)

end
end Aperture.Names.Mixed.Numerics

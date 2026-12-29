import FiniteOrderAnalysis.Internal.ApertureDiagramScalar

/-! Lookup in declared pools, including malformed short packs. Every omitted slot reads zero; no shape predicate is needed. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

def item (w i : Q B) := head (loop Code.tails i w)
def sweep (p : PR 1) (w n : Q B) := loop (Code.revStep p) n (encode w 0)

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}

theorem Term.item (u : Term a f) (v : Term a g) :
    Term a (fun y => Numerics.item (f y) (g y)) := (Term.loop Code.tails v u).head

theorem Term.sweep (p : PR 1) (u : Term a f) (v : Term a g) (h : Rich a) :
    Term a (fun y => Numerics.sweep p (f y) (g y)) :=
  Term.loop (Code.revStep p) v (u.encode (Term.fixed h 0))

theorem tail_step (w : Q B) : one Code.tails w = tail w := by
  rw [one,Code.tails,evTl,evProj,slot0]

@[simp] theorem item_zero (w : Q B) : item w 0 = head w := by simp [item]

theorem item_next (w i : Q B) : item w (S i) = item (tail w) i := by
  rw [item,loopStep,tail_step]; rfl

@[simp] theorem item_push (x w i : Q B) : item (push x w) (S i) = item w i := by
  rw [item_next,tail_push]

theorem sweep_step (p : PR 1) (w n : Q B) : sweep p w (S n) =
    encode (tail (first (sweep p w n)))
      (push (one p (head (first (sweep p w n)))) (second (sweep p w n))) := by
  have e (x : Q B) : one (Code.revStep p) x =
      encode (tail (first x)) (push (one p (head (first x))) (second x)) := by
    unfold one Code.revStep
    simp only [evPair,evOne,evTl,evHd,evProj,slot0,evInc,viewF,viewS]
    rfl
  rw [sweep,loop_s,e]; rfl

theorem sweep_tail (p : PR 1) (w n : Q B) : first (sweep p w n) = loop Code.tails n w := by
  refine inductionQ (P := fun i => first (sweep p w i) = loop Code.tails i w) ?_ ?_ ?_ n
  · apply same
    · apply Term.first; apply Term.sweep <;> word_expr
    · apply Term.loop <;> word_expr
  · simp [sweep]
  · intro i h; rw [sweep_step,first_pair,loop_s,tail_step,h]

theorem evRevMap (p : PR 1) (n w : Q B) :
    two (Code.revMap p) n w = second (sweep p w n) := by
  rw [two,Code.revMap,evOne,evTwo,evPair,evProj,evProj,evZero,slot0,slot1]; rfl

theorem evMap (p : PR 1) (n w : Q B) :
    two (Code.mapCode p) n w = second (sweep (.proj 0) (second (sweep p w n)) n) := by
  rw [two,Code.mapCode,evTwo,evTwo,evProj,evProj,slot0,slot1,evRevMap,evRevMap]

end
end Aperture.Names.Mixed.Numerics

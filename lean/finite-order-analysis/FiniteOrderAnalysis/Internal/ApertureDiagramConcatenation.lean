import FiniteOrderAnalysis.Internal.ApertureDiagramIteration

/-! Coded concatenation by two scans. The proof covers all words in the diagram, not just standard lists. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}

theorem Term.scan (p : PR 1) (u : Term a f) (v : Term a g) :
    Term a (fun y => Numerics.scan p (f y) (g y)) := Term.loop p u (u.encode v)

theorem viewF (x : Q B) : one Code.first x=first x := rfl
theorem viewS (x : Q B) : one Code.second x=second x := rfl
theorem slot0 (x : Q B) (xs : Args B n) : addArg x xs 0 = x := rfl
theorem slot1 (x y : Q B) (xs : Args B n) : addArg x (addArg y xs) 1 = y := rfl

def peel : PR 1 :=
  let s : PR 1 := .proj 0
  let w := Code.one Code.first s
  Code.chooseZero w s (Code.pair (Code.tl w)
    (Code.inc (Code.pair (Code.hd w) (Code.one Code.second s))))

theorem peel_pair (w s : Q B) : one peel (encode w s) =
    if w=0 then encode w s else encode (tail w) (push (head w) s) := by
  unfold one peel
  simp only [choose,evPair,evInc,evHd,evTl,evOne,evProj,slot0,viewF,viewS,
    first_pair,second_pair,push]

theorem peel_short (B : Base) : Shortens B peel := by
  intro w s
  rcases word w with rfl|⟨i,v,rfl⟩
  · exact Or.inl (by simp [peel_pair])
  · exact Or.inr ⟨v,push i s,tail_lt _ _,by simp [peel_pair]⟩

def rev (w t : Q B) := second (scan peel w t)
def cat (w t : Q B) := rev (rev w 0) t

theorem Term.rev (u : Term a f) (v : Term a g) :
    Term a (fun y => Numerics.rev (f y) (g y)) := (Term.scan peel u v).second

theorem Term.cat (h : Rich a) (u : Term a f) (v : Term a g) :
    Term a (fun y => Numerics.cat (f y) (g y)) := (u.rev (Term.fixed h _)).rev v

@[simp] theorem rev_zero (s : Q B) : rev 0 s=s := by simp [rev,scan]
@[simp] theorem rev_push (i w s : Q B) : rev (push i w) s=rev w (push i s) := by
  have e : one peel (encode (push i w) s) = encode w (push i s) := by simp [peel_pair]
  exact congrArg second (scan_step (peel_short B) e)

macro "word_expr" : tactic =>
  `(tactic| with_reducible repeat' first
    | assumption
    | apply Form.arr | apply Form.conj | apply Form.disj | apply Form.neg
    | apply allQ | apply someQ | apply same | apply seenLe | apply seenLt
    | apply Term.cat | apply Term.rev | apply Term.push | apply Term.head | apply Term.tail
    | apply Term.encode | apply Term.first | apply Term.second
    | apply Term.next | apply Term.add | apply Term.sub
    | apply Term.here | apply Term.prior | apply Term.third
    | apply Term.fixed
    | apply Rich.next | apply root
    | apply Term.old)

theorem rev_double (w u v : Q B) : rev (rev w u) v = rev u (rev (rev w 0) v) := by
  refine wordInd (P := fun w => ∀ u, rev (rev w u) v = rev u (rev (rev w 0) v))
    ?_ ?_ ?_ w u
  · word_expr
  · intro u; simp
  · intro i t h r
    rw [rev_push,rev_push,h (push i r),h (push i 0),rev_push,rev_push,rev_zero]

@[simp] theorem cat_zero (u : Q B) : cat 0 u=u := by simp [cat]
@[simp] theorem cat_push (i w u : Q B) : cat (push i w) u = push i (cat w u) := by
  rw [cat,rev_push,rev_double,rev_push,rev_zero]; rfl

@[simp] theorem cat_nil (w : Q B) : cat w 0 = w := by
  refine wordInd (P := fun w => cat w 0 = w) ?_ (cat_zero _) ?_ w
  · word_expr
  · intro i t h; rw [cat_push,h]

theorem cat_assoc (w u v : Q B) : cat (cat w u) v = cat w (cat u v) := by
  refine wordInd (P := fun w => cat (cat w u) v = cat w (cat u v)) ?_ ?_ ?_ w
  · word_expr
  · simp
  · intro i t h; rw [cat_push,cat_push,cat_push,h]

theorem push_inj {i j w u : Q B} (h : push i w=push j u) : i=j ∧ w=u :=
  encode_inj (S_inj.mp h)

theorem cat_inj (w : Q B) {u v : Q B} (e : cat w u=cat w v) : u=v := by
  refine wordInd (P := fun t => cat t u=cat t v → u=v) ?_ ?_ ?_ w e
  · word_expr
  · simp
  · intro i t h e
    rw [cat_push,cat_push] at e
    exact h (push_inj e).2

end
end Aperture.Names.Mixed.Numerics

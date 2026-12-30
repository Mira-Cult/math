import FiniteOrderAnalysis.Internal.ApertureDiagramProjections

/-! Internal words, witnessed course-of-values induction and the literal word observers. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}

theorem Term.test {P : Q B → Prop} (w : Predicate B P) (h : Rich a) (u : Term a f) :
    Form B.table a (fun y => P (f y)) := by
  obtain ⟨r,hr⟩ := w.comprehension B.enough
  have e := Form.mem (s := .nat) B.table B.enough (Atom.fresh .nat a) (h (.set .nat) r).old
  have v := u.emit (Lift.next a .nat) (Atom.fresh .nat a)
  have t := Form.some (s := .nat)
    (F := fun i y => lit B i = f y ∧ Member B.table .nat i r)
    B.low (v.conj e)
  refine t.iffOf fun y => ⟨?_,fun p => ⟨raw (f y),lit_raw _,(hr _).mpr ?_⟩⟩
  · rintro ⟨i,eq,hi⟩; rw [←eq]; exact (hr i).mp hi
  · rw [lit_raw]; exact p

theorem strongQ {P : Q B → Prop} (w : Predicate B P)
    (s : ∀ t, (∀ u, u<t → P u) → P t) (x : Q B) : P x := by
  refine s x (inductionQ (P := fun t => ∀ u, u<t → P u) ?_ ?_ ?_ x)
  · apply allQ; apply Form.arr
    · apply seenLt <;> num_expr
    · apply Term.test w <;> num_expr
  · intro u e; exact (no_lt_zero _ e).elim
  · intro i h u e
    by_cases a : u=i
    · rw [a]; exact s _ h
    · exact h u (lt_of_le (le_of_lt_s e) a)

def push (i w : Q B) := S (encode i w)
def head (w : Q B) := first (one Code.pred w)
def tail (w : Q B) := second (one Code.pred w)

theorem Term.push (u : Term a f) (v : Term a g) :
    Term a (fun y => Numerics.push (f y) (g y)) := (u.encode v).next
theorem Term.head (v : Term a f) :
    Term a (fun y => Numerics.head (f y)) := (Term.one Code.pred v).first
theorem Term.tail (v : Term a f) :
    Term a (fun y => Numerics.tail (f y)) := (Term.one Code.pred v).second

theorem evHd (x : PR n) (xs : Args B n) : eval B (Code.hd x) xs = head (eval B x xs) := by
  rw [Code.hd,evOne,evOne]; rfl
theorem evTl (x : PR n) (xs : Args B n) : eval B (Code.tl x) xs = tail (eval B x xs) := by
  rw [Code.tl,evOne,evOne]; rfl

@[simp] theorem head_zero : head (0 : Q B) = 0 := by simp [head]
@[simp] theorem tail_zero : tail (0 : Q B) = 0 := by simp [tail]
@[simp] theorem head_push (i w : Q B) : head (push i w) = i := by simp [head,push]
@[simp] theorem tail_push (i w : Q B) : tail (push i w) = w := by simp [tail,push]
@[simp] theorem push_ne (i w : Q B) : push i w ≠ 0 := S_ne_zero _
theorem tail_lt (i w : Q B) : w < push i w := lt_s (second_le _ _)

theorem word (w : Q B) : w = 0 ∨ ∃ i v, w = push i v := by
  rcases split w with e|⟨x,rfl⟩
  · exact Or.inl e
  · exact Or.inr ⟨_,_,congrArg S (encoded x).symm⟩

theorem wordInd {P : Q B → Prop} (w : Predicate B P)
    (z : P 0) (s : ∀ i v, P v → P (push i v)) (x : Q B) : P x := by
  refine strongQ w ?_ x
  intro v h
  rcases word v with rfl|⟨i,t,rfl⟩
  · exact z
  · exact s i t (h t (tail_lt _ _))

end
end Aperture.Names.Mixed.Numerics


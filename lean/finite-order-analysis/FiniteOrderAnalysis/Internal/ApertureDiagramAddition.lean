import FiniteOrderAnalysis.Internal.ApertureDiagramPredicate

/-! Basic addition, subtraction, and comparison operations. Their
proofs are parametric in the model and use witnessed induction. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

instance : Add (Q B) := ⟨fun x y => two Code.plus y x⟩
instance : Sub (Q B) := ⟨fun x y => two Code.minus y x⟩

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}

theorem Term.add (u : Term a f) (v : Term a g) :
    Term a (fun y => f y + g y) := Term.two Code.plus v u

theorem Term.sub (u : Term a f) (v : Term a g) :
    Term a (fun y => f y - g y) := Term.two Code.minus v u

theorem evAdd (x y : PR n) (xs : Args B n) :
    eval B (Code.add x y) xs = eval B x xs + eval B y xs := evTwo _ _ _ _
theorem evSub (x y : PR n) (xs : Args B n) :
    eval B (Code.sub x y) xs = eval B x xs - eval B y xs := evTwo _ _ _ _

@[simp] theorem add_zero (x : Q B) : x + 0 = x := by
  change two Code.plus 0 x = x
  rw [two,Code.plus,evBase,evProj]; rfl

@[simp] theorem add_s (x y : Q B) : x + S y = S (x+y) := by
  change two Code.plus (S y) x = _
  rw [two,Code.plus,evStep,evInc,evProj]; rfl

theorem Term.prior (B : Base) (a : Y → Assign.Map) :
    Term (ext .nat (ext .nat a)) (fun z => lit B z.2.1) :=
  Term.old (Term.here B _)

theorem Term.third (B : Base) (a : Y → Assign.Map) :
    Term (ext .nat (ext .nat (ext .nat a))) (fun z => lit B z.2.2.1) :=
  Term.old (Term.prior B _)

macro "num_expr" : tactic =>
  `(tactic| repeat' first
    | assumption
    | apply Form.arr | apply Form.conj | apply Form.disj | apply Form.neg
    | apply allQ | apply someQ | apply same
    | apply Term.next | apply Term.add | apply Term.sub
    | apply Term.here | apply Term.prior | apply Term.third
    | apply Term.fixed
    | apply Rich.next | apply root
    | apply Term.old)

@[simp] theorem zero_add (x : Q B) : 0 + x = x := by
  refine inductionQ (P := fun i => 0 + i = i) ?_ (add_zero _) ?_ x
  · num_expr
  · intro n h; rw [add_s,h]

theorem s_add (x y : Q B) : S x + y = S (x+y) := by
  refine inductionQ (P := fun i => S x + i = S (x+i)) ?_ ?_ ?_ y
  · num_expr
  · simp
  · intro i h; rw [add_s,add_s,h]

theorem add_comm (x y : Q B) : x+y = y+x := by
  refine inductionQ (P := fun i => x+i = i+x) ?_ ?_ ?_ y
  · num_expr
  · simp
  · intro i h; rw [add_s,s_add,h]

theorem add_assoc (x y z : Q B) : x+y+z=x+(y+z) := by
  refine inductionQ (P := fun i => x+y+i=x+(y+i)) ?_ ?_ ?_ z
  · num_expr
  · simp
  · intro i h; rw [add_s,add_s,add_s,h]

theorem add_cancel {x y z : Q B} (h : x+z=y+z) : x=y := by
  refine inductionQ (P := fun i => x+i=y+i → x=y) ?_ ?_ ?_ z h
  · num_expr
  · simp
  · intro i u e
    rw [add_s,add_s] at e
    exact u (S_inj.mp e)

theorem cancel_add {x y z : Q B} (h : z+x=z+y) : x=y := by
  rw [add_comm z x,add_comm z y] at h
  exact add_cancel h

end
end Aperture.Names.Mixed.Numerics


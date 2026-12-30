import FiniteOrderAnalysis.Internal.ApertureDiagramTerm

/-! Rules for diagram induction. Each use on the quotient must
provide a witnessed open formula; arbitrary external predicates
cannot be passed to these induction principles. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

variable {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}

theorem Term.one (p : PR 1) (w : Term a f) :
    Term a (fun y => Numerics.one p (f y)) := by
  refine Term.application p (xs := fun y => addArg (f y) Fin.elim0) ?_
  intro i; cases i using Fin.cases with
  | zero => exact w
  | succ i => exact Fin.elim0 i

theorem Term.two (p : PR 2) (w : Term a f) (t : Term a g) :
    Term a (fun y => Numerics.two p (f y) (g y)) := by
  refine Term.application p (xs := fun y => addArg (f y) (addArg (g y) Fin.elim0)) ?_
  intro i; cases i using Fin.cases with
  | zero => exact w
  | succ i =>
    cases i using Fin.cases with
    | zero => exact t
    | succ i => exact Fin.elim0 i

theorem Term.next (p : Term a f) : Term a (fun y => S (f y)) := by
  have e : ∀ x : Q B, Numerics.one .succ x = S x := fun _ => evSucc _
  simp only [←e]; exact Term.one .succ p

theorem allQ {F : Y → Q B → Prop}
    (v : Form B.table (ext .nat a) (fun q => F q.2 (lit B q.1))) :
    Form B.table a (fun y => ∀ x, F y x) := by
  have r := Form.every (s := .nat) (F := fun t y => F y (lit B t)) B.low v
  refine r.iffOf fun y => ⟨?_,fun h i => h _⟩
  intro h x
  simpa only [lit_raw] using h (raw x)

theorem someQ {F : Y → Q B → Prop}
    (v : Form B.table (ext .nat a) (fun q => F q.2 (lit B q.1))) :
    Form B.table a (fun y => ∃ x, F y x) := by
  have r := Form.some (s := .nat) (F := fun t y => F y (lit B t)) B.low v
  refine r.iffOf fun y => ⟨fun ⟨i,h⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨x,h⟩
  exact ⟨raw x,by rw [lit_raw];exact h⟩

abbrev Predicate (B : Base) (P : Q B → Prop) :=
  Test B.table .nat (fun x => P (lit B x))

theorem inductionQ {P : Q B → Prop} (v : Predicate B P)
    (z : P 0) (s : ∀ i, P i → P (S i)) (x : Q B) : P x := by
  have h := Test.induct (P := fun x => P (lit B x)) B.enough v z
    (fun i p => by rw [lit_next]; exact s _ p) (raw x)
  simpa only [lit_raw] using h

theorem split (x : Q B) : x = 0 ∨ ∃ i, x = S i := by
  apply inductionQ (P := fun t => t = 0 ∨ ∃ i, t = S i) _ (Or.inl rfl)
    (fun t _ => Or.inr ⟨t,rfl⟩)
  refine Form.disj (same (Term.here B base) (Term.fixed (root.next _) 0)) ?_
  refine someQ (a := ext .nat base) (F := fun q i => lit B q.1 = S i) ?_
  exact same (Term.old (Term.here B _)) (Term.next (Term.here B _))

end
end Aperture.Names.Mixed.Numerics


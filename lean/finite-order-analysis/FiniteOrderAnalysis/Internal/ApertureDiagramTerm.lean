import FiniteOrderAnalysis.Internal.ApertureDiagramEval

/-! Open graph witnesses for term operations. The ambient assignment
may contain any admitted sorts. In particular a closed PR application
to any finite vector of witnessed numerical terms is witnessed. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

variable {Y Z : Type} {a : Y → Assign.Map} {b : Z → Assign.Map}
  {f g : Y → Q B} {j : Z → Y}

theorem Base.low (B : Base) : SortTy.nat.level < B.level :=
  Nat.lt_of_lt_of_le (by decide) B.enough

structure Term (a : Y → Assign.Map) (f : Y → Q B) : Prop where
  emit : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y} {t : Z → NumTm},
    Lift a b j → Atom b .nat t → Form B.table b (fun z => lit B (t z) = f (j z))

theorem Term.pull (l : Lift a b j) (p : Term a f) :
    Term b (fun z => f (j z)) := by
  constructor
  intro W c k t h r
  exact p.emit (j := fun w => j (k w)) (fun x => h (l x)) r

theorem Term.old {s : SortTy} (p : Term a f) :
    Term (ext s a) (fun z => f z.2) :=
  p.pull (Lift.next _ _)

theorem Term.atom {t : Y → NumTm} (p : Atom a .nat t) :
    Term a (fun y => lit B (t y)) := by
  constructor
  intro _ _ _ _ h e
  exact (Form.eq B.table B.low e (h p)).iffOf (fun _ => lit_eq.symm)

theorem Term.fixed (h : Rich a) (x : Q B) : Term a (fun _ => x) := by
  constructor
  intro Z b j t e v
  simpa only [lit_raw] using (Term.atom (B := B) (h .nat (raw x))).emit e v

theorem Term.here (B : Base) (a : Y → Assign.Map) :
    Term (ext .nat a) (fun z => lit B z.1) :=
  Term.atom (.fresh _ _)

theorem vector {F : Terms n → Y → Prop}
    (p : ∀ {Z : Type} {b : Z → Assign.Map} {j : Z → Y},
      Lift a b j → ∀ z : Z → Terms n, (∀ i, Atom b .nat (fun w => z w i)) →
        Form B.table b (fun w => F (z w) (j w))) :
    Form B.table a (fun y => ∃ t, F t y) := by
  induction n generalizing Y with
  | zero =>
    let z : Terms 0 := Fin.elim0
    have e : Lift a a id := fun h => h
    exact (p e (fun _ => z) (fun i => Fin.elim0 i)).iffOf
      (fun y => ⟨fun h => ⟨z,h⟩,fun ⟨t,h⟩ => by
        have w : t = z := by funext i; exact Fin.elim0 i
        subst t; exact h⟩)
  | succ n ih =>
    have h : Form B.table a (fun y => ∃ x, ∃ z : Terms n, F (terms x z) y) := by
      refine Form.some (s := .nat) (F := fun x y => ∃ z : Terms n, F (terms x z) y) B.low ?_
      refine ih (a := ext .nat a) (F := fun v y => F (terms y.1 v) y.2) ?_
      intro Z b j l z h
      have e : Lift a b (fun w => (j w).2) := fun u => l u.old
      apply p e (fun w => terms (j w).1 (z w))
      intro i
      cases i using Fin.cases with
      | zero => exact l (Atom.fresh _ _)
      | succ i => exact h i
    refine h.iffOf (fun _ => ⟨fun ⟨_,_,e⟩ => ⟨_,e⟩,?_⟩)
    rintro ⟨t,e⟩
    exact ⟨t 0,tail t,by rw [← unfoldTerms t]; exact e⟩

theorem Term.application (p : PR n) {xs : Y → Args B n}
    (u : ∀ i, Term a (fun y => xs y i)) : Term a (fun y => eval B p (xs y)) := by
  constructor
  intro Z b j t l e
  let F (v : Terms n) (z : Z) :=
    (∀ i, lit B (v i) = xs (j z) i) ∧ Graph B.table p v (t z)
  have h : Form B.table b (fun z => ∃ v, F v z) := by
    refine vector (B := B) (F := F) ?_
    intro W c k r w a
    have q : Lift _ c (fun x => j (k x)) := fun x => r (l x)
    exact Form.conj
      (Form.finite (F := fun i x => lit B (w x i) = xs (j (k x)) i) (fun i => (u i).emit q (a i)))
      (Form.graph B.table B.enough p a (r e))
  refine h.iffOf fun z => ⟨?_,?_⟩
  · rintro ⟨v,a,w⟩
    have g : lit B ∘ v = xs (j z) := funext a
    exact (g ▸ correct.mp w : eval B p (xs (j z)) = lit B (t z)).symm
  · intro x
    exact ⟨raw ∘ xs (j z),fun _ => lit_raw _,correct.mpr (by rw [roundArgs]; exact x.symm)⟩

theorem same (p : Term a f) (q : Term a g) :
    Form B.table a (fun y => f y = g y) := by
  have r : Lift a (ext .nat a) Prod.snd := Lift.next a .nat
  let F (x : NumTm) (y : Y) := lit B x = f y ∧ lit B x = g y
  have e : Form B.table a (fun y => ∃ t, F t y) :=
    Form.some (s := .nat) (F := F) B.low
      (.conj (p.emit r (.fresh _ _)) (q.emit r (.fresh _ _)))
  exact e.iffOf fun y =>
    ⟨fun ⟨_,h,l⟩ => h.symm.trans l,fun h => ⟨raw (f y),lit_raw _,(lit_raw _).trans h⟩⟩

end
end Aperture.Names.Mixed.Numerics


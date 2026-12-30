import NativeOneAskStock

/-! A small syntax-directed formula compiler into the genuine Stock
Henkin formula witnesses. Numeric expressions may invoke arbitrary
literal compiled PR codes; quantifiers range over all internal names.
No standard-model quantifier is smuggled into a source formula. -/
namespace Aperture.Names.Mixed.Numerics
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section

variable {B : Base}

def qrecord (B : Base) (G : Nat) (i x : Q B) :=
  B.table.truth (record G (raw i) (raw x))

theorem recordCongr (B : Base) (G : Nat) (i i' x x' : NumTm)
    (hi : lit B i = lit B i') (hx : lit B x = lit B x') :
    B.table.truth (record G i x) ↔ B.table.truth (record G i' x') := by
  have h1 := lit_eq.mp hi
  have h2 := lit_eq.mp hx
  have he := Equal.tagged B.enough h1 h2
  change Member B.table .nat (tag i x) G ↔ Member B.table .nat (tag i' x') G
  exact ⟨Member.change B.enough he,Member.change B.enough (Equal.symm B.enough he)⟩

theorem qrecordNamed (B : Base) (G : Nat) (i x : NumTm) :
    qrecord B G (lit B i) (lit B x) ↔ B.table.truth (record G i x) := by
  unfold qrecord
  exact recordCongr B G _ _ _ _ (lit_raw _) (lit_raw _)

theorem witnessedRecord {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (rich : Rich a) (G : Nat) (u : Term a f) (v : Term a g) :
    Form B.table a (fun y => qrecord B G (f y) (g y)) := by
  have w : Form B.table a (fun y => ∃ i : NumTm, ∃ x : NumTm,
      lit B i = f y ∧ lit B x = g y ∧ B.table.truth (record G i x)) := by
    refine Form.some (s := .nat) (F := fun i y => ∃ x : NumTm,
      lit B i = f y ∧ lit B x = g y ∧ B.table.truth (record G i x)) B.low ?_
    refine Form.some (s := .nat) (F := fun x (y : NumTm × Y) =>
      lit B y.1 = f y.2 ∧ lit B x = g y.2 ∧ B.table.truth (record G y.1 x)) B.low ?_
    apply Form.conj
    · exact ((u.emit (Lift.next a .nat) (Atom.fresh .nat a)).old)
    · apply Form.conj
      · exact v.old.emit (Lift.next _ .nat) (Atom.fresh .nat _)
      · exact Form.mem (s:=.nat) B.table B.enough
          (Atom.pair ((Atom.fresh .nat a).old) (Atom.fresh .nat _))
          ((rich (.set .nat) G).old.old)
  refine w.iffOf fun y => ⟨?_,?_⟩
  · rintro ⟨i,x,hi,hx,hh⟩
    rw [← hi,← hx]
    exact (qrecordNamed B G i x).mpr hh
  · intro h
    exact ⟨raw (f y),raw (g y),lit_raw _,lit_raw _,h⟩

/-- Expressions over a fixed vector of bound numerical variables,
with literal PR primitives and explicit Henkin number parameters. -/
inductive NExpr (B : Base) (n : Nat) where
  | var : Fin n → NExpr B n
  | param : Q B → NExpr B n
  | call : (p : PR m) → (Fin m → NExpr B n) → NExpr B n

def NExpr.denote {n : Nat} (e : NExpr B n) (v : Fin n → Q B) : Q B :=
  match e with
  | .var i => v i
  | .param p => p
  | .call p es => eval B p (fun i => (es i).denote v)

theorem NExpr.witness {n : Nat} {Y : Type} {a : Y → Assign.Map}
    {v : Y → Fin n → Q B} (rich : Rich a)
    (hv : ∀ i, Term a (fun y => v y i)) (e : NExpr B n) :
    Term a (fun y => e.denote (v y)) := by
  induction e with
  | var i => exact hv i
  | param p => exact Term.fixed rich p
  | call p es ih => exact Term.application p ih

inductive NF (B : Base) : Nat → Type
  | eq : NExpr B n → NExpr B n → NF B n
  | record : Nat → NExpr B n → NExpr B n → NF B n
  | neg : NF B n → NF B n
  | conj : NF B n → NF B n → NF B n
  | disj : NF B n → NF B n → NF B n
  | all : NF B (n+1) → NF B n
  | ex : NF B (n+1) → NF B n

def NF.denote {n : Nat} (f : NF B n) (v : Fin n → Q B) : Prop :=
  match f with
  | .eq a b => a.denote v = b.denote v
  | .record G a b => qrecord B G (a.denote v) (b.denote v)
  | .neg a => ¬ a.denote v
  | .conj a b => a.denote v ∧ b.denote v
  | .disj a b => a.denote v ∨ b.denote v
  | .all a => ∀ x, a.denote (addArg x v)
  | .ex a => ∃ x, a.denote (addArg x v)

/-- Actual witness of one open source formula for every syntactic NF
with arbitrary witnessed parameter substitution. In quantifier cases
the entire formula, not a per-value formula family, is witnessed. -/
theorem NF.witness {n : Nat} (f : NF B n) {Y : Type} {a : Y → Assign.Map}
    {v : Y → Fin n → Q B} (rich : Rich a)
    (hv : ∀ i, Term a (fun y => v y i)) :
    Form B.table a (fun y => f.denote (v y)) := by
  induction f generalizing Y with
  | eq x y => exact same (x.witness rich hv) (y.witness rich hv)
  | record G x y => exact witnessedRecord rich G (x.witness rich hv) (y.witness rich hv)
  | neg x ih => exact Form.neg (ih rich hv)
  | conj x y ih ih' => exact Form.conj (ih rich hv) (ih' rich hv)
  | disj x y ih ih' => exact Form.disj (ih rich hv) (ih' rich hv)
  | all f ih =>
    apply allQ
    apply ih (fun t n => (rich t n).old)
    intro i
    cases i using Fin.cases with
    | zero => exact Term.here B _
    | succ i => exact (hv i).old
  | ex f ih =>
    apply someQ
    apply ih (fun t n => (rich t n).old)
    intro i
    cases i using Fin.cases with
    | zero => exact Term.here B _
    | succ i => exact (hv i).old

theorem NF.predicate (f : NF B 1) : Predicate B (fun x => f.denote (addArg x Fin.elim0)) := by
  apply f.witness (root.next _)
  intro i
  cases i using Fin.cases with
  | zero => exact Term.here B _
  | succ i => exact Fin.elim0 i

#print axioms NF.witness
#print axioms recordCongr
end
end Aperture.Names.Mixed.Numerics

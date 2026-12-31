import ModeSyntax

/-! An independently delimited first-order LK syntax for Peano arithmetic
with finitely many free unary predicate parameters. The shared numeric
terms and PA axiom constructors are from the arithmetic calculus. The
source cannot express set binders, comprehension, real equality or higher
sorts. We share the existing LK inference engine after the recursive
syntactic embedding, not the operational compiler's success test. -/
set_option autoImplicit false
namespace PAStock
open Z3Source

inductive Formula where
  | bot
  | eq (s t : NumTm)
  | pred (index : Nat) (t : NumTm)
  | neg (a : Formula)
  | imp (a b : Formula)
  | and (a b : Formula)
  | or (a b : Formula)
  | all (a : Formula)
  | ex (a : Formula)
  deriving DecidableEq, Repr

def Formula.raw : Formula → Fm
  | .bot => .bot
  | .eq s t => Fm.eqN s t
  | .pred i t => Fm.memN t i
  | .neg a => .neg a.raw
  | .imp a b => .imp a.raw b.raw
  | .and a b => .and a.raw b.raw
  | .or a b => .or a.raw b.raw
  | .all a => .all .nat a.raw
  | .ex a => .ex .nat a.raw

@[simp] theorem Formula.arith (a : Formula) : Subclock.arith a.raw = true := by
  induction a <;> simp [Formula.raw,Subclock.arith,Fm.eqN,Fm.memN, *]

structure Sequent where
  ant : List Formula
  suc : List Formula
  deriving DecidableEq, Repr

def Sequent.raw (s : Sequent) : Seq := ⟨s.ant.map Formula.raw,s.suc.map Formula.raw⟩

inductive Proof where
  | id (a : Formula)
  | botL
  | wkL (a : Formula) (p : Proof)
  | wkR (a : Formula) (p : Proof)
  | ctrL (p : Proof)
  | ctrR (p : Proof)
  | unfocusL (k : Nat) (p : Proof)
  | unfocusR (k : Nat) (p : Proof)
  | cut (a : Formula) (p q : Proof)
  | negL (p : Proof)
  | negR (p : Proof)
  | impL (p q : Proof)
  | impR (p : Proof)
  | andL1 (b : Formula) (p : Proof)
  | andL2 (a : Formula) (p : Proof)
  | andR (p q : Proof)
  | orL (p q : Proof)
  | orR1 (b : Formula) (p : Proof)
  | orR2 (a : Formula) (p : Proof)
  | allL (body : Formula) (w : NumTm) (p : Proof)
  | allR (body : Formula) (side : Sequent) (p : Proof)
  | exR (body : Formula) (w : NumTm) (p : Proof)
  | exL (body : Formula) (side : Sequent) (p : Proof)
  | ind (a : Formula)
  | eqRefl (t : NumTm)
  | eqSubst (t u : NumTm) (a : Formula)
  | pa (a : PAAxiom)
  deriving DecidableEq, Repr

def Proof.raw : Proof → Pf
  | .id a => .id a.raw
  | .botL => .botL
  | .wkL a p => .wkL a.raw p.raw
  | .wkR a p => .wkR a.raw p.raw
  | .ctrL p => .ctrL p.raw
  | .ctrR p => .ctrR p.raw
  | .unfocusL k p => .unfocusL k p.raw
  | .unfocusR k p => .unfocusR k p.raw
  | .cut a p q => .cut a.raw p.raw q.raw
  | .negL p => .negL p.raw
  | .negR p => .negR p.raw
  | .impL p q => .impL p.raw q.raw
  | .impR p => .impR p.raw
  | .andL1 b p => .andL1 b.raw p.raw
  | .andL2 a p => .andL2 a.raw p.raw
  | .andR p q => .andR p.raw q.raw
  | .orL p q => .orL p.raw q.raw
  | .orR1 b p => .orR1 b.raw p.raw
  | .orR2 a p => .orR2 a.raw p.raw
  | .allL body w p => .allL .nat body.raw (.num w) p.raw
  | .allR body side p => .allR .nat body.raw side.raw p.raw
  | .exR body w p => .exR .nat body.raw (.num w) p.raw
  | .exL body side p => .exL .nat body.raw side.raw p.raw
  | .ind a => .ind a.raw
  | .eqRefl t => .eqRefl .nat (.num t)
  | .eqSubst t u a => .eqSubst .nat (.num t) (.num u) a.raw
  | .pa a => .pa a

/-- Inference in the shared arithmetic LK rule engine. Here r counts
free predicate symbols, not bound set variables. -/
def Proof.infer (n r : Nat) (p : Proof) : Option Seq :=
  Z3Source.infer [n,r] p.raw

def Proof.Derives (n r : Nat) (p : Proof) (s : Sequent) : Prop :=
  p.infer n r = some s.raw

instance (n r : Nat) (p : Proof) (s : Sequent) : Decidable (p.Derives n r s) :=
  inferInstanceAs (Decidable (p.infer n r = some s.raw))

theorem Proof.derives_preserved {n r : Nat} {p : Proof} {s : Sequent}
    (h : p.Derives n r s) : Z3Source.infer [n,r] p.raw = some s.raw := h

#print axioms Formula.arith
#print axioms Proof.derives_preserved
end PAStock

import LeanToPRA.Syntax

/-! Proof engineering over the original object calculus. No new proof rule:
model introduction invokes the already proved all-model completeness theorem;
the quantified shell still requires its literal quantifier rules. -/
set_option autoImplicit false
namespace Aperture.PRA.Object
theorem ofModels {Γ : List Fm} {p : Fm}
    (h : ∀ (M : Type) [Ops M] [Model M], ∀ ν : Nat → M, Assume ν Γ → p.holds ν) :
    Derives plain Γ p :=
  complete (fun M _ _ _ ν g => h M ν g)

theorem ofModelsClosed {p : Fm}
    (h : ∀ (M : Type) [Ops M] [Model M], ∀ ν : Nat → M, p.holds ν) :
    Derives plain [] p :=
  ofModels (fun M _ _ ν _ => h M ν)

end Aperture.PRA.Object

namespace Aperture.PRA
variable {M : Type} [Ops M] {k : Nat}

/-- Generic arity support for model induction: no manually generated
Fin.cases proofs for a packed vector of arguments. -/
theorem termVectorPush {a : M → M} {v : M → Fin k → M}
    (ha : Term a) (hv : ∀ i, Term (fun x => v x i)) :
    ∀ i, Term (fun x => push (a x) (v x) i) :=
  fun i => Fin.cases ha hv i

theorem termVectorConst (v : Fin k → M) :
    ∀ i, Term (fun _ : M => v i) := fun _i => .par _

theorem termVectorNil (v : M → Fin 0 → M) :
    ∀ i, Term (fun x => v x i) := fun i => i.elim0

end Aperture.PRA

namespace LeanToPRA
open Lean Elab Tactic

/- Read back a named literal formula, without expanding any embedded PR
program. Deliberately uses only the displayed object syntax and no global
simp set. -/
attribute [pra_surface_eval]
  Aperture.PRA.Object.Tm.valOne
  Aperture.PRA.Object.Tm.valTwo
  Aperture.PRA.Object.Tm.valThree
  Aperture.PRA.Object.Tm.valNumeral
  Aperture.PRA.Object.Tm.valZero
  Aperture.PRA.Object.Tm.valSucc
  Aperture.PRA.Object.Tm.val
  Aperture.PRA.Object.Fm.holdsNeg
  Aperture.PRA.Object.Fm.holdsConj
  Aperture.PRA.Object.Fm.holdsDisj
  Aperture.PRA.Object.Fm.holds
  Aperture.PRA.Quantified.Formula.holdsConj
  Aperture.PRA.Quantified.Formula.holdsDisj
  Aperture.PRA.Quantified.Formula.holds
  Aperture.PRA.Quantified.Formula.neg
  Aperture.PRA.Object.extend

macro "pra_surface_read" : tactic => `(tactic| simp only [pra_surface_eval])

/-- A closed or open literal PRA sequent becomes an arbitrary-model goal.
The names are visible in the caller's proof. -/
macro "pra_surface_model" M:ident nu:ident : tactic =>
  `(tactic| (apply Aperture.PRA.Object.ofModelsClosed
             intro $M _ _ $nu
             pra_surface_read))

macro "pra_surface_model" M:ident nu:ident " with " h:ident : tactic =>
  `(tactic| (apply Aperture.PRA.Object.ofModels
             intro $M _ _ $nu $h
             pra_surface_read))

/-- Extension of the original small-arity recognizer. Explicitly constructed
PR argument vectors use induction on their push spine, which can end in
an opaque parameter vector of arbitrary symbolic arity. -/
macro "pra_qf" : tactic =>
  `(tactic| repeat' first
     | exact Aperture.PRA.Term.arg | exact Aperture.PRA.Term.par _
     | apply Aperture.PRA.QF.eq | apply Aperture.PRA.QF.ne
     | apply Aperture.PRA.QF.conj | apply Aperture.PRA.QF.disj
     | apply Aperture.PRA.QF.imp | apply Aperture.PRA.QF.neg
     | apply Aperture.PRA.QF.bot | apply Aperture.PRA.Term.succ
     | apply Aperture.PRA.Term.un | apply Aperture.PRA.Term.bin
     | apply Aperture.PRA.Term.tri | apply Aperture.PRA.Term.call
     | apply Aperture.PRA.termVectorPush
     | apply Aperture.PRA.termVectorConst
     | apply Aperture.PRA.termVectorNil)

/-- Induction with arithmetic obligations only. Optional explicit unfolding
keeps large named program definitions under the caller's control. -/
macro "pra_induction" x:ident : tactic =>
  `(tactic| (revert $x
             apply Aperture.PRA.Model.induction
             case h => pra_qf))

macro "pra_induction" x:ident " unfolding " ds:ident+ : tactic =>
  `(tactic| (revert $x
             apply Aperture.PRA.Model.induction
             case h => unfold $ds*; pra_qf))

end LeanToPRA

#print axioms Aperture.PRA.Object.ofModels
#print axioms Aperture.PRA.termVectorPush

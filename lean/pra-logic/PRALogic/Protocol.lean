import PRALogic.Model

/-!
Numerical certificates; the only induction is on a quantifier-free equality.
x is a packed proof input, c is a numeral recording the certificate, not a
predicate, type, semantic function or inhabitant of a proposition.
-/
namespace Aperture.PRA
open Bridge

structure Protocol where
  check : PR 1
  initial : PR 1
  valid : PR 3
  update : PR 3

namespace Protocol
variable (p : Protocol)

def cert : PR 2 :=
  .recN p.initial (.comp p.update (push (.proj 1) (push (.proj 2) (push (.proj 0) Fin.elim0))))

variable {M : Type} [Ops M] [Model M]

theorem certZ (x : M) : at2 p.cert Z x = at1 p.initial x :=
  Equations.recZ _ _ _

theorem certS (i x : M) :
    at2 p.cert (S i) x = at3 p.update i x (at2 p.cert i x) := by
  unfold at2 cert
  rw [Equations.recS,Equations.comp]
  unfold at3
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => Fin.cases ?_
    (fun l => Fin.cases ?_ (fun m => Fin.elim0 m) l) k) j
  all_goals simp only [push,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl

structure Local (x : M) : Prop where
  start : at1 p.check x = O → at3 p.valid Z x (at1 p.initial x) = O
  step : ∀ i c, at1 p.check x = O → at3 p.valid i x c = O →
    at3 p.valid (S i) x (at3 p.update i x c) = O

/-- Arithmetic invariant. Crucially the induction formula contains the computed
    certificate; there is no quantifier over arbitrary substitute proofs. -/
theorem checked {x : M} (h : p.Local x) (q : at1 p.check x = O) (n : M) :
    at3 p.valid n x (at2 p.cert n x) = O := by
  refine Model.induction (fun i => at3 p.valid i x (at2 p.cert i x) = O) (by pra_matrix) ?_ ?_ n
  · rw [certZ]; exact h.start q
  · intro i ih
    rw [certS]; exact h.step i _ q ih

theorem observed (a : PR 2) {x : M} (h : p.Local x)
    (live : ∀ i c, at1 p.check x = O → at3 p.valid i x c = O → at2 a i x = O)
    (q : at1 p.check x = O) (n : M) : at2 a n x = O :=
  live n _ q (p.checked h q n)

#print axioms checked
#print axioms observed
end Protocol
end Aperture.PRA

import PRALogic.Signature
import Lean.Meta.Tactic.Simp.RegisterCommand

/-! Arbitrary PRA models, parameterized quantifier-free formulas, model equations and induction. -/
/-!
Arithmetic is over an arbitrary (possibly nonstandard) first-order structure.
Each fixed Bridge.PR description gets a symbol, not an internal interpreter.
The induction predicate must be built from finitely many applications of those
symbols to parameters and the bound variable, equality, and propositional logic.
-/
namespace Aperture.PRA
open Bridge

class Ops (M : Type) where
  eval : {n : Nat} → PR n → (Fin n → M) → M

export Ops (eval)

variable {M : Type} [Ops M]

def Z : M := eval (.zero : PR 0) Fin.elim0
def at1 (f : PR 1) (x : M) := eval f (push x Fin.elim0)
def at2 (f : PR 2) (x y : M) := eval f (push x (push y Fin.elim0))
def at3 (f : PR 3) (x y z : M) := eval f (push x (push y (push z Fin.elim0)))
def S (x : M) := at1 .succ x
def O : M := S Z

/-- A finite one-variable term with any finite tuple of parameters from M. -/
inductive Term : (M → M) → Prop where
  | arg : Term (fun x => x)
  | par (x : M) : Term (fun _ => x)
  | call {n} (f : PR n) {a : M → Fin n → M}
      (h : ∀ i, Term fun x => a x i) : Term (fun x => eval f (a x))

/-- Quantifier-free formulas with parameters. There is no constructor taking
    an external arbitrary predicate, induction hypothesis or semantic proof. -/
inductive QF : (M → Prop) → Prop where
  | eq {a b : M → M} (ha : Term a) (hb : Term b) : QF (fun x => a x = b x)
  | bot : QF (fun _ => False)
  | imp {p q : M → Prop} (hp : QF p) (hq : QF q) : QF (fun x => p x → q x)
  | conj {p q : M → Prop} (hp : QF p) (hq : QF q) : QF (fun x => p x ∧ q x)
  | disj {p q : M → Prop} (hp : QF p) (hq : QF q) : QF (fun x => p x ∨ q x)

class Equations (M : Type) [Ops M] : Prop where
  nz (x : M) : S x ≠ Z
  inj (x y : M) : S x = S y → x = y
  zero {n} (a : Fin n → M) : eval .zero a = Z
  proj {n} (i : Fin n) (a : Fin n → M) : eval (.proj i) a = a i
  comp {n m} (f : PR m) (g : Fin m → PR n) (a : Fin n → M) :
    eval (.comp f g) a = eval f (fun i => eval (g i) a)
  recZ {n} (b : PR n) (r : PR (n+2)) (a : Fin n → M) :
    eval (.recN b r) (push Z a) = eval b a
  recS {n} (b : PR n) (r : PR (n+2)) (x : M) (a : Fin n → M) :
    eval (.recN b r) (push (S x) a) =
      eval r (push (eval (.recN b r) (push x a)) (push x a))

class Model (M : Type) [Ops M] : Prop extends Equations M where
  induction (p : M → Prop) (h : QF p) (base : p Z) (step : ∀ i, p i → p (S i)) : ∀ n, p n

/-- Sanity check only. No downstream arithmetic deduction specializes to Nat. -/
instance natOps : Ops Nat := ⟨PR.eval⟩

instance natModel : Model Nat where
  nz := Nat.succ_ne_zero
  inj _ _ := Nat.succ.inj
  zero _ := rfl
  proj _ _ := rfl
  comp _ _ _ := rfl
  recZ b r a := by
    change (PR.recN b r).eval (cons 0 a) = b.eval a
    simp only [PR.eval, cons, Fin.cases_zero, Fin.cases_succ]
    rfl
  recS b r x a := by
    change (PR.recN b r).eval (cons x.succ a) =
      r.eval (cons ((PR.recN b r).eval (cons x a)) (cons x a))
    simp only [PR.eval, cons, Fin.cases_zero, Fin.cases_succ]
  induction _ _ b s := Nat.rec b s

theorem Term.un {u : M → M} (f : PR 1) (h : Term u) : Term fun i => at1 f (u i) := by
  apply Term.call
  intro j
  exact Fin.cases h (fun k => Fin.elim0 k) j

theorem Term.bin {u v : M → M} (f : PR 2) (h : Term u) (k : Term v) :
    Term fun i => at2 f (u i) (v i) := by
  apply Term.call
  intro j
  exact Fin.cases h (fun k' => Fin.cases k (fun l => Fin.elim0 l) k') j

theorem Term.tri {u v w : M → M} (f : PR 3) (h : Term u) (k : Term v) (l : Term w) :
    Term fun i => at3 f (u i) (v i) (w i) := by
  apply Term.call
  intro j
  refine Fin.cases h (fun k' => ?_) j
  exact Fin.cases k (fun l' => Fin.cases l (fun m => Fin.elim0 m) l') k'

theorem Term.succ {u : M → M} (h : Term u) : Term fun i => S (u i) := h.un .succ
theorem QF.neg {p : M → Prop} (h : QF p) : QF fun i => ¬ p i := h.imp .bot
theorem QF.ne {u v : M → M} (h : Term u) (k : Term v) :
    QF fun i => u i ≠ v i := (QF.eq h k).neg

macro "pra_matrix" : tactic =>
  `(tactic| repeat' first
     | exact Term.arg | exact Term.par _
     | apply QF.eq | apply QF.ne | apply QF.conj | apply QF.disj | apply QF.imp
     | apply QF.neg | apply QF.bot
     | apply Term.succ | apply Term.un | apply Term.bin | apply Term.tri)

end Aperture.PRA
register_simp_attr pra_eval

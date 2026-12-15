module

public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

/-!
# Unary existential updates

The domain is `Fin n`. An update operation `a : A` specifies which formula
to use, and `i : Fin n` is the changed position. The application takes
`A = Option α`, with `none` denoting erasure. The fragment here uses only
order and old unary predicates in its matrices. In particular no access
to the new input or the old answer is needed.
-/

@[expose] public section

namespace UnaryDyn

/-- Free variables for a unary update, followed by the existential block.
`.inl false` is the output position, `.inl true` the edited position. -/
abbrev Var (k : ℕ) := Bool ⊕ Fin k

variable {k n : ℕ} {A U V : Type}

/-- Interpretation of the variables in the unary matrix. -/
def env (x i : Fin n) (p : Fin k → Fin n) : Var k → Fin n
  | .inl false => x
  | .inl true => i
  | .inr j => p j

/-- Finite Boolean syntax with only order and old unary atoms. -/
inductive QF (U V : Type) where
  | top
  | lt (v w : V)
  | bit (v : V) (u : U)
  | neg (φ : QF U V)
  | conj (φ ψ : QF U V)

/-- Evaluation of a matrix on a table of unary bits and a table of
strict-order comparisons, both indexed by its variables. -/
def QF.eval (b : V → U → Bool) (r : V → V → Prop) : QF U V → Prop
  | .top => True
  | .lt v w => r v w
  | .bit v u => b v u = true
  | .neg φ => ¬ φ.eval b r
  | .conj φ ψ => φ.eval b r ∧ ψ.eval b r

/-- A state consists of unary auxiliary relations and one answer bit. -/
structure State (U : Type) (n : ℕ) where
  bits : Fin n → U → Bool
  answer : Bool

/-- A single program for all domain sizes. With finite `A` and `U` this
is a finite family of formulas. Initial values are constants. A unary
formula has `k` existential variables, some possibly unused, and the
answer has only its one free variable. -/
structure Program (A U : Type) (k : ℕ) where
  init : U → Bool
  initAnswer : Bool
  update : A → U → QF U (Var k)
  reply : A → QF U Unit

def Program.start (P : Program A U k) (n : ℕ) : State U n :=
  ⟨fun _ => P.init, P.initAnswer⟩

open scoped Classical in
/-- Simultaneous single-position edit. Each unary predicate has its
own existential block. The answer uses the old unary predicates at
`i` directly, without reading any newly written bits. -/
noncomputable def Program.step (P : Program A U k) (s : State U n)
    (i : Fin n) (a : A) : State U n where
  bits x u := decide (∃ p : Fin k → Fin n, (P.update a u).eval
    (s.bits ∘ env x i p) (fun v w => env x i p v < env x i p w))
  answer := decide ((P.reply a).eval (fun _ => s.bits i) (fun _ _ => i < i))

/-- Finite descriptions of a local label update. A test sees only the
decoded old labels and order comparisons of the variables in its matrix.
The decoder `D` can use the resulting test bits with either polarity. -/
structure Machine (A Z I : Type) (k : ℕ) where
  initial : Z
  initAnswer : Bool
  ans : A → Z → Bool
  D : Z → Z → Ordering → A → (I → Bool) → Z
  tests : I → A → Ordering → Z → Z → (Fin k → Z) → (Var k → Var k → Prop) → Prop

def cmp (x i : Fin n) : Ordering :=
  if x < i then .lt else if i < x then .gt else .eq

namespace Machine

variable {Z I : Type} (M : Machine A Z I k)

open scoped Classical in
/-- Logical test bits. Each witness assignment is local to that test. -/
noncomputable def testBits (L : Fin n → Z) (x i : Fin n) (a : A) (j : I) : Bool :=
  decide (∃ p : Fin k → Fin n, M.tests j a (cmp x i) (L x) (L i)
    (L ∘ p) (fun u v => env x i p u < env x i p v))

@[simp] theorem testBits_eq_true (L : Fin n → Z) (x i : Fin n) (a : A) (j : I) :
    M.testBits L x i a j = true ↔
      ∃ p : Fin k → Fin n, M.tests j a (cmp x i) (L x) (L i)
        (L ∘ p) (fun u v => env x i p u < env x i p v) :=
  by simp only [testBits, decide_eq_true_iff]

end Machine

end UnaryDyn

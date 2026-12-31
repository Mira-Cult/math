import Std

/-! The reader language used in Article 6: explicit type-opening transitions,
call by value, natural-number recursion and an arbitrary numerical reply.
This module defines its ambient mathematical semantics. In particular it
does not encode the old physical graded-clock microstep relation. -/
namespace ParameterFreeReaders

inductive Ty where
  | nat : Ty
  | var : Nat → Ty
  | arr : Ty → Ty → Ty
  | all : Ty → Ty
  deriving DecidableEq, Repr

namespace Ty

def liftRen (r : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => r n + 1

def rename (r : Nat → Nat) : Ty → Ty
  | .nat => .nat
  | .var i => .var (r i)
  | .arr a b => .arr (rename r a) (rename r b)
  | .all b => .all (rename (liftRen r) b)

def liftSub (s : Nat → Ty) : Nat → Ty
  | 0 => .var 0
  | n+1 => rename Nat.succ (s n)

def subst (s : Nat → Ty) : Ty → Ty
  | .nat => .nat
  | .var i => s i
  | .arr a b => .arr (subst s a) (subst s b)
  | .all b => .all (subst (liftSub s) b)

def instantiate (b a : Ty) : Ty :=
  subst (fun i => match i with | 0 => a | n+1 => .var n) b

def closedAt (depth : Nat) : Ty → Prop
  | .nat => True
  | .var i => i < depth
  | .arr a b => closedAt depth a ∧ closedAt depth b
  | .all b => closedAt (depth+1) b

/-- Every universal type is itself closed. Its body has no free
variable except the one introduced by that universal. -/
def parameterFree : Ty → Prop
  | .nat | .var _ => True
  | .arr a b => parameterFree a ∧ parameterFree b
  | .all b => closedAt 1 b ∧ parameterFree b

def level : Ty → Nat
  | .nat | .var _ => 0
  | .arr a b => max (level a) (level b)
  | .all b => level b + 1

end Ty

/-- Erased terms retain type abstraction and type opening as instructions.
Numerical primitives use a fixed code with a total binary numerical
operation. Higher arities can be represented by a coded tuple and zero;
we make no claim about preserving the original implementation's costs. -/
inductive Term where
  | var : Nat → Term
  | num : Nat → Term
  | lam : Term → Term
  | app : Term → Term → Term
  | gen : Term → Term
  | spec : Term → Term
  | draw : Term
  | recur : Term → Term → Term → Term
  | prim : Nat → Term → Term → Term
  deriving DecidableEq, Repr

/-- Direct CBV typing derivations. Each universal in the derivation is
checked to be parameter-free. Type-specialization operands are likewise
checked; the displayed instantiated result is checked independently. -/
inductive Typed : List Ty → Term → Ty → Prop where
  | var {Γ i a} : Γ[i]? = some a → a.parameterFree → Typed Γ (.var i) a
  | num {Γ n} : Typed Γ (.num n) .nat
  | lam {Γ a b t} : a.parameterFree → Typed (a::Γ) t b →
      Typed Γ (.lam t) (.arr a b)
  | app {Γ a b f x} : Typed Γ f (.arr a b) → Typed Γ x a →
      Typed Γ (.app f x) b
  | gen {Γ a t} : a.closedAt 1 →
      Typed (Γ.map (Ty.rename Nat.succ)) t a → Typed Γ (.gen t) (.all a)
  | spec {Γ a b t} : a.parameterFree → (b.instantiate a).parameterFree →
      Typed Γ t (.all b) → Typed Γ (.spec t) (b.instantiate a)
  | draw {Γ} : Typed Γ .draw .nat
  | recur {Γ a n z s} : Typed Γ n .nat → Typed Γ z a →
      Typed Γ s (.arr .nat (.arr a a)) → Typed Γ (.recur n z s) a
  | prim {Γ c t u} : Typed Γ t .nat → Typed Γ u .nat →
      Typed Γ (.prim c t u) .nat

theorem Typed.parameterFree {Γ t a} (h : Typed Γ t a) : a.parameterFree := by
  induction h with
  | var _ h => exact h
  | num => trivial
  | lam h _ ih => exact ⟨h,ih⟩
  | app _ _ ih _ => exact ih.2
  | gen h _ ih => exact ⟨h,ih⟩
  | spec _ h _ _ => exact h
  | draw => trivial
  | recur _ _ _ _ ih _ => exact ih
  | prim => trivial

inductive Value where
  | num : Nat → Value
  | lam : Term → List Value → Value
  | poly : Term → List Value → Value

/-- All frames are explicit; recursion charges each application and loop
entry. A primitive evaluates the two numerical arguments before its one
specified local arithmetic update. -/
inductive Stack where
  | done : Stack
  | arg : Term → List Value → Stack → Stack
  | fn : Value → Stack → Stack
  | opening : Stack → Stack
  | recN : Term → Term → List Value → Stack → Stack
  | recZ : Nat → Term → List Value → Stack → Stack
  | recS : Nat → Value → Stack → Stack
  | recAt : Nat → Nat → Value → Value → Stack → Stack
  | recNext : Nat → Nat → Value → Stack → Stack
  | primL : Nat → Term → List Value → Stack → Stack
  | primR : Nat → Nat → Stack → Stack

inductive Config where
  | eval : Term → List Value → Stack → Config
  | ret : Value → Stack → Config
  | call : Value → Value → Stack → Config
  | loop : Nat → Nat → Value → Value → Stack → Config

/-- Step is child-first, for use with Acc. The only nondeterministic
instruction is draw, with every natural number as a possible reply. -/
inductive Step (op : Nat → Nat → Nat → Nat) : Config → Config → Prop where
  | var {i e k v} : e[i]? = some v →
      Step op (.ret v k) (.eval (.var i) e k)
  | num {n e k} : Step op (.ret (.num n) k) (.eval (.num n) e k)
  | lam {t e k} : Step op (.ret (.lam t e) k) (.eval (.lam t) e k)
  | app {f x e k} : Step op (.eval f e (.arg x e k)) (.eval (.app f x) e k)
  | argument {x e k f} : Step op (.eval x e (.fn f k)) (.ret f (.arg x e k))
  | function {f v k} : Step op (.call f v k) (.ret v (.fn f k))
  | beta {t e v k} : Step op (.eval t (v::e) k) (.call (.lam t e) v k)
  | gen {t e k} : Step op (.ret (.poly t e) k) (.eval (.gen t) e k)
  | spec {t e k} : Step op (.eval t e (.opening k)) (.eval (.spec t) e k)
  | openPoly {t e k} : Step op (.eval t e k) (.ret (.poly t e) (.opening k))
  | draw {n e k} : Step op (.ret (.num n) k) (.eval .draw e k)
  | recur {n z s e k} : Step op (.eval n e (.recN z s e k)) (.eval (.recur n z s) e k)
  | recCount {n z s e k} : Step op (.eval z e (.recZ n s e k)) (.ret (.num n) (.recN z s e k))
  | recBase {n z s e k} : Step op (.eval s e (.recS n z k)) (.ret z (.recZ n s e k))
  | recStep {n z f k} : Step op (.loop 0 n z f k) (.ret f (.recS n z k))
  | loopZero {i z f k} : Step op (.ret z k) (.loop i 0 z f k)
  | loopSucc {i n z f k} : Step op (.call f (.num i) (.recAt i n z f k)) (.loop i (n+1) z f k)
  | loopAt {i n z f g k} : Step op (.call g z (.recNext i n f k)) (.ret g (.recAt i n z f k))
  | loopNext {i n z f k} : Step op (.loop (i+1) n z f k) (.ret z (.recNext i n f k))
  | prim {c t u e k} : Step op (.eval t e (.primL c u e k)) (.eval (.prim c t u) e k)
  | primLeft {c u e k a} : Step op (.eval u e (.primR c a k)) (.ret (.num a) (.primL c u e k))
  | primRight {c a b k} : Step op (.ret (.num (op c a b)) k) (.ret (.num b) (.primR c a k))

end ParameterFreeReaders

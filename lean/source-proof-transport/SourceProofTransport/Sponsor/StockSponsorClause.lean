import SourceProofTransport.Sponsor.StockSponsorStatic
/-!
**Search terms** · primitive recursive defining clause | sequential recursive calls |
dependency through the first child | successful output | local call bound

A clause can make a fixed maximum number of recursive calls. Inputs
to later calls can depend on earlier results of arbitrary size. A query
returns its data to a local continuation word. Only smaller recursive
sites will be available when we close the clauses.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static

open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (E unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode walk walkAfterFirst walkFixed iteratePR runIteratePR)

variable {X Y Z : Type} {u v w t : X → Nat} {a b c d i j n : Nat}

variable {r : X → Nat → Nat → Prop}


def done (y : Nat) := encode 0 y
def call (x k : Nat) := encode (x+1) k

/-- State s is the pair of a saved continuation and the last reply.
A new call starts with a zero reply. -/
inductive Local (turn : E) (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop where
  | ret {s y n} : unary turn s = done y → Local turn R s y n
  | sub {s x k a y n} : unary turn s = call x k → R x a →
      Local turn R (encode k a) y n → Local turn R s y (n+1)

variable {p : E} {R S : Nat → Nat → Prop}

theorem Local.weaken (e : Local p R a b n)
    (rel : ∀ x y, R x y → S x y) (le : n ≤ i) : Local p S a b i := by
  induction e generalizing i with
  | ret h => exact .ret h
  | sub h q _ ih =>
    cases i with
    | zero => omega
    | succ i => exact .sub h (rel _ _ q) (ih (by omega))

structure Clause {X : Type} (src : X → Nat) (rel : X → Nat → Nat → Prop)
    (val : X → Nat) where
  entry : E
  turn : E
  bound : Nat
  ok : ∀ x, Local turn (rel x) (encode (unary entry (src x)) 0) (val x) bound

def Calc.pure (f : Calc u v) : Clause u r v :=
  ⟨f.pr,pair (constant 0) (left (.proj 0)),0,
    fun x => .ret (by simp only [clock_code,f.run,done])⟩

def Calc.invoke (f : Calc u v) (h : ∀ x, r x (v x) (w x)) : Clause u r w := by
  let a : E := .proj 0
  let t := chooseZero (left a) (pair (constant 0) (right a)) (pair (left a) (constant 0))
  refine ⟨inc f.pr,t,1,fun x => .sub (x:=v x) (k:=0) (a:=w x) ?_ (h x) (.ret ?_)⟩
  · simp only [t,a,clock_code,f.run,call]
  · simp only [t,a,clock_code,done]

def Clause.change (f : Clause u r v) (eq : ∀ x, v x = w x) : Clause u r w :=
  ⟨f.entry,f.turn,f.bound,fun x => by rw [← eq]; exact f.ok x⟩

def Clause.before {s : Y → Nat} (f : Clause u r v) (g : Y → X)
    (h : Calc s (fun y => u (g y))) : Clause s (fun y => r (g y)) (fun y => v (g y)) :=
  ⟨one f.entry h.pr,f.turn,f.bound,fun y => by rw [one_run,h.run]; exact f.ok _⟩

def Clause.restrict {s : X → Nat → Nat → Prop} (f : Clause u r v)
    (sub : ∀ x i a, r x i a → s x i a) : Clause u s v :=
  ⟨f.entry,f.turn,f.bound,fun x => (f.ok x).weaken (sub x) (Nat.le_refl _)⟩

#print axioms Calc.invoke

end StockSponsor.Static

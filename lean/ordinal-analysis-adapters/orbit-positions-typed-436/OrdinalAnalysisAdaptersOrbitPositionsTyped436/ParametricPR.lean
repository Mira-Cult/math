import ArithmeticCoding.Primitive
set_option autoImplicit false
namespace NativeLongAsk.ParametricPR
open Aperture.Bridge

/-- Primitive-recursive expressions with a supplied unary validity function
and binary tag comparator. Neither function is sampled by an unbounded
search. This is the finite syntax used for parameterized arithmetic
on a pure decorated index. -/
inductive Expr : Nat → Type where
  | zero {n} : Expr n
  | succ : Expr 1
  | proj {n} (i : Fin n) : Expr n
  | mask : Expr 1
  | cmp : Expr 2
  | comp {n m} (f : Expr m) (args : Fin m → Expr n) : Expr n
  | recN {n} (base : Expr n) (step : Expr (n+2)) : Expr (n+1)

def embed {n : Nat} (p : PR n) : Expr n :=
  match p with
  | .zero => .zero
  | .succ => .succ
  | .proj i => .proj i
  | .comp f args => .comp (embed f) (fun i=>embed (args i))
  | .recN b h => .recN (embed b) (embed h)

def specialize {n : Nat} (p : Expr n) (mask : PR 1) (cmp : PR 2) : PR n :=
  match p with
  | .zero => .zero
  | .succ => .succ
  | .proj i => .proj i
  | .mask => mask
  | .cmp => cmp
  | .comp f args => .comp (specialize f mask cmp) (fun i=>specialize (args i) mask cmp)
  | .recN b h => .recN (specialize b mask cmp) (specialize h mask cmp)

def eval {n : Nat} (p : Expr n) (mask : Nat→Nat) (cmp : Nat→Nat→Nat) (xs : Fin n→Nat) : Nat :=
  match p with
  | .zero => 0
  | .succ => xs 0+1
  | .proj i => xs i
  | .mask => mask (xs 0)
  | .cmp => cmp (xs 0) (xs 1)
  | .comp f args => eval f mask cmp (fun i=>eval (args i) mask cmp xs)
  | .recN b h =>
    let rest := fun i=>xs i.succ
    Nat.rec (eval b mask cmp rest)
      (fun i r=>eval h mask cmp (Aperture.Bridge.cons r (Aperture.Bridge.cons i rest))) (xs 0)

theorem specializeEmbed {n : Nat} (p : PR n) (v : PR 1) (c : PR 2) :
    specialize (embed p) v c=p := by
  induction p with
  | zero=>rfl
  | succ=>rfl
  | proj=>rfl
  | comp f args ih ih' => simp only [embed,specialize,ih]; congr; funext i; exact ih' i
  | recN b h ih ih' => simp [embed,specialize,ih,ih']

theorem evalSpecialize {n : Nat} (p : Expr n) (v : PR 1) (c : PR 2) (xs : Fin n→Nat) :
    (specialize p v c).eval xs = eval p (fun x=>v.eval (Aperture.Bridge.cons x Fin.elim0))
      (Aperture.Bridge.test c) xs := by
  induction p with
  | zero=>rfl
  | succ=>rfl
  | proj=>rfl
  | mask=>
    change v.eval xs = v.eval (Aperture.Bridge.cons (xs 0) Fin.elim0)
    congr; funext i; exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  | cmp=>
    change c.eval xs = c.eval (Aperture.Bridge.cons (xs 0) (Aperture.Bridge.cons (xs 1) Fin.elim0))
    congr; funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.elim0 k) j) i
  | comp f args ih ih' =>
    simp only [specialize,PR.eval,eval,ih,ih']
  | recN b h ih ih' =>
    simp only [specialize,PR.eval,eval,ih,ih']

#print axioms specializeEmbed
#print axioms evalSpecialize
end NativeLongAsk.ParametricPR

import PrimitiveDescent.Internal.PRDescentShape

/-! Scope, equality, membership boxes, and the finitely described
    family of payloads. Witnesses for the universal rule range over
    syntax, not semantic sets. -/
namespace Aperture.Graded.PrimitiveDescent.Syntax
open Types Z3Source

/-- A first coordinate is the value of a numerical point or the age
    of a set variable. A name is relevant only for sets. -/
abbrev Obj := Nat × Name
def number (i : Nat) : Obj := (i,.point 0)
def letter (n : Name) : Obj := (0,n)
def up (x : Obj) : Obj := (x.1+1,x.2)
def raised (s : SortTy) (x : Obj) : Obj :=
  match s with
  | .nat => x
  | .set _ => up x

structure Scope where
  ns : List Nat
  xs : List (SortTy × Name)

def lookup (s : SortTy) : Nat → List (SortTy × Name) → Obj
  | _, [] => number 0
  | i, (t,n)::xs =>
    if t = s then
      match i with
      | 0 => letter n
      | j+1 => up (lookup s j xs)
    else up (lookup s i xs)

def Scope.push (e : Scope) (s : SortTy) (x : Obj) : Scope :=
  match s with
  | .nat => ⟨x.1 :: e.ns, e.xs⟩
  | .set _ => ⟨e.ns, (s,x.2)::e.xs⟩

def num (e : Scope) : NumTm → Nat
  | .var i => e.ns[i]?.getD 0
  | .zero => 0
  | .succ x => num e x + 1
  | .add x y => num e x + num e y
  | .mul x y => num e x * num e y

def tm (e : Scope) : Tm → Obj
  | .num a => number (num e a)
  | .setVar t i => lookup (.set t) i e.xs

def test (n : Name) (i : Nat) : V := .tag 0 0 n (.point i)
def numeral (i : Nat) : V := all fun p =>
  arr (dep (test p) (fun j => test p (j+1))) (arr (test p 0) (test p i))

def quant (s : SortTy) (f : Obj → V) : V :=
  match s with
  | .nat => dep numeral (fun i => f (number i))
  | .set _ => all fun n => f (letter n)

def mem : SortTy → Obj → Obj → V
  | .nat, x, f => J (.tag 0 f.1 f.2 (.point x.1))
  | .set t, x, f => all fun n =>
    arr (quant t fun a =>
          iffV (mem t a (raised t (up x))) (mem t a (raised t (letter n))))
        (J (.tag (t.level+1) (f.1+1) f.2 n))

def equal : SortTy → Obj → Obj → V
  | .nat, x, y => J (if x.1 = y.1 then .top else .bot)
  | .set t, x, y =>
    quant t fun a => iffV (mem t a (raised t x)) (mem t a (raised t y))

theorem memBox (t : SortTy) (x f : Obj) : mem (.set t) x f =
    all (fun n => arr (equal (.set t) (up x) (letter n))
                      (J (.tag (t.level+1) (f.1+1) f.2 n))) := by
  rw [mem]
  rfl

def interp (e : Scope) : Fm → V
  | .bot => .bot
  | .eq s x y => equal s (tm e x) (tm e y)
  | .mem s x f => mem s (tm e x) (tm e f)
  | .neg a => notV (interp e a)
  | .imp a b => arr (interp e a) (interp e b)
  | .and a b => conj (interp e a) (interp e b)
  | .or a b => disj (interp e a) (interp e b)
  | .all s a => quant s fun x => interp (e.push s x) a
  | .ex s a => notV (quant s fun x => notV (interp (e.push s x) a))

def product (a b : V) : V :=
  all fun p => arr (arr (lift 0 a) (arr (lift 0 b) (test p 0))) (test p 0)

def packet (e : Scope) (a : Fm) (i : Nat) : V :=
  product (numeral i) (interp (e.push .nat (number i)) a)

def Scope.close (e : Scope) (r : Recipe) (a : Fm) := Name.defined r a e.ns e.xs

def read : Name → Name → V
  | .point _, _ => .bot
  | .forward c i f, n => .tag c (if c = 0 then i else i+1) f n
  | .plus i, n => numeral (i+n.index)
  | .times i, n => numeral (i*n.index)
  | .defined (.formula .nat) a ns xs, n =>
    interp (Scope.push ⟨ns,xs⟩ .nat (number n.index)) a
  | .defined (.formula (.set t)) a ns xs, n =>
    interp (Scope.push ⟨ns,xs⟩ (.set t) (letter n)) a
  | .defined .pair a ns xs, n => packet ⟨ns,xs⟩ a n.index
  | .defined (.pairAt i) a ns xs, _ => packet ⟨ns,xs⟩ a i
  | .defined (.resultAt i) a ns xs, _ =>
    interp (Scope.push ⟨ns,xs⟩ .nat (number i)) a

def sig (d : Nat) (hd : 0 < d) := signature d hd read

#print axioms sig
end Aperture.Graded.PrimitiveDescent.Syntax

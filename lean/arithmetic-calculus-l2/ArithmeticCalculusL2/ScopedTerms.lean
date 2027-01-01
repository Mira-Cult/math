import ArithmeticCalculusL2.Gate

/-! Search terms · ATR expansion | scoped substitution | finite indices | two-sorted logical terms | Stock sequent builder -/
set_option autoImplicit false
namespace ArithmeticCalculusL2.Scoped
open Z3Source

/-- Two-sorted syntax with all indices in range. The final proof
is checked on the original unindexed Stock terms. -/
inductive N (n : Nat) where
  | atN (i : Fin n)
  | zero
  | succ (x : N n)
  | add (x y : N n)
  | mul (x y : N n)

inductive F : Nat → Nat → Type where
  | bot {n r} : F n r
  | eq {n r} (x y : N n) : F n r
  | same {n r} (X Y : Fin r) : F n r
  | bit {n r} (t : N n) (X : Fin r) : F n r
  | neg {n r} (a : F n r) : F n r
  | imp {n r} (a b : F n r) : F n r
  | and {n r} (a b : F n r) : F n r
  | or {n r} (a b : F n r) : F n r
  | allN {n r} (a : F (n+1) r) : F n r
  | allR {n r} (a : F n (r+1)) : F n r
  | exN {n r} (a : F (n+1) r) : F n r
  | exR {n r} (a : F n (r+1)) : F n r

variable {n m k l r s u v j i : Nat}
def F.iff (a b : F n r) : F n r := .and (.imp a b) (.imp b a)

abbrev Num (n m : Nat) := Fin n → N m
abbrev Sets (r s : Nat) := Fin r → Fin s

def N.run (h : Num n m) : N n → N m
  | .atN j => h j
  | .zero => .zero
  | .succ x => .succ (x.run h)
  | .add x y => .add (x.run h) (y.run h)
  | .mul x y => .mul (x.run h) (y.run h)

def shift : Num n (n+1) := fun i => .atN i.succ

def up (h : Num n m) : Num (n+1) (m+1) :=
  Fin.cases (.atN 0) (fun i => (h i).run shift)

def liftS (h : Sets r s) : Sets (r+1) (s+1) :=
  Fin.cases 0 (fun i => (h i).succ)

def put (x : N n) : Num (n+1) n := Fin.cases x N.atN
def useSet (X : Fin r) : Sets (r+1) r := Fin.cases X id

def F.run : {n r m s : Nat} → Num n m → Sets r s → F n r → F m s
  | _,_,_,_,_,_,.bot => .bot
  | _,_,_,_,h,_,.eq x y => .eq (x.run h) (y.run h)
  | _,_,_,_,_,f,.same X Y => .same (f X) (f Y)
  | _,_,_,_,h,f,.bit x X => .bit (x.run h) (f X)
  | _,_,_,_,h,f,.neg a => .neg (a.run h f)
  | _,_,_,_,h,f,.imp a b => .imp (a.run h f) (b.run h f)
  | _,_,_,_,h,f,.and a b => .and (a.run h f) (b.run h f)
  | _,_,_,_,h,f,.or a b => .or (a.run h f) (b.run h f)
  | _,_,_,_,h,f,.allN a => .allN (a.run (up h) f)
  | _,_,_,_,h,f,.allR a => .allR (a.run h (liftS f))
  | _,_,_,_,h,f,.exN a => .exN (a.run (up h) f)
  | _,_,_,_,h,f,.exR a => .exR (a.run h (liftS f))

abbrev F.num (a : F n r) := a.run shift id
abbrev F.real (a : F n r) := a.run N.atN Fin.succ
abbrev F.sub (a : F (n+1) r) (x : N n) := a.run (put x) id
abbrev F.sel (a : F n (r+1)) (X : Fin r) := a.run N.atN (useSet X)
abbrev N.num (x : N n) := x.run shift

#print axioms F.run

end ArithmeticCalculusL2.Scoped

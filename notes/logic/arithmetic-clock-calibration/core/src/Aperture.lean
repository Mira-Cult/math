import Std

/-! Fixed-aperture Z₃ machine. A state carries one result register and a
stack of instructions. Atom lookup and finite pool operations are primitive.
Only build, wire, launch and ask read a number. -/
namespace Aperture

inductive Link where
  | shift (n : Nat)
  | lift (pin : Bool) (m : Link)
  | wrongPin (m : Link) -- negative control only, never selected by the rules
  deriving Repr

-- true denotes the reverse direction. Deletion at z is z lifts of
-- reverse shift 1. A pin keeps only the real at the newest age.
def Link.get (r c : Bool) : Link → Nat → Option Nat
  | .shift n, i => if r then if i < n then none else some (i-n) else some (i+n)
  | .lift p _, 0 => if p && c then none else some 0
  | .lift _ m, i+1 => (m.get r c i).map Nat.succ
  | .wrongPin _, 0 => if c then some 0 else none
  | .wrongPin m, i+1 => (m.get r c i).map Nat.succ

def gap : Nat → Link
  | 0 => .shift 1
  | z+1 => .lift false (gap z)

inductive Action (P W : Type) where
  | pick (i : Nat)
  | bind (p : P)
  | feed (p q : P)
  | seal (p : P) (w : W)
  | replay (p : P)

inductive Decision (W : Type) where
  | blank
  | hit (positive : Bool)
  | arrow (u v : W)
  | paired (u : W)

structure Rules (P W : Type) where
  d : Nat
  root : Nat → P
  select : P → Nat → Nat → Action P W
  decide : W → Nat → Decision W

def clock (d : Nat) : Rules Nat Nat where
  d := d
  root := id
  select
    | 0, l, a => .pick (a % l)
    | n+1, l, a => match a % 5 with
      | 0 => .pick (a / 5 % l)
      | 1 => .bind n
      | 2 => .feed n n
      | 3 => .seal n d
      | _ => .replay n
  decide h a := match a % (if h = 0 then 3 else 5) with
    | 0 => .blank
    | 1 => .hit false
    | 2 => .hit true
    | 3 => .arrow (h-1) (h-1)
    | _ => .paired (h-1)

inductive Box (P W : Type) where
  | dot
  | endMark
  | gate (f : Box P W)
  | tag (c : Bool) (i : Nat) (u : Box P W)
  | clos (p : P) (l : List (Box P W))
  | arr (u v : W) (z : Nat) (r : Bool) (f : Box P W)
  | pair (u : W) (z : Nat) (r : Bool) (f : Box P W)
  | num (n : Nat) (first : Bool)
  | iter (n : Nat) (f : Box P W)
  | guard (h : Nat) (m : Link) (r : Bool) (f : Box P W)

variable {P W : Type}

def wrap (d : Nat) (f : Box P W) := Box.guard d (.shift 0) false f

def atom : Box P W → Option (Bool × Nat × Box P W)
  | .dot => some (false,0,.endMark)
  | .tag c i u => some (c,i,u)
  | .guard _ m r f => do
    let (c,i,u) ← atom f
    let j ← m.get r c i
    if c && m.get r false 0 != some 0 then none else some (c,j,u)
  | _ => none

inductive Op (P W : Type) where
  | launch
  | build (p : P) (l : List (Box P W))
  | second (p : P) (l : List (Box P W))
  | call (f : Box P W)
  | opening
  | unseal
  | transport (h : Nat) (m : Link) (r : Bool)
  | wire (w : W) (z : Nat) (r : Bool)
  | loop (n : Nat) (g : Box P W)
  | observe
  | ask (f : Box P W)

inductive State (P W : Type) where
  | blocked
  | run (x : Box P W) (k : List (Op P W))

-- Reverse hits store a guarded box. Outside payloads are disjoint.
def saved : Box P W → Bool
  | .endMark | .gate _ => false
  | _ => true

def hit (d z : Nat) (r c : Bool) (x : Box P W) (k : List (Op P W)) : State P W :=
  if c && z == 0 then .blocked else
  let m := if c then Link.lift true (.shift (z-1)) else Link.shift z
  if r then .run (wrap d (.tag c z (.guard d m true x))) k else
  match atom (wrap d x) with
  | some (b,i,u) => if b == c && i == z then
      if saved u then .run (.guard d m false u) k else .blocked
    else .blocked
  | none => .blocked

def pick (l : List (Box P W)) (i : Nat) (k : List (Op P W)) : State P W :=
  match l[i]? with
  | some y => .run y k
  | none => .blocked

def step (R : Rules P W) (x : Box P W) (k : List (Op P W)) (a : Nat) :
    Op P W → State P W
  | .launch => .run x (.build (R.root a) [wrap R.d .dot] :: .observe :: k)
  | .build p l => match R.select p l.length a with
    | .pick i => pick l i k
    | .bind q => .run (wrap R.d (.clos q l)) k
    | .feed q t => .run x (.build q l :: .second t l :: k)
    | .seal q w => .run x (.build q l :: .unseal :: .wire w 0 false :: k)
    | .replay q => .run x (.build q l :: .unseal :: .transport R.d (gap 1) true :: k)
  | .second q l => .run x (.build q l :: .call (wrap R.d x) :: k)
  | .transport h m r => .run (.guard h m r x) k
  | .call f => match f with
    | .guard (h+1) m r g =>
      .run (.guard h m (!r) x) (.call g :: .transport h m r :: k)
    | .clos q l => .run x (.build q (x::l) :: k)
    | .arr u v z r g => .run x (.wire u z (!r) :: .call (wrap R.d g) :: .wire v z r :: k)
    | .dot => .run (wrap R.d (.tag false 0 (.gate x))) k
    | .num n _ => .run (wrap R.d (.iter n x)) k
    | .iter n g => .run x (.loop n g :: k)
    | _ => .blocked
  | .unseal => .run (wrap R.d x) (.opening :: k)
  | .opening => match x with
    | .guard (h+1) m r g => .run g (.opening :: .transport h (.lift false m) r :: k)
    | .clos q l => .run x (.build q (l.map (.guard R.d (.shift 1) false)) :: k)
    | .pair u z r g => .run (wrap R.d g) (.opening :: .wire u (z+1) r :: k)
    | .num n true => .run (wrap R.d (.num n false)) k
    | _ => .blocked
  | .wire w z r => match R.decide w a with
    | .blank => .run (.guard R.d (gap z) (!r) x) k
    | .hit c => hit R.d z r c x k
    | .arrow u v => .run (wrap R.d (.arr u v z r x)) k
    | .paired u => .run (wrap R.d (.pair u z r x)) k
  | .loop 0 _ => .run x k
  | .loop (n+1) g => .run x (.call (wrap R.d g) :: .loop n g :: k)
  | .observe => match atom (wrap R.d x) with
    | some (false,0,.endMark) => .run x []
    | some (false,0,.gate f) => .run x (.ask f :: k)
    | _ => .blocked
  | .ask f => .run (wrap R.d (.num a true)) (.call (wrap R.d f) :: .observe :: k)

inductive Stops (R : Rules P W) : State P W → Prop where
  | blocked : Stops R .blocked
  | done (x) : Stops R (.run x [])
  | next {x k op} (all : ∀ a, Stops R (step R x k a op)) : Stops R (.run x (op::k))

def start : State P W := .run .dot [.launch]
end Aperture

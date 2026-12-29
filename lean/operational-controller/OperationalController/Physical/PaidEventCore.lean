import OperationalController.Physical.ForgePaid
/-! Literal homogeneous and heterogeneous local debit dispatch,
including the original physical event algebra. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Script
open Aperture.Descent (Stream)
variable {g : Nat} {E A : Type}
def Every (P : Entry g E → Prop) : {a : Mark g} → Script g E A a → Prop
  | _, .stop _ => True
  | a, @Script.tick _ _ _ _ b e _ t => P ⟨a,e,none,b⟩ ∧ Every P (t ())
  | a, .ask i e b _ t => ∀ n, P ⟨a,e n,some (i,n),b n⟩ ∧ Every P (t n)


theorem Every.mem {m : Mark g} {p : Script g E A m} {P : Entry g E → Prop}
    (h : p.Every P) (o : Stream) (e : Entry g E) (he : e ∈ p.history o) : P e := by
  induction p with
  | stop => cases he
  | tick _ _ _ ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact h.1
    · exact ih () h.2 he
  | ask j _ _ _ _ ih =>
    rcases List.mem_cons.mp he with rfl|he
    · exact (h (o j)).1
    · exact ih (o j) (h (o j)).2 he

end StockSponsor.Live.Gentzen.Script
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
variable {a : Mark (k-2)} {A B : Type}

namespace Plan
variable (s : Range (k-2) a) (edit : Move k → B) (give : CutTree → B)
  (cont : CutTree → Unit → Script (k-2) B A a)

theorem lower {l d r e : Nat} {y : Move k} (pay : l = r + y.cost)
    (less : y.cost = 0 → e < d) :
    (s.scale.label r e).Lower (s.scale.label l d) := by
  rw [s.scale.exact]
  by_cases q : y.cost = 0
  · exact .inr ⟨by omega,less q⟩
  · exact .inl (by omega)

def dispatch : {t : CutTree} → {n m : Nat} → Plan k C t n m →
    Script (k-2) B A (s.scale.label n m)
  | _,n,m,.done t .. => .tick (give t) (s.above n m) (cont t)
  | _,_,_,.step y _ p d r =>
    .tick (edit y) (lower s p d) (fun _ => dispatch (r ()))

variable (p : Plan k C t n m)

theorem front : Script.Front (p.dispatch s edit give cont)
    (p.moves.map edit ++ [give p.finish]) (cont p.finish ()) := by
  induction p with
  | done => exact .cons (.nil _)
  | step _ _ _ _ _ ih => exact .cons (ih ())

def Bill (a b : Mark (k-2)) (y : Move k) :=
  ∃ (z : Scale (k-2)) (r d e : Nat), a = z.label (r+y.cost) d ∧ b = z.label r e ∧
    (y.cost = 0 → e < d)

theorem billed {P : Entry (k-2) B → Prop}
    (move : ∀ b c y, Bill b c y → P ⟨b,edit y,none,c⟩)
    (post : ∀ u d, cuts u = 0 → P ⟨s.scale.label 0 d,give u,none,a⟩)
    (after : ∀ u, cuts u = 0 → (cont u ()).Every P) :
    (p.dispatch s edit give cont).Every P := by
  induction p with
  | @done t l d z h =>
    subst l
    exact ⟨post _ _ h,after _ h⟩
  | @step y _ l d r e pay less resume ih =>
    exact ⟨move _ _ y ⟨s.scale,r,d,e,congrArg (fun n => s.scale.label n d) pay,rfl,less⟩,ih ()⟩

#print axioms lower
#print axioms dispatch
#print axioms front
#print axioms billed
end Plan
end StockSponsor.Live.Gentzen.Bare

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
variable {w : List Nat}
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {a b : Mark (k-2)} {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}

inductive Phase where
  | response
  | main
  | arithmetic
  deriving DecidableEq

inductive Event (k : Nat) where
  | physical (op : Op k)
  | launch (op : Op k) (saved start : CutTree)
  | edit (phase : Phase) (a : Move k)
  | close (phase : Phase) (t : CutTree)
  | begin (d : Input k) (saved t : CutTree)
  | join (d : Input k) (saved t : CutTree)
  | write (e : Forge.Event k)

abbrev Program (k : Nat) (A : Type) (m : Mark (k-2)) :=
  Script (k-2) (Event k) A m

namespace Event

def motor : Event k → Option (Op k)
  | .physical y | .launch y .. => some y
  | _ => none

def picked (p : Phase) : Event k → Option (Move k)
  | .edit q a => if p = q then some a else none
  | _ => none

def fall (p : Phase) (e : Event k) : Option Edit := do
  let z ← e.picked p
  if cuts z.dst < cuts z.src then some (z.src,z.dst) else none

def Billed : Entry (k-2) (Event k) → Prop
  | ⟨s,.edit _ a,r,t⟩ => r = none ∧ Plan.Bill s t a
  | ⟨s,.close _ u,r,_⟩ => r = none ∧ cuts u = 0 ∧
    ∃ (z : Scale (k-2)) (d : Nat), s = z.label 0 d
  | _ => True

end Event
namespace Plan
variable {n m : Nat} (s : Range (k-2) a) (p : Phase)
  (z : Zipper) (post : CutTree → CutTree)
  (cont : CutTree → Unit → Program k A a) (q : Plan k C t n m)

def play := q.dispatch s (fun y => Event.edit p (y.under z)) (Event.close p ∘ post) cont

theorem played : Script.Front (q.play s p z post cont)
    ((q.moves.map fun y => Event.edit p (y.under z)) ++ [.close p (post q.finish)])
    (cont q.finish ()) :=
  q.front ..

theorem priced (h : ∀ u, cuts u = 0 → cuts (post u) = 0)
    (g : ∀ u, cuts u = 0 → (cont u ()).Every Event.Billed) :
    (q.play s p z post cont).Every Event.Billed :=
  q.billed _ _ _ _ (fun _ _ _ b => ⟨rfl,b⟩)
    (fun u d e => ⟨rfl,h u e,s.scale,d,rfl⟩) g

#print axioms played
#print axioms priced
end Plan
end StockSponsor.Live.Gentzen.Bare

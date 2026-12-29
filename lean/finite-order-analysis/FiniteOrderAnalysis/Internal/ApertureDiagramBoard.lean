import FiniteOrderAnalysis.Internal.ApertureDiagramLive

/-! Model-valued clock interface. A Box, pool or stack code below is
a *model number*, not an externally finite list of values. Only the
fixed guard width and bounded wire instructions are external. -/
namespace Aperture.Names.Mixed.Board
open Z3Source Z3Source.Diagram

abbrev N := NumTm
abbrev Store := Slots 3

inductive Act where
  | launch
  | build (n l : N)
  | second (n l : N)
  | call (f : N)
  | opening
  | unseal
  | transport (h : Nat) (m : Link) (r : Bool)
  | wire (w z : Nat) (r : Bool)
  | loop (n g : N)
  | observe
  | ask (f : N)

structure Ops where
  atom : Bool → N → N → N → Prop -- polarity, box, index, payload
  inPool : N → N → Prop -- pool, box
  run : N → N → Prop -- result register, stack
  push : Act → N → N
  endM : N → Prop
  gate : N → N → Prop -- payload, function

variable {M : Henkin 3} {o : Ops} {Y : Type} {a : Y → Assign.Map}

def Done (o : Ops) (op : Act) (x l : N) := o.run x (o.push op l)

def Good (o : Ops) (op : Act) (x : N) (Q : N → Prop) :=
  ∀ l, (∀ y, Q y → o.run y l) → Done o op x l

def Selected (M : Henkin 3) (G : Store) (c : Bool) (i u : N) :=
  if c then Role M (G 0) (G 1) i u else Fiber M .nat (G 0) u i

def Atoms (M : Henkin 3) (o : Ops) (G : Store) (f : N) :=
  ∀ c i u, o.atom c f i u → Selected M G c i u

def Safe (M : Henkin 3) (o : Ops) (G : Store) : Nat → N → Prop
  | 0 => Atoms M o G
  | h+1 => fun f => Atoms M o G f ∧
    (∀ x, Safe M o G h x → Good o (.call f) x (Safe M o G h)) ∧
    (∀ A H, Cons M G A H → Good o .opening f (Safe M o H h))

def Pool (M : Henkin 3) (o : Ops) (G : Store) (d : Nat) (l : N) :=
  ∀ x, o.inPool l x → Safe M o G d x

def Ground (o : Ops) (u : N) := o.endM u ∨
  ∃ f, o.gate u f ∧ ∀ x l, Done o (.ask f) x l

def Builds (M : Henkin 3) (o : Ops) (d : Nat) (n : N) :=
  ∀ G l x, Pool M o G d l → Good o (.build n l) x (Safe M o G d)

def Loops (M : Henkin 3) (o : Ops) (d : Nat) (n : N) :=
  ∀ G f x, Safe M o G d f → Safe M o G d x → Good o (.loop n f) x (Safe M o G d)

def Unary (M : Henkin 3) (P : N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x : Y → N}, Rich a →
    Atom a .nat x → Form M a (fun y => P (x y))

def Binary (M : Henkin 3) (P : N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Form M a (fun y => P (x y) (z y))

def Triple (M : Henkin 3) (P : N → N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z w : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Atom a .nat w →
    Form M a (fun y => P (x y) (z y) (w y))

def Quad (M : Henkin 3) (P : N → N → N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z w t : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Atom a .nat w → Atom a .nat t →
    Form M a (fun y => P (x y) (z y) (w y) (t y))

-- No safety, operational or termination claims are part of this
-- assumption. Only ten specific formula witnesses are requested.
structure Visible (M : Henkin 3) (o : Ops) : Prop where
  atoms : ∀ c, Triple M (o.atom c)
  pool : Binary M o.inPool
  run : Binary M o.run
  call : Triple M (fun f => Done o (.call f))
  opening : Binary M (Done o .opening)
  loop : Quad M (fun n f => Done o (.loop n f))
  build : Quad M (fun n l => Done o (.build n l))
  endM : Unary M o.endM
  gate : Binary M o.gate
  ask : Triple M (fun f => Done o (.ask f))

theorem FormBoth {F : Bool → Y → Prop} (p : ∀ c, Form M a (F c)) :
    Form M a (fun y => ∀ c, F c y) :=
  ((p false).conj (p true)).iffOf fun _ =>
    ⟨fun t c => by cases c; exact t.1; exact t.2,fun h => ⟨h false,h true⟩⟩

theorem selected {G : Y → Store} {i u : Y → N} (c : Bool) (w : Fields a (signature 3) G)
    (v : Atom a .nat i) (e : Atom a .nat u) :
    Form M a (fun y => Selected M (G y) c (i y) (u y)) := by
  cases c
  · exact Form.fiber M (s := .nat) (by decide) (w 0) e v
  · exact Form.role M (by decide) (w 0) (w 1) v e

theorem visibleAtoms (b : Visible M o) {G : Y → Store} {f : Y → N}
    (p : Rich a) (w : Fields a (signature 3) G) (v : Atom a .nat f) :
    Form M a (fun y => Atoms M o (G y) (f y)) := by
  refine FormBoth (F := fun c y => ∀ i u, o.atom c (f y) i u → Selected M (G y) c i u) ?_
  intro c
  refine Form.every (s := .nat) (F := fun i y =>
    ∀ u, o.atom c (f y) i u → Selected M (G y) c i u) (by decide) ?_
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun u t =>
    o.atom c (f t.2) t.1 u → Selected M (G t.2) c t.1 u) (by decide) ?_
  exact Form.arr (b.atoms c ((p.next _).next _) v.old.old (.old (.fresh _ _)) (.fresh _ _))
    (selected c ((w.pull (Lift.next _ _)).pull (Lift.next _ _)) (.old (.fresh _ _)) (.fresh _ _))

end Aperture.Names.Mixed.Board

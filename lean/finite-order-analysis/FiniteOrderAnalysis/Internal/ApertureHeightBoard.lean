import FiniteOrderAnalysis.Internal.ApertureHeightRoles
import GradedClocks.Internal.ApertureGraded

/-! Model-valued clock interface. A Box, pool or stack code below is
a *model number*, not an externally finite list of values. Only the
fixed guard width and bounded wire instructions are external. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}

theorem numerals : SortTy.nat.level < vmax+3 := by change 0 < vmax+3; omega

abbrev Link := Graded.Link
abbrev gap := Graded.gap

def hitLink (c : Hue vmax) (z : Nat) : Link :=
  if c.val != 0 then .lift (some (c.val-1)) (.shift (z-1)) else .shift z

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

structure Ops (vmax : Nat) where
  atom : Hue vmax → N → N → N → Prop -- grade, box, index, payload
  inPool : N → N → Prop -- pool, box
  run : N → N → Prop -- result register, stack
  push : Act → N → N
  endM : N → Prop
  gate : N → N → Prop -- payload, function

variable {M : Henkin (vmax+3)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map}

def Done (o : Ops vmax) (op : Act) (x l : N) := o.run x (o.push op l)

def Good (o : Ops vmax) (op : Act) (x : N) (Q : N → Prop) :=
  ∀ l, (∀ y, Q y → o.run y l) → Done o op x l

def Atoms (M : Henkin (vmax+3)) (o : Ops vmax) (G : Store vmax) (f : N) :=
  ∀ c i u, o.atom c f i u → Selected M G c i u

def Safe (M : Henkin (vmax+3)) (o : Ops vmax) (G : Store vmax) : Nat → N → Prop
  | 0 => Atoms M o G
  | h+1 => fun f => Atoms M o G f ∧
    (∀ x, Safe M o G h x → Good o (.call f) x (Safe M o G h)) ∧
    (∀ A H, Cons M G A H → Good o .opening f (Safe M o H h))

def Pool (M : Henkin (vmax+3)) (o : Ops vmax) (G : Store vmax) (d : Nat) (l : N) :=
  ∀ x, o.inPool l x → Safe M o G d x

def Ground (o : Ops vmax) (u : N) := o.endM u ∨
  ∃ f, o.gate u f ∧ ∀ x l, Done o (.ask f) x l

def Builds (M : Henkin (vmax+3)) (o : Ops vmax) (d : Nat) (n : N) :=
  ∀ G l x, Pool M o G d l → Good o (.build n l) x (Safe M o G d)

def Loops (M : Henkin (vmax+3)) (o : Ops vmax) (d : Nat) (n : N) :=
  ∀ G f x, Safe M o G d f → Safe M o G d x → Good o (.loop n f) x (Safe M o G d)

def Unary (M : Henkin (vmax+3)) (P : N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x : Y → N}, Rich a →
    Atom a .nat x → Form M a (fun y => P (x y))

def Binary (M : Henkin (vmax+3)) (P : N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Form M a (fun y => P (x y) (z y))

def Triple (M : Henkin (vmax+3)) (P : N → N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z w : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Atom a .nat w →
    Form M a (fun y => P (x y) (z y) (w y))

def Quad (M : Henkin (vmax+3)) (P : N → N → N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z w t : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Atom a .nat w → Atom a .nat t →
    Form M a (fun y => P (x y) (z y) (w y) (t y))

-- No safety, operational or termination claims are part of this
-- assumption. Only ten specific formula witnesses are requested.
structure Visible (M : Henkin (vmax+3)) (o : Ops vmax) : Prop where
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

theorem visibleAtoms (b : Visible M o) {G : Y → Store vmax} {f : Y → N}
    (p : Rich a) (w : Fields a (signature (vmax+3)) G) (v : Atom a .nat f) :
    Form M a (fun y => Atoms M o (G y) (f y)) := by
  refine Form.finite (F := fun c y => ∀ i u, o.atom c (f y) i u → Selected M (G y) c i u) ?_
  intro c
  refine Form.every (s := .nat) (F := fun i y =>
    ∀ u, o.atom c (f y) i u → Selected M (G y) c i u) numerals ?_
  refine Form.every (s := .nat) (a := ext .nat a) (F := fun u t =>
    o.atom c (f t.2) t.1 u → Selected M (G t.2) c t.1 u) numerals ?_
  exact Form.arr (b.atoms c ((p.next _).next _) v.old.old (.old (.fresh _ _)) (.fresh _ _))
    (showSelection M c ((w.pull (Lift.next _ _)).pull (Lift.next _ _)) (.old (.fresh _ _)) (.fresh _ _))

end Aperture.Names.Mixed.Height

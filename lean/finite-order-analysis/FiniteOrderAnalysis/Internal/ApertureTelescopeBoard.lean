import FiniteOrderAnalysis.Internal.ApertureHeightRoles

/-! All exposed depths are model numbers. Only the finite palette of
grades is fixed externally. A single higher sort is available. -/
namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram
open Height (N Hue)
variable {vmax : Nat}

inductive Act where
  | launch
  | build (n l : N)
  | second (n l : N)
  | call (f : N)
  | opening
  | unseal
  | transport (h m : N) (r : Bool)
  | wire (w z : N) (r : Bool)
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

variable {M : Henkin (vmax+4)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map}

def Done (o : Ops vmax) (op : Act) (x l : N) := o.run x (o.push op l)

def Good (o : Ops vmax) (op : Act) (x : N) (Q : N → Prop) :=
  ∀ l, (∀ y, Q y → o.run y l) → Done o op x l

structure Data (vmax : Nat) where
  guard : N → N → Bool → N → N
  tag : Hue vmax → N → N → N
  arr : N → N → Bool → N → N
  paired : N → N → Bool → N → N
  num : N → Bool → N
  iter : N → N → N
  clos : N → N → N
  cons : N → N → N
  moved : N → N
  nil : N
  dot : N
  gate : N → N

def Closed (o : Ops vmax) (f : N) := ∀ c i u, ¬o.atom c f i u

def Unary (M : Henkin (vmax+4)) (P : N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x : Y → N}, Rich a →
    Atom a .nat x → Form M a (fun y => P (x y))

def Binary (M : Henkin (vmax+4)) (P : N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Form M a (fun y => P (x y) (z y))

def Triple (M : Henkin (vmax+4)) (P : N → N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z w : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Atom a .nat w →
    Form M a (fun y => P (x y) (z y) (w y))

def Quad (M : Henkin (vmax+4)) (P : N → N → N → N → Prop) :=
  ∀ {Y : Type} {a : Y → Assign.Map} {x z w t : Y → N}, Rich a →
    Atom a .nat x → Atom a .nat z → Atom a .nat w → Atom a .nat t →
    Form M a (fun y => P (x y) (z y) (w y) (t y))

-- No safety, operational or termination claims are part of this
-- assumption. Only twelve specific formula witnesses are requested.
structure Visible (M : Henkin (vmax+4)) (o : Ops vmax) (a : Data vmax) : Prop where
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

  guard : ∀ r, Quad M (fun h m f w => Equal M (a.guard h m r f) w)
  wire : ∀ r, Quad M (fun h z => Done o (.wire h z r))

end Aperture.Names.Mixed.Telescopic

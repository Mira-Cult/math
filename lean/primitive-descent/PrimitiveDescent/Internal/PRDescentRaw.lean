import PrimitiveDescent.Internal.PRDescentTick

/-! Numeric representation of the raw control state. It differs from
    Raw.project: retain subprograms and wire stencils, not just their
    heights. This lets a fixed arithmetic transition issue the next
    physical digit without inspecting types or a semantic derivation.

    The simulation follows ApertureGradedRaw at public pin 4e876b78. -/
namespace Aperture.Graded.PrimitiveDescent.Encoded
open Aperture.Bridge Aperture.Batch
open Aperture.Graded.Raw (Value Instr Config Body Stencil select decide rules)
variable {gMax d : Nat}

def card : Nat → Raw.Wire gMax → Nat
  | h,.blank => encode h (encode 0 0)
  | h,.hit c => encode h (encode 1 c.val)
  | h,.arr u v => encode h (encode 2 (encode (card (h-1) u) (card (h-1) v)))
  | h,.pair u => encode h (encode 3 (card (h-1) u))

def ticket (d : Nat) : Nat → Raw.Prog gMax → Nat
  | n,.var i => encode n (encode 0 i)
  | n,.bind p => encode n (encode 1 (ticket d (n-1) p))
  | n,.feed p q => encode n (encode 2 (encode (ticket d (n-1) p) (ticket d (n-1) q)))
  | n,.seal p u => encode n (encode 3 (encode (ticket d (n-1) p) (card d u)))
  | n,.replay p => encode n (encode 4 (ticket d (n-1) p))

def body (p : Body gMax d) := ticket d p.n p.p
def stencil (w : Stencil gMax) := card w.h w.u
def seed (p : Body gMax d) := encode d (encode gMax (body p))

def arg (p : Nat) := (decode (decode p).2).2
def tag (p : Nat) := (decode (decode p).2).1

def pickBody (p l : Nat) : Action Nat Nat :=
  if tag p = 0 then .pick (min (arg p) (l-1))
  else if tag p = 1 then .bind (arg p)
  else if tag p = 2 then .feed (decode (arg p)).1 (decode (arg p)).2
  else if tag p = 3 then .seal (decode (arg p)).1 (decode (arg p)).2
  else .replay (arg p)

def pickWire (w : Nat) : Decision Nat :=
  if tag w = 0 then .blank
  else if tag w = 1 then .hit (arg w)
  else if tag w = 2 then .arrow (decode (arg w)).1 (decode (arg w)).2
  else .paired (arg w)

def privateRules (d root : Nat) : Rules Nat Nat :=
  ⟨d,fun _ => root,fun p l _ => pickBody p l,fun w _ => pickWire w⟩

def eraseA : Action (Body gMax d) (Stencil gMax) → Action Nat Nat
  | .pick i => .pick i
  | .bind p => .bind (body p)
  | .feed p q => .feed (body p) (body q)
  | .seal p w => .seal (body p) (stencil w)
  | .replay p => .replay (body p)

def eraseW : Decision (Stencil gMax) → Decision Nat
  | .blank => .blank
  | .hit c => .hit c
  | .arrow u v => .arrow (stencil u) (stencil v)
  | .paired u => .paired (stencil u)

theorem bodyChoice (p : Body gMax d) (l : Nat) :
    pickBody (body p) l = eraseA (select p l) := by
  obtain ⟨n,p,s,w⟩ := p
  cases p <;> simp [body,ticket,arg,tag,pickBody,select,eraseA,decoded,stencil]

theorem wireChoice (w : Stencil gMax) :
    pickWire (stencil w) = eraseW (decide w) := by
  obtain ⟨h,u,s⟩ := w
  cases u <;> simp [stencil,card,arg,tag,pickWire,Raw.decide,eraseW,decoded]

mutual
def erase (x : Value gMax d) : V :=
  match x with
  | .dot => .dot
  | .endMark => .endMark
  | .gate f => .gate (erase f)
  | .tag c i u => .tag c i (erase u)
  | .clos p l => .clos (body p) (eraseList l)
  | .arr u v z r f => .arr (stencil u) (stencil v) z r (erase f)
  | .pair u z r f => .pair (stencil u) z r (erase f)
  | .num n b => .num n b
  | .iter n f => .iter n (erase f)
  | .guard h m r f => .guard h m r (erase f)

def eraseList : List (Value gMax d) → List V
  | [] => []
  | x::xs => erase x :: eraseList xs
end

theorem eraseList_map (l : List (Value gMax d)) : eraseList l = l.map erase := by
  induction l <;> simp_all [eraseList]

def instr : Instr gMax d → I
  | .launch => .launch
  | .build p l => .build (body p) (l.map erase)
  | .second p l => .second (body p) (l.map erase)
  | .call f => .call (erase f)
  | .opening => .opening
  | .unseal => .unseal
  | .transport h m r => .transport h m r
  | .wire u z r => .wire (stencil u) z r
  | .loop n f => .loop n (erase f)
  | .observe => .observe
  | .ask f => .ask (erase f)

def project : Config gMax d → State Nat Nat
  | .blocked => .blocked
  | .run x k => .run (erase x) (k.map instr)

theorem atomMap (x : Value gMax d) :
    atom (erase x) = (atom x).map (fun (c,i,u) => (c,i,erase u)) := by
  cases x with
  | guard h m r f =>
    simp only [erase, atom, atomMap f]
    cases atom f with
    | none => rfl
    | some a =>
      obtain ⟨c,i,u⟩ := a
      cases g : m.get r c i <;> simp [g] <;> split <;> rfl
  | _ => rfl
termination_by x

theorem savedMap (x : Value gMax d) : saved (erase x) = saved x := by cases x <;> rfl

theorem hitMap (x : Value gMax d) (z : Nat) (r : Bool) (c : Nat) (k : List (Instr gMax d)) :
    project (hit d z r c x k) = hit d z r c (erase x) (k.map instr) := by
  unfold hit
  split
  · rfl
  cases r <;> try rfl
  simp only [Bool.false_eq_true,ite_false]
  rw [show wrap d (erase x) = erase (wrap d x) from rfl, atomMap]
  cases atom (wrap d x) with
  | none => rfl
  | some a =>
    obtain ⟨b,i,u⟩ := a
    simp only [Option.map, savedMap]
    split
    · split <;> rfl
    · rfl

theorem stepMap (b : Body gMax d) (op : Instr gMax d) (x : Value gMax d) (k : List (Instr gMax d)) (a : Nat) :
    project (step (rules b) x k a op) =
    step (privateRules d (body b)) (erase x) (k.map instr) a (instr op) := by
  cases op with
  | build p l =>
    simp only [instr,step,privateRules,List.length_map,bodyChoice,rules]
    cases select p l.length with
    | pick i =>
      simp only [eraseA,pick,List.getElem?_map]
      cases l[i]? <;> rfl
    | bind => simp [project,wrap,erase,eraseList_map,eraseA]
    | _ => rfl
  | wire u z r =>
    simp only [instr,step,privateRules,wireChoice,rules]
    cases decide u with
    | hit c => exact hitMap x z r c k
    | _ => rfl
  | call g =>
    cases g with
    | guard h => cases h <;> rfl
    | clos => simp [project,erase,eraseList_map,step,instr]
    | _ => rfl
  | opening =>
    cases x with
    | guard h => cases h <;> rfl
    | num _ first => cases first <;> rfl
    | clos p l => simp [step,project,erase,eraseList_map,instr,rules,privateRules,List.map_map,Function.comp_def]
    | _ => rfl
  | observe =>
    simp only [step,instr,show (rules b).d = d from rfl,show (privateRules d (body b)).d = d from rfl,
      show wrap d (erase x) = erase (wrap d x) from rfl,atomMap]
    cases atom (wrap d x) with
    | none => rfl
    | some v =>
      obtain ⟨c,i,u⟩ := v
      cases c <;> cases i <;> cases u <;> rfl
  | loop n => cases n <;> rfl
  | _ => rfl

#print axioms stepMap

end Aperture.Graded.PrimitiveDescent.Encoded

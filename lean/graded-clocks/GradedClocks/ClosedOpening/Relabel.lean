import GradedClocks.Internal.ApertureGraded

/-! Closed-interface restriction: Relabel. -/


set_option autoImplicit false
namespace Aperture.Graded
variable {P W P' W' : Type}

/-- Change only the two parameters of the public machine.
Generalizes Raw.erase, instr, project (ApertureGradedRaw). -/
structure Relabel (P W P' W' : Type) where
  plan : P → P'
  stencil : W → W'

namespace Relabel
variable (e : Relabel P W P' W')

def move : Action P W → Action P' W'
  | .pick i => .pick i
  | .bind p => .bind (e.plan p)
  | .feed p q => .feed (e.plan p) (e.plan q)
  | .seal p w => .seal (e.plan p) (e.stencil w)
  | .replay p => .replay (e.plan p)

def wire : Decision W → Decision W'
  | .blank => .blank
  | .hit c => .hit c
  | .paired w => .paired (e.stencil w)
  | .arrow u v => .arrow (e.stencil u) (e.stencil v)

mutual
def box (e : Relabel P W P' W') : Box P W → Box P' W'
  | .dot => .dot
  | .endMark => .endMark
  | .gate f => .gate (e.box f)
  | .tag c i u => .tag c i (e.box u)
  | .clos p xs => .clos (e.plan p) (e.pool xs)
  | .arr u v z r f => .arr (e.stencil u) (e.stencil v) z r (e.box f)
  | .pair w z r f => .pair (e.stencil w) z r (e.box f)
  | .num n first => .num n first
  | .iter n f => .iter n (e.box f)
  | .guard h m r f => .guard h m r (e.box f)

def pool (e : Relabel P W P' W') : List (Box P W) → List (Box P' W')
  | [] => []
  | x::xs => e.box x :: e.pool xs
end

theorem each (l : List (Box P W)) : e.pool l = l.map e.box := by
  induction l <;> simp_all [pool]

def frame : Op P W → Op P' W'
  | .launch => .launch
  | .build p l => .build (e.plan p) (l.map e.box)
  | .second p l => .second (e.plan p) (l.map e.box)
  | .call f => .call (e.box f)
  | .opening => .opening
  | .unseal => .unseal
  | .transport h m r => .transport h m r
  | .wire u z r => .wire (e.stencil u) z r
  | .loop n f => .loop n (e.box f)
  | .observe => .observe
  | .ask f => .ask (e.box f)

def state : State P W → State P' W'
  | .blocked => .blocked
  | .run x k => .run (e.box x) (k.map e.frame)

theorem address (x : Box P W) :
    atom (e.box x) = (atom x).map (fun (c,i,u) => (c,i,e.box u)) := by
  cases x with
  | guard h m r f =>
    simp only [box, atom, address f]
    cases atom f with
    | none => rfl
    | some t =>
      obtain ⟨c,i,u⟩ := t
      cases g : m.get r c i <;> simp [g] <;> split <;> rfl
  | _ => rfl
termination_by x

theorem recover (x : Box P W) : saved (e.box x) = saved x := by cases x <;> rfl

theorem transfer (d : Nat) (x : Box P W) (z : Nat) (r : Bool) (c : Nat)
    (k : List (Op P W)) :
    e.state (hit d z r c x k) = hit d z r c (e.box x) (k.map e.frame) := by
  unfold hit
  split
  · rfl
  cases r <;> try rfl
  simp only [Bool.false_eq_true,ite_false]
  rw [show wrap d (e.box x) = e.box (wrap d x) from rfl, address]
  cases atom (wrap d x) with
  | none => rfl
  | some a =>
    obtain ⟨b,i,u⟩ := a
    simp only [Option.map, recover]
    split
    · split <;> rfl
    · rfl

end Relabel
#print axioms Relabel.transfer

end Aperture.Graded


set_option autoImplicit false
namespace Aperture.Graded
variable {P W P' W' : Type}

namespace Relabel
variable (e : Relabel P W P' W') {R : Rules P W} {S : Rules P' W'} {a b : Nat}

def agrees (R : Rules P W) (S : Rules P' W') (a b : Nat) : Op P W → Prop
  | .launch => S.root b = e.plan (R.root a)
  | .build p l => S.select (e.plan p) l.length b = e.move (R.select p l.length a)
  | .wire u _ _ => S.decide (e.stencil u) b = e.wire (R.decide u a)
  | .ask _ => b = a
  | _ => True

/-- Only the selected digit needs to agree. Reentries are unrestricted.
Proof by cases following ApertureGradedRaw.stepMap. -/
theorem same (d : S.d = R.d) (op : Op P W) (x : Box P W) (k : List (Op P W))
    (g : e.agrees R S a b op) :
    e.state (step R x k a op) = step S (e.box x) (k.map e.frame) b (e.frame op) := by
  obtain ⟨h,pr,ar,br⟩ := R
  obtain ⟨h',ps,as',bs⟩ := S
  obtain rfl : h' = h := d
  cases op with
  | launch =>
    change ps b = e.plan (pr a) at g
    simp [state,step,frame,box,wrap,g]
  | build p l =>
    change as' (e.plan p) l.length b = e.move (ar p l.length a) at g
    simp only [frame,step,List.length_map,g]
    cases ar p l.length a with
    | pick i =>
      simp only [move,pick,List.getElem?_map]
      cases l[i]? <;> rfl
    | bind => simp [state,wrap,box,each,move]
    | _ => rfl
  | wire u z r =>
    change bs (e.stencil u) b = e.wire (br u a) at g
    simp only [frame,step,g]
    cases br u a with
    | hit c => exact transfer e _ x z r c k
    | _ => rfl
  | ask f =>
    obtain rfl : b = a := g
    rfl
  | call f =>
    cases f with
    | guard i => cases i <;> rfl
    | clos => simp [state,box,each,step,frame]
    | _ => rfl
  | opening =>
    cases x with
    | guard i => cases i <;> rfl
    | num _ first => cases first <;> rfl
    | clos p l => simp [step,state,box,each,frame,List.map_map,Function.comp_def]
    | _ => rfl
  | observe =>
    simp only [step,frame,show wrap h' (e.box x) = e.box (wrap h' x) from rfl,address]
    cases atom (wrap h' x) with
    | none => rfl
    | some v =>
      obtain ⟨c,i,u⟩ := v
      cases c <;> cases i <;> cases u <;> rfl
  | loop n => cases n <;> rfl
  | _ => rfl

end Relabel
#print axioms Relabel.same

end Aperture.Graded

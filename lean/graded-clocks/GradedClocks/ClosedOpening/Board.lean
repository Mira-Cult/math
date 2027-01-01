import GradedClocks.ClosedOpening.Interfaces
import GradedClocks.ClosedOpening.Arrow

/-! Closed-interface restriction: Board. -/


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

abbrev Move := Action Plan (Stencil 0)
abbrev Frame := Op Plan (Stencil 0)
abbrev Cell := Box Plan (Stencil 0)
abbrev Position := State Plan (Stencil 0)

namespace Plan
variable (q : Plan)

def childBind : Option Plan := match q.goal with
  | .arr a b => some (q.lambda a b)
  | .closed a => some (q.enter a)
  | .fold a => some (q.store a)
  | _ => none

def canSeal (n d : Nat) (f a b : Form) : Bool :=
  a.check n d q.depth && (!q.base || (f.flat && a.plain)) &&
  decide (q.goal = Form.plug a b)

def canReplay (f b : Form) : Bool :=
  decide (0 < q.depth) && (!q.base || f.flat) && decide (q.goal = b)

def choice (n d l x : Nat) : Action Nat Nat → Option Move
  | .pick j => if q.permits l j then some (.pick j) else none
  | .bind _ => do
    let v ← q.childBind
    if v.valid n d then some (.bind v) else none
  | .feed _ _ =>
    let a := (Form.get d (d+1) x).1
    let u := q.child (.arr a q.goal)
    let v := q.child a
    if u.valid n d && v.valid n d then some (.feed u v) else none
  | .seal _ _ => do
    let (f,y) := Form.get d (d+1) x
    let b ← f.body
    let a := (Form.get d (d+1) y).1
    if (q.child f).valid n d && q.canSeal n d f a b then
      if h : b.wire.height ≤ d then some (.seal (q.child f) ⟨d,b.wire,h⟩)
      else none
    else none
  | .replay _ => do
    let f := (Form.get d (d+1) x).1
    let b ← f.body
    if (q.child f).valid n d && q.canReplay f b then
      some (.replay (q.child f))
    else none

def enabled (n d : Nat) (raw : Action Nat Nat) : Bool :=
  q.valid n d && (!q.base || !q.goal.flat ||
    match raw with | .pick _ => true | _ => false)

def build (n d l a : Nat) : Option Move :=
  let raw := (clock 0 d).select q.fuel l a
  if decide (q.pool.length = l) && q.enabled n d raw then q.choice n d l (a/5) raw else none

end Plan

/-- The out-of-pool index is the board's blocking action. -/
def board (n d : Nat) : Rules Plan (Stencil 0) :=
  ⟨d,Plan.initial,fun q l a => (q.build n d l a).getD (.pick l),fun w _ => Raw.decide w⟩

/-- Use only the canonical decision digit at a stencil.
All externally supplied answers, including zero, remain available. -/
def legalDigit (a : Nat) : Frame → Bool
  | .wire w _ _ => decide (a = Raw.wireCode w)
  | _ => true

/-- A partial transition. A refused wire digit is outside the tree.
A bad Build is an actual terminal move. -/
def next (n d a : Nat) : Position → Option Position
  | .run x (op :: k) =>
    if legalDigit a op then some (step (board n d) x k a op) else none
  | _ => none

def play (n d : Nat) : Position → List Nat → Option Position
  | s, [] => some s
  | s, a::as => (next n d a s).bind (fun t => play n d t as)

def legal (n d : Nat) (as : List Nat) : Bool := (play n d start as).isSome

theorem everyAnswer (n d a : Nat) (x f : Cell) (k : List Frame) :
    next n d a (.run x (.ask f :: k)) =
      some (.run (wrap d (.num a true)) (.call (wrap d f) :: .observe :: k)) := rfl

theorem refuse {q : Plan} {v : List Cell} (a : Nat) (x : Cell) (k : List Frame)
    (e : q.build n d v.length a = none) :
    next n d a (.run x (.build q v :: k)) = some .blocked := by
  simp [next,legalDigit,step,board,e,pick]
#print axioms everyAnswer
#print axioms refuse

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

/-- Either a raw arrow play, or (at a positive setting) a play
passing one coherent local check. No switch of checker mid-play. -/
def accepts (n d : Nat) (xs : List Nat) : Bool :=
  (Arrow.play (Arrow.board d) start xs).isSome || (decide (0 < n) && legal n d xs)

theorem bottom (d : Nat) (xs : List Nat) :
    accepts 0 d xs = (Arrow.play (Arrow.board d) start xs).isSome := by
  simp [accepts]

theorem arrowPart (n d : Nat) (xs : List Nat)
    (h : (Arrow.play (Arrow.board d) start xs).isSome) : accepts n d xs := by
  simp [accepts,h]

theorem preplay {xs ys : List Nat} {s t : Position} (e : play n d s (xs ++ ys) = some t) :
    ∃ u, play n d s xs = some u ∧ play n d u ys = some t := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,e⟩
  | cons a xs ih =>
    cases f : next n d a s with
    | none => simp [play,f] at e
    | some u =>
      simp [play,f] at e ⊢
      exact ih e

theorem parts {xs ys : List Nat} (h : accepts n d (xs ++ ys)) : accepts n d xs := by
  simp only [accepts,legal,Bool.or_eq_true,Bool.and_eq_true,Option.isSome_iff_exists] at h ⊢
  rcases h with ⟨y,e⟩ | ⟨v,y,e⟩
  · left
    generalize start = s at *
    induction xs generalizing s with
    | nil => exact ⟨s,rfl⟩
    | cons a xs ih =>
      cases s with
      | blocked => contradiction
      | run x k =>
        cases k with
        | nil => contradiction
        | cons i k => exact ih (s:=step (Arrow.board d) x k a i) e
  · obtain ⟨u,l,_⟩ := preplay e
    exact .inr ⟨v,u,l⟩

#print axioms parts

end Aperture.Graded.Port
namespace Aperture.Graded.Port

/-- A successful local Build has the exact declared pool length. -/
theorem Plan.buildPoolLength {q : Plan} {n d l a : Nat} {v : Move}
    (h : q.build n d l a = some v) : q.pool.length = l := by
  unfold Plan.build at h
  simp only at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ok.1
  · contradiction

/-- Pool-length mismatch cannot turn an inaccessible or absent slot
into an accessible capture. It is a terminal Build refusal. -/
theorem Plan.buildMismatch {q : Plan} {n d l a : Nat} (h : q.pool.length ≠ l) :
    q.build n d l a = none := by
  simp [Plan.build,h]

#print axioms Plan.buildPoolLength
#print axioms Plan.buildMismatch

end Aperture.Graded.Port

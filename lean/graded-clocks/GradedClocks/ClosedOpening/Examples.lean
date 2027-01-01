import GradedClocks.ClosedOpening.Scope
import GradedClocks.ClosedOpening.Arrow
import GradedClocks.ClosedOpening.Projection
import Lean

/-! Closed-interface restriction: Examples. -/


set_option autoImplicit false
namespace Aperture.Graded.Scope
open Tier Tier.Factor
variable {i j k n : Nat} {u v a b : Ty}

open Aperture.Pure (T)
open Aperture.Graded.Raw (Prog)

def identity := T.lam (.var 0)
def discard := T.app (.lam .z) identity

def iface (i : Nat) := Ty.all 0 (.all 0 (.arr (.var i) (.var i)))

def intro2 (i : Nat) : Deriv [] identity (iface i) :=
  .gen (.gen (.lam (.var rfl)))

def code (i : Nat) : Deriv [] discard .ground :=
  .app (.lam .z) (intro2 i)

theorem empty : ∀ i, factor (intro2 i) = .gen 0 (.gen 0 (.lam (.var 0))) :=
  fun _ => rfl

theorem noReader :
    ¬∃ f : P → Bool, ∀ i < 2, f (factor (intro2 i)) = check 0 (iface i) := by
  rintro ⟨f,h⟩
  have x : f (factor (intro2 0)) = true := h 0 (by decide)
  have y : f (factor (intro2 0)) = false := h 1 (by decide)
  exact Bool.noConfusion (x.symm.trans y)

/-- Including allowance, wire budget, grade and the entire emitted
program does not decide the original closed-interface test. -/
def stamp (i : Nat) : Nat × Nat × Nat × Prog 0 :=
  (guardFor (code i),used (code i),(program (code i)).width,program (code i))

theorem stamped (i : Nat) : stamp i =
    (18,0,0,.feed (.bind (.var 1)) (.bind (.bind (.bind (.var 0))))) := rfl

theorem noInspector :
    ¬∃ f : Nat × Nat × Nat × Prog 0 → Bool, ∀ i < 2, f (stamp i) = check 0 (iface i) := by
  rintro ⟨f,h⟩
  have x : f (stamp 0) = true := h 0 (by decide)
  have y : f (stamp 1) = false := h 1 (by decide)
  rw [stamped] at x y
  exact Bool.noConfusion (x.symm.trans y)

theorem goodCapture : check 0 (.arr .ground (.all 0 .ground)) = true ∧
    (∃ e : Deriv [] (.lam (.var 0)) (.arr .ground (.all 0 .ground)),
      factor e = .lam (.gen 0 (.var 0))) :=
  ⟨rfl,.lam (.gen (.var rfl)),rfl⟩

#print axioms noReader
#print axioms noInspector
#print axioms goodCapture

end Aperture.Graded.Scope


set_option autoImplicit false
namespace Aperture.Graded.Scope
open Tier Tier.Factor
variable {i j k n : Nat} {u v a b : Ty}

/-- A live example. Two type instantiations and two actual
openings, with the same slots, allowance, wire and controller. -/
def arg (a : Ty) := Ty.arr a a

def inner (a : Ty) : Deriv [] identity (inst 0 0 .ground (arg a)) :=
  .spec (j:=0) (a:=arg a) .ground (.gen (.lam (.var rfl)))

def active (a : Ty) : Deriv [] discard .ground :=
  .spec (j:=0) (a:=.ground) .ground (.gen (.app (.lam .z) (inner a)))

theorem alsoUsed : factor (active .ground) = factor (active (.var 1)) ∧
    guardFor (active .ground) = guardFor (active (.var 1)) ∧
    program (active .ground) = program (active (.var 1)) := ⟨rfl,rfl,rfl⟩

theorem allBlank : mark 0 0 (arg (.var 1)) = .arr .blank .blank ∧
    mark 0 0 (arg .ground) = .arr .blank .blank := ⟨rfl,rfl⟩

theorem distinct : check 2 (arg (.var 1)) ∧
    check 1 (.all 0 (arg .ground)) ∧ check 1 (.all 0 (arg (.var 1))) = false :=
  ⟨rfl,rfl,rfl⟩

theorem openCollision :
    ¬∃ f : P → Nat → Bool, ∀ a, (a = .ground ∨ a = .var 1) →
      f (factor (active a)) (guardFor (active a)) = check 1 (.all 0 (arg a)) := by
  rintro ⟨f,h⟩
  have e := h _ (Or.inl rfl)
  rw [alsoUsed.1,alsoUsed.2.1,h _ (Or.inr rfl)] at e
  contradiction

#print axioms alsoUsed
#print axioms openCollision
#eval (guardFor (active .ground), (program (active .ground)).height, (program (active .ground)).width)

end Aperture.Graded.Scope


set_option autoImplicit false
namespace Aperture.Graded.Scope
open Tier Tier.Factor
variable {i j k n : Nat} {u v a b : Ty}

open Aperture.Graded.Raw
inductive Event where
  | launch | build | second | call | observe | ask | push | lift | openBox | other
  | wire (age : Nat) (back : Bool)
  deriving Repr, DecidableEq

def label : I → Event
  | .launch => .launch
  | .build .. => .build
  | .second .. => .second
  | .call .. => .call
  | .observe => .observe
  | .ask .. => .ask
  | .transport .. => .push
  | .unseal => .lift
  | .opening => .openBox
  | .wire _ z r => .wire z r
  | .loop .. => .other

abbrev Trace := List (Event × Nat)
variable {d : Nat}

def script (b : Body 0 d) (reply : Nat) : Nat → Config 0 d → Trace
  | n+1, .run x (u::k) =>
    let a := if visible u then reply else 0
    (label (instr u), (control b u).getD a) :: script b reply n (step (rules b) x k a u)
  | _, _ => []

/-- Check every event and the exact return, allowing no trailing digit. -/
def audit (d : Nat) : State Nat Nat → Trace → Bool
  | .run x [], [] => match atom (wrap d x) with
    | some (0,0,.endMark) => true
    | _ => false
  | .run x (u::k), (e,a)::t =>
    decide (label u = e) && audit d (step (clock 0 d) x k a u) t
  | _, _ => false

def collisionTape :=
  let b := annotate (program (active .ground)) (d:=12) (by decide)
  script b 0 80 start

def one : Prog 0 := .feed
  (.seal (.bind (.bind (.var 0))) (.arr (.hit 0) (.hit 0)))
  (.feed (.var 0) (.bind (.var 1)))

def tickTape (n : Nat) := script (annotate one (d:=6) (by decide)) n 80 start

def events (w : Trace) := w.zipIdx.filterMap fun ((e,d),i) =>
  match e with
  | .launch | .build | .ask | .openBox | .wire .. | .lift => some (i,e,d)
  | _ => none

#eval (collisionTape.length,events collisionTape, audit 12 start collisionTape)
#eval ((tickTape 7).length,events (tickTape 7),audit 6 start (tickTape 7))

end Aperture.Graded.Scope


set_option autoImplicit false
namespace Aperture.Graded.Scope
open Tier Tier.Factor
variable {i j k n : Nat} {u v a b : Ty}

def entry (w : Trace) (i : Nat) := w[i]?

theorem opened : collisionTape.length = 48 ∧
    entry collisionTape 6 = some (.lift,0) ∧ entry collisionTape 18 = some (.lift,0) ∧
    audit 12 start collisionTape = true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def short (n : Nat) : Trace :=
  [(.launch,4), (.build,2), (.build,3), (.build,1), (.lift,0),
   (.openBox,0), (.openBox,0), (.openBox,0), (.build,1), (.push,0),
   (.push,0), (.wire 0 false,1), (.second,0), (.build,2), (.build,0),
   (.second,0), (.build,1), (.call,0), (.call,0), (.call,0),
   (.push,0), (.push,0), (.call,0), (.call,0), (.call,0),
   (.wire 0 true,3), (.call,0), (.call,0), (.call,0), (.call,0),
   (.call,0), (.build,0), (.push,0), (.push,0), (.push,0),
   (.push,0), (.wire 0 false,3), (.push,0), (.push,0), (.observe,0),
   (.ask,n), (.call,0), (.call,0), (.call,0), (.call,0),
   (.call,0), (.build,5), (.push,0), (.push,0), (.push,0),
   (.push,0), (.observe,0)]

theorem written (n : Nat) : tickTape n = short n := rfl

set_option maxRecDepth 8192 in
theorem tick (n : Nat) : (tickTape n).length = 52 ∧
    entry (tickTape n) 25 = some (.wire 0 true,3) ∧
    entry (tickTape n) 36 = some (.wire 0 false,3) ∧
    entry (tickTape n) 40 = some (.ask,n) ∧
    ((tickTape n).filter (fun u => decide (u.1 = .ask))).length = 1 ∧
    audit 6 start (tickTape n) = true := by
  rw [written]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  exact Eq.refl true

#print axioms opened
#print axioms tick

end Aperture.Graded.Scope


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

open Aperture.Graded.Scope
def polymorphic := Form.closed (.arr (.slot 0) (.slot 0))
def openAt (d : Nat) (f a : Form) := 3 + 5*f.put d (a.put d 0)
def applyAt (d : Nat) (a : Form) := 2 + 5*a.put d 0
def again (d : Nat) (f : Form) := 4 + 5*f.put d 0

/-- Only the high digits of two Builds change. -/
def live (a : Nat) :=
  ((short a).set 2 (.build,openAt 6 polymorphic .out)).set 13
    (.build,applyAt 6 (.arr .numeral .out))

def endAt (d : Nat) : Option Position → Bool
  | some (.run x []) => match atom (wrap d x) with
    | some (0,0,.endMark) => true
    | _ => false
  | _ => false

set_option maxRecDepth 8192 in
theorem livePlay (a : Nat) :
    accepts 1 6 ((live a).map Prod.snd) ∧
    endAt 6 (play 1 6 start ((live a).map Prod.snd)) ∧
    audit 6 start (live a) ∧
    (live a).map Prod.fst = (tickTape a).map Prod.fst := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem firstGain (a : Nat) : accepts 0 6 ((live a).map Prod.snd) = false := by rfl

#eval ((live 7).length,events (live 7),endAt 6 (play 1 6 start ((live 7).map Prod.snd)))
#print axioms livePlay
#print axioms firstGain

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

namespace Twice
open Aperture.Graded.Scope

def constant := Form.closed (.arr .out .out)
def supply (other : Bool) : List Nat :=
  [applyAt 10 (.arr .out .out),1,openAt 10 constant .out,1,1,
   applyAt 10 .out,0,applyAt 10 (.arr .numeral .out),5,1,0,
   applyAt 10 .out,5,10,if other then 5 else 0]

abbrev Record := Event × Option Plan × Nat

def trace (a : Nat) : Nat → Position → List Nat → List Record
  | 0, _, _ => []
  | i+1, .run x (op::k), digits =>
    let (b,plan,rest) := match op with
      | .launch => (10,none,digits)
      | .build p _ => (digits.headD 0,some p,digits.drop 1)
      | .ask _ => (a,none,digits)
      | _ => (forced 0 op,none,digits)
    (label (forget.frame op),plan,b) :: trace a i (step (board 1 10) x k b op) rest
  | _, _, _ => []

def log (a : Nat) (other : Bool) := trace a 200 start (supply other)
def tape (a : Nat) (other : Bool) := (log a other).map fun s => (s.1,s.2.2)
def finished (a : Nat) (other : Bool) :=
  endAt 10 (play 1 10 start ((tape a other).map Prod.snd)) && audit 10 start (tape a other)

#eval ((tape 5 true).length,finished 5 true,finished 0 false,events (tape 5 true))
end Twice

end Aperture.Graded.Port


set_option autoImplicit false
namespace Aperture.Graded.Port
open Aperture.Graded.Raw
variable {i j k n m d r p z : Nat}

namespace Twice

def requested : Plan := ⟨6,1,.out,[.val .out,.port],false⟩

def row (a : Nat) (other : Bool) (i : Nat) := (log a other)[i]?

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2500000 in
theorem samePlan (a : Nat) (other : Bool) :
    (log a other).length = 89 ∧
    row a other 40 = some (.build,some requested,0) ∧
    row a other 53 = some (.ask,none,a) ∧
    row a other 74 = some (.build,some requested,if other then 5 else 0) ∧
    finished a other := by
  cases other <;> refine ⟨rfl,rfl,rfl,rfl,?_⟩
  -- Direct Eq.refl true. Leave reduction of the two long audits to the kernel.
  all_goals
    run_tac
      let proof ← Lean.Meta.mkEqRefl (Lean.mkConst ``Bool.true)
      (← Lean.Elab.Tactic.getMainGoal).assign proof
    done

theorem depend (a : Nat) :
    row a (a != 0) 40 = some (.build,some requested,0) ∧
    row a (a != 0) 53 = some (.ask,none,a) ∧
    row a (a != 0) 74 = some (.build,some requested,if a != 0 then 5 else 0) ∧
    finished a (a != 0) := (samePlan ..).2

end Twice
#print axioms Twice.depend

end Aperture.Graded.Port

import GradedClocks.Internal.ApertureTierBudget
import GradedClocks.Internal.ApertureTrace
import GradedClocks.Internal.AperturePrefix

/-! Delivery is stronger than reaching an empty continuation.
The terminal marker and the complete sequence of answer events are retained. -/
namespace Aperture.Graded
open Descent

inductive Trace {P W : Type} (R : Rules P W) (label : Op P W → Nat → Event) :
    State P W → List Event → State P W → Prop where
  | nil (s) : Trace R label s [] s
  | cons {x k op a es t} (rest : Trace R label (step R x k a op) es t) :
      Trace R label (.run x (op::k)) (label op a :: es) t

def clockLabel : I → Nat → Event
  | .ask _, n => .reply n
  | .launch, n | .build .., n | .wire .., n => .control n
  | _, _ => .silent

namespace Raw
variable {g d : Nat}

def sourceLabel (op : Instr g d) (n : Nat) :=
  if visible op then Event.reply n else .silent

theorem retained (b : Body g d) (op : Instr g d) (a : Nat) :
    (clockLabel (instr op) ((control b op).getD a)).external = sourceLabel op a := by
  cases op <;> rfl

theorem retainedWide (b : Body g d) (op : Instr g d) (a : Nat) :
    (clockLabel (instr op) (Graded.retained g (instr op) ((control b op).getD a))).external =
      (clockLabel (instr op) ((control b op).getD a)).external := by
  cases op <;> rfl

theorem embedTrace {K : Nat} (le : g ≤ K) {b : Body g d} {s t : Config g d} {es}
    (run : Trace (rules b) sourceLabel s es t) :
    ∃ xs, Trace (clock K d) clockLabel (project s) xs (project t) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      xs.flatMap Event.answers = es.flatMap Event.answers := by
  induction run with
  | nil => exact ⟨[],.nil _,rfl,rfl,rfl⟩
  | @cons x k op a es t rest ih =>
    obtain ⟨xs,h,he,hl,ha⟩ := ih
    rw [stepMap,largerStep le] at h
    refine ⟨_,.cons h,?_,?_,?_⟩
    · rw [List.map_cons,he]
      exact congrArg (· :: es) ((retainedWide b op a).trans (retained b op a))
    · simp [hl]
    · simp only [List.flatMap_cons,ha]
      cases op <;> rfl

end Raw

variable {P W : Type}

-- A pending outside instruction survives all private work. In particular
-- a bare empty stack is insufficient as a certificate of successful delivery.
def pendingObserver : List (Op P W) → Prop
  | [] => False
  | .launch :: _ | .ask _ :: _ | .observe :: _ => True
  | _ :: k => pendingObserver k

def Delivered (d : Nat) (x : Box P W) :=
  atom (wrap d x) = some (0,0,.endMark)

def Watching (d : Nat) : State P W → Prop
  | .blocked => True
  | .run x [] => Delivered d x
  | .run _ (op::k) => pendingObserver (op::k)

theorem pending {d : Nat} {k : List (Op P W)} (h : pendingObserver k) (x : Box P W) :
    Watching d (.run x k) := by
  cases k with
  | nil => contradiction
  | cons => exact h

theorem watchingStep (R : Rules P W) (x k a op)
    (h : Watching R.d (.run x (op::k))) : Watching R.d (step R x k a op) := by
  change pendingObserver (op::k) at h
  cases op with
  | observe =>
    simp only [step]
    split
    · rename_i eq
      exact eq
    · trivial
    · trivial
  | build =>
    simp only [step]
    split
    · unfold pick; split
      · exact pending (k := k) h _
      · trivial
    · exact pending (k := k) h _
    · exact h
    · exact h
    · exact h
  | wire =>
    simp only [step]
    split
    · exact pending (k := k) h _
    · unfold hit
      split
      · trivial
      · dsimp only
        split
        · exact pending (k := k) h _
        · split
          · split
            · split
              · exact pending (k := k) h _
              · trivial
            · trivial
          · trivial
    · exact pending (k := k) h _
    · exact pending (k := k) h _
  | call =>
    simp only [step]
    split <;> first | exact pending (k := k) h _ | exact h | trivial
  | opening =>
    simp only [step]
    split <;> first | exact pending (k := k) h _ | exact h | trivial
  | loop n => cases n
              · exact pending (k := k) h _
              · exact h
  | transport => exact pending (k := k) h _
  | second | «unseal» => exact h
  | launch | ask => trivial

theorem traceDelivery {R : Rules P W} {lab es s x}
    (run : Trace R lab s es (.run x [])) (init : Watching R.d s) : Delivered R.d x := by
  generalize eq : State.run x [] = t at run
  induction run with
  | nil => subst_vars; exact init
  | cons _ ih => exact ih (watchingStep R _ _ _ _ init) eq

def prefixOf : Nat → Stream → List Nat
  | 0, _ => []
  | n+1, g => g 0 :: prefixOf n (tail g)

namespace Raw
variable {gM d : Nat}

theorem deliverTrace {b : Body gM d} {s : Config gM d} (h : Clean (rules b) s)
    (acc : Acc (Edge (rules b)) s) (g : Stream) :
    ∃ x es, Trace (rules b) sourceLabel s es (.run x []) ∧
      es.flatMap Event.answers = prefixOf (reads (branch visible s acc) g) g := by
  induction h generalizing g with
  | done x => cases acc; exact ⟨x,[],.nil _,rfl⟩
  | @next x k op all ih =>
    rw [unfoldBranch]
    dsimp only
    split
    · rename_i e
      obtain ⟨y,es,run,count⟩ := ih (g 0) (acc.inv (.move x k op (g 0))) (tail g)
      exact ⟨y,_,.cons run,by simp [sourceLabel,e,List.flatMap_cons,Event.answers,
        count,reads,prefixOf]⟩
    · rename_i e
      obtain ⟨y,es,run,count⟩ := ih 0 (acc.inv (.move x k op 0)) g
      exact ⟨y,_,.cons run,by simp [sourceLabel,e,List.flatMap_cons,Event.answers,count]⟩
end Raw

end Aperture.Graded

namespace Aperture.Tier
open Aperture.Descent
open Factor (used program)

theorem everyDelivery {m : Pure.T} (D : Deriv [] m .ground) {K d : Nat}
    (grade : used D ≤ K) (le : guardFor D ≤ d) (g : Stream) :
    let ok := admits D le
    let t := Graded.Raw.runTree (program D) ok false
    let body := Graded.Raw.annotate (program D) ok
    Pure.Sees m t ∧
    ∃ (x : Graded.Raw.Value (used D) d) (es xs : List Event),
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Graded.Trace (Graded.clock K d) Graded.clockLabel Graded.start xs (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered d (Graded.Raw.erase x) ∧ xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = Graded.prefixOf (reads t g) g ∧
      xs.flatMap Event.answers = Graded.prefixOf (reads t g) g := by
  intro ok t body
  obtain ⟨clean,obs,_⟩ := wider D le
  obtain ⟨x,es,run,h⟩ := Graded.Raw.deliverTrace clean
    (Graded.accessible (Graded.Raw.rawStops _ ok)) g
  obtain ⟨xs,r,events,size,same⟩ := Graded.Raw.embedTrace grade run
  have trace : Graded.Trace (Graded.clock K d) Graded.clockLabel Graded.start xs (.run (Graded.Raw.erase x) []) := r
  exact ⟨obs,x,es,xs,run,Graded.traceDelivery run (by trivial),
    trace,Graded.traceDelivery trace (by trivial),events,size,h,same.trans h⟩

end Aperture.Tier

namespace Aperture.Tier

open Aperture.Descent
open Factor (program used)

/-- The grade-2 control answers once at every sufficiently large width,
even if a larger clock menu was chosen. The executable width-14 check
is separate; this theorem does not claim 51 is least. -/
theorem captureAnswers {K d : Nat} (grade : 2 ≤ K) (le : 51 ≤ d) (g : Stream) :
    let D := Capture4.typing
    let ok := admits D (Nat.le_trans (Nat.le_of_eq controlGuard) le)
    let body := Graded.Raw.annotate (program D) ok
    ∃ (x : Graded.Raw.Value (used D) d) (es xs : List Event),
      Graded.Trace (Graded.Raw.rules body) Graded.Raw.sourceLabel Graded.start es (.run x []) ∧
      Graded.Delivered d x ∧
      Graded.Trace (Graded.clock K d) Graded.clockLabel Graded.start xs
        (.run (Graded.Raw.erase x) []) ∧
      Graded.Delivered d (Graded.Raw.erase x) ∧
      xs.map Event.external = es ∧ xs.length = es.length ∧
      es.flatMap Event.answers = [g 0] ∧ xs.flatMap Event.answers = [g 0] := by
  intro D ok body
  obtain ⟨_,x,es,xs,r,a,c,b,e,l,y,z⟩ :=
    everyDelivery D grade (Nat.le_trans (Nat.le_of_eq controlGuard) le) g
  rw [(controlDelivery le).2] at y z
  exact ⟨x,es,xs,r,a,c,b,e,l,y,z⟩

end Aperture.Tier

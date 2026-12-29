import OperationalCommon.WOIssue.StockSponsorLiveWOIssue


/-!
**Search terms** · exact charge log of emitted transitions | dependent continuation
appends the log generated on the actual return. Audit only, never launch fuel.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

namespace Job
variable {A B : Type} {s : Job A} {z : A} {k : A → Job B} {y : B}
  {e : Event} {f : Unit → Job A}

def events : Job A → List Event
  | .done _ => []
  | .due _ e f => e :: events (f ())

def value : Job A → A
  | .done x => x
  | .due _ _ f => value (f ())

theorem Paid.returns (a : Paid h s z) : value s = z := by
  induction a with
  | done => rfl
  | due _ _ _ ih => exact ih

theorem eventsMap (s : Job A) (F : A → B) :
    events (map F s) = events s := by
  induction s with
  | done => rfl
  | due w e f ih => rw [map,events,events,ih]

theorem Paid.eventsBind (a : Paid h s z) (n : Nat) (k : A → Job B) :
    events (Job.bind n s k) = events s ++ events (k z) := by
  induction a with
  | done => rfl
  | due _ _ _ ih => rw [Job.bind,events,events,List.cons_append,ih]

theorem Paid.eventsWrap (a : Paid h s z) : events (wrapZero s) = events s := by
  rw [wrapZero,a.eventsBind,events,List.append_nil]

theorem Paid.eventsSeq (a : Paid h s z) (b : Paid n (k z) y) :
    events (Job.seq s k) = events s ++ events (k z) := by
  rw [Job.seq,a.eventsBind,b.eventsWrap]

theorem Paid.eventsIssue (a : Paid h (f ()) z) (e : Event) :
    events (issue e f) = e :: events (f ()) := by
  rw [issue,events,a.eventsWrap]

theorem eventsEmit (e : Event) (F : Unit → A) : events (emit e F) = [e] := rfl

theorem eventsTick {t : Job A} (a : tick s = some (e,t)) :
    events s = e :: events t ∧ value s = value t := by
  cases s with
  | done => contradiction
  | due => cases a; exact ⟨rfl,rfl⟩

#print axioms Paid.eventsSeq

end Job

end Reserve

end StockSponsor.Live.WOEditor

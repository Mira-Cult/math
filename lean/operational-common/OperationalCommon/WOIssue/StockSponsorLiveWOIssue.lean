import OperationalCommon.WOBind.StockSponsorLiveWOBind


/-!
**Search terms** · strict issuance after a deferred launch | dependent two-phase
task, return mapping and prepaid finite successor. Only stack depth is static.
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

def map (F : A → B) : Job A → Job B
  | .done x => .done (F x)
  | .due w e f => .due w e fun _ => map F (f ())

theorem mapTicket (F : A → B) (s : Job A) : ticket (map F s) = ticket s := by
  cases s <;> rfl

theorem Paid.map (a : Paid h s z) (F : A → B) : Paid h (map F s) (F z) := by
  induction a with
  | done => exact .done _
  | due l b _ ih => exact .due l (by rw [mapTicket]; exact b) ih

theorem Small.map (a : Small n s) (F : A → B) : Small n (map F s) := by
  cases s with
  | done => trivial
  | due w => cases w <;> exact a

def wrapZero (s : Job A) : Job A := bind 0 s done

theorem Paid.wrapped (a : Paid h s z) : Paid (h+1) (wrapZero s) z :=
  a.bind (n := 0) (k := Job.done) trivial (.done z)

theorem Paid.small (a : Paid h s z) : Small 1 (wrapZero s) :=
  smallBind (n := 0) (k := Job.done) trivial a

def seq (s : Job A) (k : A → Job B) : Job B := bind 1 s fun x => wrapZero (k x)

theorem Paid.seq (a : Paid h s z) (b : Paid h (k z) y) : Paid (h+1) (seq s k) y :=
  a.bind (k := fun x => wrapZero (k x)) b.small b.wrapped

def issue (e : Event) (f : Unit → Job A) : Job A := .due [] e fun _ => wrapZero (f ())

theorem belowIssue (a : Paid h s z) : before (ticket (wrapZero s)) (1::[]) := by
  cases a <;> rfl

theorem paidIssue {f : Unit → Job A} (e : Event) (a : Paid h (f ()) z) :
    Paid (h+1) (issue e f) z := .due (Nat.zero_le _) (belowIssue a) a.wrapped

theorem ticketIssue (e : Event) (f : Unit → Job A) : ticket (issue e f) = [1] := rfl

#print axioms Paid.seq
#print axioms paidIssue

end Job

end Reserve

end StockSponsor.Live.WOEditor

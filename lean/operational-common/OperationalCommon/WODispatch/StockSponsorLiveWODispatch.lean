import OperationalCommon.WOProof.StockSponsorLiveWOProofJobs
import OperationalCommon.WOTransmit.StockSponsorLiveWOTransmit


/-!
**Search terms** · single terminal certificate | syntax-only initial mark at the failed
edge, arithmetic answers first, then closure and actual constructor output.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

namespace Workshop
open Tile
open Job (Paid seq emit paidEmit)
open Bridge (cons)
variable {m : Nat} {xs : Fin m → Nat} {p : PR n} {q : Fin n → PR m}
  {b : PR m} {f : PR (m+2)}
open Job (events)
variable (r : PR 2) (l x y : Nat)

def negateResult (a : Answer r (input x y)) :=
  Job.emit .deny fun _ => returnProof (x := x) (y := y) a

def negative := Job.seq (compile r (input x y)) (negateResult r x y)

def introductions (q : Option Pf) := Job.emit .close fun _ => q.map (close r l x y)

def closed := Job.seq (negative r x y) (introductions r l x y)

def release := Job.seq (closed r l x y) Spool.transmit

def launch := Job.issue .expand fun _ => release r l x y

def budget := depth r + 4

theorem denied : Paid (depth r+1) (negative r x y) (arithmetic r x y) :=
  (covers r (input x y)).seq (k := negateResult r x y) (paidEmit _ _ _)

theorem introduced : Paid (depth r+2) (closed r l x y) (emitProof r l x y) :=
  (denied r x y).seq (k := introductions r l x y) (paidEmit _ _ _)

theorem sent : Paid (depth r+3) (release r l x y) (emitProof r l x y) :=
  (introduced r l x y).seq (k := Spool.transmit)
    ((Spool.paidLoad _).1.more (by omega))

theorem funded : Paid (budget r) (launch r l x y) (emitProof r l x y) :=
  Job.paidIssue (f := fun _ => release r l x y) .expand (sent r l x y)

theorem initial (g : Nat) : Job.price g (budget r) (launch r l x y) =
    mark g (budget r+1) [1] := rfl

theorem log : events (launch r l x y) = .expand ::
    (events (compile r (input x y)) ++ [.deny,.close] ++ Spool.itinerary (emitProof r l x y)) := by
  rw [launch,Job.issue,Job.events, (sent r l x y).eventsWrap,release,
    (introduced r l x y).eventsSeq (Spool.paidLoad _).1,(Spool.paidLoad _).2,closed]
  have a : Paid 0 (introductions r l x y (arithmetic r x y)) (emitProof r l x y) :=
    paidEmit _ _ _
  have b : Paid 0 (negateResult r x y (engine r (input x y))) (arithmetic r x y) :=
    paidEmit _ _ _
  rw [(denied r x y).eventsSeq a,negative,(covers r (input x y)).eventsSeq b]
  simp only [introductions,negateResult,Job.eventsEmit,List.append_assoc,List.cons_append,List.nil_append]

#print axioms funded
#print axioms initial
#print axioms log

end Workshop

end Reserve

end StockSponsor.Live.WOEditor

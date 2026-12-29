import OperationalCommon.WORebuild.StockSponsorLiveWORebuild


/-!
**Search terms** · separately paid copy of every output occurrence | transport only the
actual flat instructions across the boundary. The consumer sees no source tree.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)


namespace Reserve
open Graph (GState GBox GOp follow follow_append)
open KB (Word before)
variable {g d n i j a h : Nat} {l : List GBox} {x y : GBox} {r w : Word}

namespace Spool
open StockInferVisitBound (nodes)

open Job (Paid events)

def extract : State → Option Pf
  | ([q],[]) => some q
  | _ => none

def load (s : State) := Job.map extract (read s.2)
def transmit : Option Pf → Job (Option Pf)
  | none => .done none
  | some q => Job.seq (write q) load

def itinerary : Option Pf → List Event
  | none => []
  | some q => List.replicate (nodes q) .expand ++ List.replicate (nodes q) .output

theorem paidLoad (q : Option Pf) :
    Paid 2 (transmit q) q ∧ events (transmit q) = itinerary q := by
  cases q with
  | none => exact ⟨.done _,rfl⟩
  | some q =>
    obtain ⟨l,_,u,w,v,e⟩ := printed q
    have a : Paid 1 (load ([],l)) (some q) := v.map extract
    rw [transmit]
    refine ⟨u.seq a,?_⟩
    rw [u.eventsSeq a,w,load,Job.eventsMap]
    exact congrArg (List.replicate (nodes q) .expand ++ ·) e

theorem size (q : Pf) : (itinerary (some q)).length = 2 * nodes q := by
  simp [itinerary,Nat.two_mul]

#print axioms paidLoad

end Spool

end Reserve

end StockSponsor.Live.WOEditor

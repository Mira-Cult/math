import OperationalCommon.WODispatch.StockSponsorLiveWODispatch

/-! Exact count for the actually returned terminal certificate. The separate
recursion-row log theorems are not prerequisites of this endpoint. -/
namespace StockSponsor.Live.WOEditor.Reserve.Workshop
open Z3Source Aperture
open Aperture.Bridge (PR test)
open Tile
open Job (events)

theorem exactSize {r : PR 2} {l x y : Nat} {q : Pf} (e : emitProof r l x y = some q) :
    (events (launch r l x y)).length =
      (events (compile r (input x y))).length + 3 + 2 * StockInferVisitBound.nodes q := by
  rw [log,e]
  simp only [List.length_cons,List.length_append,List.length_nil,Spool.size]
  omega

#print axioms exactSize
end StockSponsor.Live.WOEditor.Reserve.Workshop

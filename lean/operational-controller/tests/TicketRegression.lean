import OperationalController.Physical.AutoTicketLedger
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare.Auto
open Aperture.Descent (Stream)
variable {k : Nat} {i : Input k} {o : Stream}

/-- A finite audit must cover each actual loss, not merely preserve aggregate charges. -/
def CoversLosses (i : Input k) (o : Stream) (l : List (Ticket k)) : Prop :=
  ∀ d, Loss i o d → ∃ t ∈ l, t.IssuedAt i o ∧ t.row i o = d

/-- Equal-priced distinct issued tickets cannot be exchanged for a duplicate,
even though the total number of tickets and the aggregate price are unchanged.
This is parametric over actual automatic executions, rather than a claim
that a new concrete input was run. -/
theorem duplicateDrop {u v : Ticket k} (hu : u.IssuedAt i o) (hv : v.IssuedAt i o)
    (ne : u ≠ v) (price : Ticket k → Nat) (same : price u = price v) :
    ([u,v] : List (Ticket k)).length = [u,u].length ∧
    ([u,v].map price).sum = ([u,u].map price).sum ∧
    ¬ CoversLosses i o [u,u] := by
  refine ⟨rfl,by simp [same],?_⟩
  intro h
  obtain ⟨t,mem,ht,row⟩ := h (v.row i o) (Ticket.matches hv)
  have e : t = u := by simpa using mem
  subst t
  exact ne (Ticket.only hu hv row)

#print axioms duplicateDrop
end StockSponsor.Live.Gentzen.Bare.Auto

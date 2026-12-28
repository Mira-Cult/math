import OrdinalAnalysis.Operational
import ResourceAccounting

set_option autoImplicit false
namespace OrdinalAnalysisAdaptersAccounting436
open OrdinalAnalysis
open StockSponsor
open StockSponsor.Live
open StockSponsor.Live.Gentzen (Wallet)

/-- History stores the actual paid pop count and actual residual queue.
The source is an independently funded wallet. This is not a full
program or proof-normalizer history. -/
abbrev History := Nat × Queue

def admitted (p : Wallet) (h : History) : Prop :=
  Moves h.1 p.queue h.2

/-- Actual hereditary wallet balance bounds every paid queue prefix. -/
def queueAccounting :
    Operational.HistoryAccounting admitted Prod.fst where
  bound := Wallet.balance
  upper p h m := by
    change h.1 ≤ p.balance
    rw [Wallet.paid p.backed m]
    exact Nat.le_add_left _ _

/-- The stronger exact residual equation for every legal paid prefix. -/
theorem exactPaid (p : Wallet) (h : History) (m : admitted p h) :
    p.balance = (Wallet.mk h.2 (p.backed.moves m)).balance + h.1 :=
  Wallet.paid p.backed m

/-- Any actual history which empties the wallet spends exactly its balance.
This is not an assertion that a particular proof controller empties it. -/
theorem exactEmpty (p : Wallet) (n : Nat) (h : Moves n p.queue []) :
    p.balance = n :=
  Wallet.exact_spend p.backed h

/-- All legal sponsored paid moves, plus strictly falling unpaid
administrative debt, are accessible from a backed initial queue. -/
theorem fundedRoot (d : Dial) (h : Backed d.queue) :
    Operational.RootedAccessibility Falls d :=
  ⟨funded_wf d h⟩

/-- No paid replay can create a second live permission by copying a
funded immutable bill value. -/
theorem noCopy (b : Bill) (s : Queue) (h : Backed (b::s)) (n : Nat) :
    ¬ Moves (n+1) (b::s) (b::b::s) :=
  no_copy b s h n

#print axioms queueAccounting
#print axioms exactPaid
#print axioms exactEmpty
#print axioms fundedRoot
#print axioms noCopy
end OrdinalAnalysisAdaptersAccounting436

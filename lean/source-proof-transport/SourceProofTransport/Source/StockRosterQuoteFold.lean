import SourceProofTransport.Source.StockRankPlanQuote

/-! Exact finite-rank arithmetic after the real per-job syntax bounds.
Dormant siblings and both passive proof leaves are additive. Rank
buckets need not descend consecutively for the bound to apply. -/
namespace StockRosterQuoteFold
open StockRankPlanQuote

def strata (g : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => b
  | j+1 => g (strata g b j)

theorem strataMono (g : Nat → Nat) (large : ∀ n, n ≤ g n) (b : Nat) {i j : Nat}
    (h : i ≤ j) : strata g b i ≤ strata g b j := by
  induction h with
  | refl => exact .refl
  | step _ below =>
    exact Nat.le_trans below (large _)

theorem chargeLocal {localCost localFans : Nat → Nat} {g : Nat → Nat} {b r : Nat}
    (large : ∀ n, n ≤ g n)
    (costOrder : ∀ n m, n ≤ m → localCost n ≤ localCost m)
    (fanOrder : ∀ n m, n ≤ m → localFans n ≤ localFans m) :
    ∀ {a own fans}, a ≤ r →
      own ≤ localCost (strata g b a) → fans ≤ localFans (strata g b a) →
      own ≤ localCost (strata g b r) ∧ fans ≤ localFans (strata g b r) := by
  intro a own fans levels spent count
  have z := strataMono g large b levels
  exact ⟨Nat.le_trans spent (costOrder _ _ z),Nat.le_trans count (fanOrder _ _ z)⟩

def costOf (shell fanout rank own : Nat) (roots : Nat) : Nat :=
  own+roots*reserve shell fanout rank

theorem exterior {shell fanout rank own rootBound spent : Nat} {jobs : List (Nat × Nat)}
    (fixed : spent ≤ own) (breadth : jobs.length ≤ rootBound)
    (bounded : ∀ j ∈ jobs, j.1 ≤ rank ∧ Envelope shell fanout j.1 j.2) :
    spent+(jobs.map Prod.snd).sum ≤ costOf shell fanout rank own rootBound := by
  have small : ∀ n ∈ jobs.map Prod.snd, n ≤ reserve shell fanout rank := by
    intro n seen
    obtain ⟨j,inList,rfl⟩ := List.mem_map.mp seen
    obtain ⟨d,e⟩ := bounded j inList
    exact Nat.le_trans (sufficient e) (monotone shell fanout d)
  have extras := sum_le_length small
  rw [List.length_map] at extras
  exact Nat.add_le_add fixed (Nat.le_trans extras (Nat.mul_le_mul_right _ breadth))

#print axioms strataMono
#print axioms chargeLocal
#print axioms exterior

end StockRosterQuoteFold

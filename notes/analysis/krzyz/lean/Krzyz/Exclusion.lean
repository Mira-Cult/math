module

public import Krzyz.Blaschke
public import Krzyz.CoeffTrace
public import Krzyz.Optimal

/-!
# Selecting a maximizer with the circle property

An interior zero gives the two real directions of the trace argument.
Their coefficient accelerations cancel, while the second derivative
of the perturbation contributes a strictly positive term.
-/

@[expose] public section
namespace Krzyz
variable {n N : ℕ}

theorem Trace.interior_exclusion (hn : 1 ≤ n) (hN : 1 ≤ N) : InteriorExclusion n N := by
  intro L δ p hδ hmax hv hm hL z hz he
  obtain ⟨d, e, pair⟩ := pair_of_A_zero hn hN p.1 p.2 z hv hm hz he
  exact no_pair_at_max hδ hmax hv hm hL pair

/-- Section 1, starting with a minimum support size. -/
theorem exists_optimal (hn : 1 ≤ n) (hN : 1 ≤ N) (hle : N ≤ n)
    (hd : HasDegree n N) (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) :
    Nonempty (Optimal n N) :=
  Trace.exists_optimal_of_exclusion hn hle hd hmin (Trace.interior_exclusion hn hN)

end Krzyz

module

public import Krzyz.Jets

/-!
# Passing from finite jets to one atomic configuration

When the support size and total mass have uniform upper bounds, the
attainable sequences of Taylor coefficients form a closed set in the
product topology. Each coefficient of a jet of increasing order is
eventually fixed.
-/

open Set Filter Topology
open Krzyz.Trace
@[expose] public section
noncomputable section
namespace Krzyz.Jet

/-- The same configuration can match every coefficient if each finite
jet admits a configuration with the same size and mass bounds. -/
theorem match_all {n : ℕ} {L : ℝ} {f : ℂ → ℂ}
    (h : ∀ d : ℕ, ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      Match d f (Trace.atomFn 1 p.1 p.2)) :
    ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      ∀ j : ℕ, coeff j f = coeff j (Trace.atomFn 1 p.1 p.2) := by
  let J (k : ℕ) (p : Params k) (j : ℕ) := coeff j (atomFn 1 p.1 p.2)
  have hc (k : ℕ) : Continuous (J k) := by
    apply continuous_pi
    intro j
    exact (continuous_atomFn_coeff k j).comp
      ((continuous_const (y := (1 : ℂ))).prodMk (continuous_id (X := Params k)))
  have hclosed : IsClosed (⋃ k ∈ Iic n, J k '' domain k L) :=
    (finite_Iic n).isClosed_biUnion fun k _ => ((compact_domain k L).image (hc k)).isClosed
  choose k hk p hp hm using h
  have ht : Tendsto (fun d => J (k d) (p d)) atTop (𝓝 fun j => coeff j f) := by
    refine tendsto_pi_nhds.mpr fun j => tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop j] with d hd using hm d j hd
  have hmem := hclosed.mem_of_tendsto ht (Eventually.of_forall fun d =>
    mem_iUnion₂.mpr ⟨k d, hk d, p d, hp d, rfl⟩)
  obtain ⟨m, hmn, q, hq, he⟩ := mem_iUnion₂.mp hmem
  exact ⟨m, hmn, q, hq, fun j => congrFun he.symm j⟩

end Krzyz.Jet

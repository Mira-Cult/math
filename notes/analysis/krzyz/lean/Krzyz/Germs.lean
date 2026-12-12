module

public import Krzyz.Traces

/-!
# Local continuations on a common slit

The primary continuation G gives the slit continuation by conjugation.
Taking differences preserves this pair of identities. The branch
functions here are used only in the open upper half-plane.
-/

open Set Filter Topology Complex ComplexConjugate
@[expose] public section
noncomputable section
namespace Krzyz
open Slit (upper)

/-- Agreement on the upper half of a neighborhood, even if values on
the real axis have yet to be assigned. -/
def ConjugateGerms (X Z : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ X =ᶠ[𝓝[upper] (x : ℂ)] G ∧
    Z =ᶠ[𝓝[upper] (x : ℂ)] conj ∘ G ∘ conj

variable {X Z W U : ℂ → ℂ} {x : ℝ}

lemma ConjugateGerms.neg (h : ConjugateGerms X Z x) : ConjugateGerms (-X) (-Z) x := by
  obtain ⟨G, ha, hp, hs⟩ := h
  refine ⟨-G, ha.neg, hp.neg, ?_⟩
  filter_upwards [hs] with w hw
  simp [hw]

lemma ConjugateGerms.sub (h : ConjugateGerms X Z x) (h' : ConjugateGerms W U x) :
    ConjugateGerms (X - W) (Z - U) x := by
  obtain ⟨G, ha, hp, hs⟩ := h
  obtain ⟨H, hb, hq, ht⟩ := h'
  refine ⟨G - H, ha.sub hb, hp.sub hq, ?_⟩
  filter_upwards [hs, ht] with w hw hw'
  simp [hw, hw']

namespace Phase.OnePole

variable {n N : ℕ} {f : ℂ → ℂ} {a : Atoms N f} {j : Fin N} {u l r : ℝ}
    {K : Set ℂ} (s : OnePole a n j (u : ℂ) K)

/-- The same lower-arc side hypothesis as in OnePole.traces suffices for
the whole local continuation needed for §7. -/
theorem germs (hX : IsPrimary a n X) (hZ : Slit.IsInverse s.quotient Z l r)
    {z : ℂ} (hz : z ∈ upper) (ht : Q a n z = x)
    (hside : ∀ᶠ w in 𝓝 (conj z), 0 < (Q a n w).im → w ∈ K) :
    ConjugateGerms X Z x := by
  obtain ⟨G, ha, hg, hi, _, he⟩ := hX.continuation s.degree hz ht
  refine ⟨G, ha, he.mono (fun _ h => h.eq_of_nhds.symm), ?_⟩
  let H := conj ∘ G ∘ conj
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
  have htend : Tendsto H (𝓝 (x : ℂ)) (𝓝 (conj z)) := by
    have hval : Tendsto G (𝓝 (x : ℂ)) (𝓝 z) := by simpa only [hg] using ha.continuousAt.tendsto
    exact (continuous_star.tendsto _).comp (hval.comp hc)
  have hn : conj z ≠ (u : ℂ) := by
    intro h
    have h0 := congrArg im h
    simp at h0
    exact (ne_of_gt hz) h0
  have hv : ∀ᶠ w in 𝓝 (x : ℂ), Q a n (H w) = w ∧
      (0 < (Q a n (H w)).im → H w ∈ K) ∧ H w ≠ (u : ℂ) := by
    filter_upwards [hc.eventually hi, htend.eventually hside,
      htend.eventually (eventually_ne_nhds hn)] with w hw hs hn'
    refine ⟨?_, hs, hn'⟩
    simp only [H, Function.comp_apply, conj_Q, show Q a n (G (conj w)) = conj w from hw,
      starRingEnd_self_apply]
  filter_upwards [self_mem_nhdsWithin, hv.filter_mono nhdsWithin_le_nhds] with w hw hw'
  obtain ⟨heq, hs, hn'⟩ := hw'
  have hk : H w ∈ K := hs (heq.symm ▸ (show 0 < w.im from hw))
  have hq : s.quotient.Q (H w) = w := (s.value hn').trans heq
  exact ((hZ w (Slit.mem_target.mpr (Or.inl (ne_of_gt hw)))).2 _
    ⟨hk, (div_eq_iff (show s.quotient.D (H w) ≠ 0 from sub_ne_zero.mpr hn')).mp hq⟩).symm

end Phase.OnePole
end Krzyz

module

public import Krzyz.Jets

/-! Small atomic jet witnesses for normalized coefficient extremizers. -/

open Complex Set Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Jet

/-- Every irredundant atomic representation of a normalized extremizer has at most
`n` nodes. -/
theorem card_le {n k : ℕ} {f : ℂ → ℂ} (a : Atoms k f)
    (hn : 1 ≤ n) (hf : IsExtremal n f) (hnorm : Normalized n f) : k ≤ n := by
  let S : Finset ℂ := Finset.univ.image a.node
  have hcard : S.card = k := by
    simp [S, Finset.card_image_of_injective _ a.distinct]
  have hz : ∀ z ∈ S, ‖z‖ = 1 ∧ tau n f z = 0 := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨a.unit i, a.tau_node hf hnorm i⟩
  exact hcard ▸ tau_zero_count hn hf hnorm S hz

/-- Atomic jets at any finite order may be chosen with at most `n` atoms for
an extremizer of the `n`th coefficient. -/
theorem small_jets {n : ℕ} {f : ℂ → ℂ} {L : ℝ}
    (hn : 1 ≤ n) (h : AtomicJets) (hf : IsExtremal n f)
    (hnorm : Normalized n f) (cut : Trace.Cutoff n L) (d : ℕ) :
    ∃ k, k ≤ n ∧ ∃ p ∈ Trace.domain k L,
      Match d f (Trace.atomFn 1 p.1 p.2) := by
  obtain ⟨K, _, v, m, hv, hm, hmatch⟩ :=
    h (max d n) f hf.1 hnorm.1
  let g : ℂ → ℂ := Trace.atomFn 1 v m
  have hpos : ∃ i : Fin K, 0 < m i := by
    by_contra hnone
    have hk : K = 0 := by
      by_contra hK
      exact hnone ⟨⟨0, Nat.pos_of_ne_zero hK⟩, hm _⟩
    have hzero : f 0 = g 0 := by
      simpa [Match, coeff_zero] using hmatch 0 (Nat.zero_le _)
    have hgzero : g 0 = 1 := by
      subst K
      simp [g, Trace.atomFn]
    have hfsmall := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    rw [hzero, hgzero] at hfsmall
    simp at hfsmall
  have hgadm : Admissible g :=
    Trace.atomFn_admissible 1 v m (by simp) hv (fun i => (hm i).le) hpos
  have hcoeff : coeff n f = coeff n g := hmatch n (Nat.le_max_right d n)
  have hgext : IsExtremal n g := by
    refine ⟨hgadm, ?_⟩
    intro q hq
    rw [← hcoeff]
    exact hf.2 q hq
  have hgnorm : Normalized n g := by
    constructor
    · have hzero : f 0 = g 0 := by
        simpa [Match, coeff_zero] using hmatch 0 (Nat.zero_le _)
      rw [← hzero]
      exact hnorm.1
    · rw [← hcoeff]
      exact hnorm.2
  obtain ⟨k, _, _, ⟨a⟩⟩ := Trace.compress hv (fun i => (hm i).le)
  have hkn : k ≤ n := card_le a hn hgext hgnorm
  refine ⟨k, hkn, (a.node, a.mass), cut.mem hn hgext a, ?_⟩
  have he : Trace.atomFn 1 a.node a.mass =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    change Trace.atomFn 1 a.node a.mass z = Trace.atomFn 1 v m z
    rw [a.repr z hz]
    simp [Trace.atomFn, Krzyz.herglotz]
  intro j hj
  have hjmatch := hmatch j (hj.trans (Nat.le_max_left d n))
  have hjcoeff : coeff j g = coeff j (Trace.atomFn 1 a.node a.mass) := by
    simp only [coeff, he.iteratedDeriv_eq j]
  exact hjmatch.trans hjcoeff

end Krzyz.Jet

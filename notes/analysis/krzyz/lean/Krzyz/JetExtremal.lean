module

public import Krzyz.Jets

/-!
# Attainment from finite jets

After rotating the output to make the constant coefficient positive, the
degree-n jet supplies a configuration with at most dimension n atoms.
The mass cutoff excludes every configuration above the cutoff from the
range of interest, which starts at the value 2/e achieved by the model.
Thus a finite union of compact coefficient images contains every competing
value in that range. The maximum has a positive mass and so is admissible.
-/

open Set Krzyz.Trace

@[expose] public section
noncomputable section
namespace Krzyz.Jet

variable {n : ℕ} {L : ℝ} {f : ℂ → ℂ}

private def gains (n : ℕ) (L : ℝ) : Set ℝ :=
  ⋃ k ∈ Iic (dimension n), gain n '' domain k L

private theorem compact_gains (n : ℕ) (L : ℝ) : IsCompact (gains n L) :=
  (finite_Iic (dimension n)).isCompact_biUnion fun k _ =>
    (compact_domain k L).image (continuous_gain n k)

/-- The phase adjustment preserves the coefficient norm. Only the zeroth
coefficient needs to be normalized for the finite jet hypothesis. -/
private theorem normalize_output (n : ℕ) (hf : Admissible f) :
    ∃ g, Admissible g ∧ g 0 = (‖g 0‖ : ℂ) ∧ ‖coeff n g‖ = ‖coeff n f‖ := by
  have h₀ := (hf.2 0 (Metric.mem_ball_self zero_lt_one)).1
  let ζ : ℂ := (‖f 0‖ : ℂ) / f 0
  have hζ : ‖ζ‖ = 1 := by
    rw [show ζ = (‖f 0‖ : ℂ) / f 0 from rfl, norm_div,
      Complex.norm_of_nonneg (norm_nonneg _), div_self h₀.ne']
  refine ⟨fun z => ζ * f z, ?_, ?_, ?_⟩
  · simpa only [one_mul] using admissible_rotate hf hζ (norm_one (α := ℂ))
  · rw [norm_mul, hζ, one_mul]
    exact div_mul_cancel₀ _ (norm_pos_iff.mp h₀)
  · rw [coeff_const_mul, norm_mul, hζ, one_mul]

private theorem mem_gains (cut : Cutoff n L) (h : AtomicJets) (hf : Admissible f)
    (hbig : 2 / Real.exp 1 ≤ ‖coeff n f‖) : ‖coeff n f‖ ∈ gains n L := by
  obtain ⟨g, hg, h₀, hc⟩ := normalize_output n hf
  obtain ⟨k, hk, v, m, hv, hm, hjet⟩ := h n g hg h₀
  have he : gain n (v, m) = ‖coeff n f‖ := by
    change ‖coeff n (atomFn 1 v m)‖ = _
    rw [← hjet n le_rfl, hc]
  have hm' : ∀ j, 0 ≤ m j := fun j => (hm j).le
  have hL : ∑ j, m j < L := by
    apply lt_of_not_ge
    intro hmass
    exact (cut k v m hv hm' hmass).not_ge (hbig.trans_eq he.symm)
  exact mem_iUnion₂.mpr ⟨k, hk, (v, m), ⟨hv, hm', hL.le⟩, he⟩

/-- Attainment for the strict admissible class. This argument requires
neither the representation of every maximizer nor the sharp upper bound. -/
theorem exists_extremal (hn : 1 ≤ n) (h : AtomicJets) : ∃ f, IsExtremal n f := by
  obtain ⟨L, cut⟩ := exists_cutoff n
  have hbase : 2 / Real.exp 1 ∈ gains n L := by
    have hr : IsRotation n (model n 1 1) :=
      ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
    rw [← norm_coeff_of_rotation hn hr]
    exact mem_gains cut h (model_admissible hn norm_one norm_one)
      (norm_coeff_of_rotation hn hr).ge
  obtain ⟨M, hM, hmax⟩ := (compact_gains n L).exists_isGreatest ⟨_, hbase⟩
  obtain ⟨k, -, p, hp, rfl⟩ := mem_iUnion₂.mp hM
  have hlower : 2 / Real.exp 1 ≤ gain n p := hmax hbase
  have hm : ∃ j, 0 < p.2 j := by
    by_contra! hz
    have he : p.2 = 0 := funext fun j => le_antisymm (hz j) (hp.2.1 j)
    have hzero : gain n p = 0 := by
      change gain n (p.1, p.2) = 0
      rw [he, gain_zero hn]
    exact (show 0 < 2 / Real.exp 1 by positivity).not_ge (hlower.trans_eq hzero)
  refine ⟨atomFn 1 p.1 p.2, atomFn_admissible 1 p.1 p.2 norm_one hp.1 hp.2.1 hm, ?_⟩
  intro g hg
  rcases le_total ‖coeff n g‖ (2 / Real.exp 1) with hsmall | hbig
  · exact hsmall.trans hlower
  · exact hmax (mem_gains cut h hg hbig)

/-- Attainment in the non-strict convention as well. A function attaining
unit norm in the disk has zero coefficient at every positive degree. -/
theorem attainment (hn : 1 ≤ n) (h : AtomicJets) : Published.Attainment n := by
  obtain ⟨f, hf, hmax⟩ := exists_extremal hn h
  refine ⟨f, Published.of_admissible hf, ?_⟩
  intro g hg
  rcases Published.strict_or_zero hn hg with ha | hz
  · exact hmax g ha
  · rw [hz, norm_zero]
    exact norm_nonneg _

end Krzyz.Jet

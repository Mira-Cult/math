module

public import Krzyz.Reduction
public import Mathlib.Analysis.Complex.AbsMax

/-!
# Exact interfaces for the two classical inputs

MSUV15, Introduction, (1)–(4). These propositions are theorem parameters,
not axioms introduced into Lean. Their convention permits norm one, and
(3) uses positive real coefficients at degrees zero and n.
-/

open Filter Topology
@[expose] public section
noncomputable section
namespace Krzyz.Published

def Class (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, 0 < ‖f z‖ ∧ ‖f z‖ ≤ 1

/-- Attainment following (1). -/
def Attainment (n : ℕ) : Prop :=
  ∃ f, Class f ∧ ∀ g, Class g → ‖coeff n g‖ ≤ ‖coeff n f‖

/-- The finite exponential form (4) for an extremizer normalized as in (3).
The nodes here need not be distinct. -/
def Representation (n : ℕ) : Prop :=
  ∀ f, Class f → f 0 = (‖f 0‖ : ℂ) →
    (∀ g, Class g → g 0 = (‖g 0‖ : ℂ) → (coeff n g).re ≤ (coeff n f).re) →
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ ∃ (α : Fin k → ℂ) (r : Fin k → ℝ),
      (∀ j, ‖α j‖ = 1) ∧ (∀ j, 0 < r j) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
        (∑ j, (r j : ℂ) * ((α j * z + 1) / (α j * z - 1)))

variable {n : ℕ} {f : ℂ → ℂ}

lemma of_admissible (hf : Admissible f) : Class f :=
  ⟨hf.1, fun z hz => ⟨(hf.2 z hz).1, (hf.2 z hz).2.le⟩⟩

lemma strict_or_zero (hn : 1 ≤ n) (hf : Class f) : Admissible f ∨ coeff n f = 0 := by
  by_cases h : ∃ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ = 1
  · right
    obtain ⟨z, hz, he⟩ := h
    have hm : IsMaxOn (norm ∘ f) (Metric.ball (0 : ℂ) 1) z :=
      fun x hx => (hf.2 x hx).2.trans_eq he.symm
    have heq : f =ᶠ[𝓝 (0 : ℂ)] fun _ => f z :=
      eventuallyEq_of_mem (Metric.ball_mem_nhds 0 zero_lt_one)
        (Complex.eq_const_of_exists_max hf.1 hz hm)
    unfold coeff
    rw [heq.iteratedDeriv_eq n]
    rw [iteratedDeriv_const, ite_eq_right (Nat.ne_of_gt hn), zero_div]
  · left
    exact ⟨hf.1, fun z hz => ⟨(hf.2 z hz).1, (hf.2 z hz).2.lt_of_ne
      (fun he => h ⟨z, hz, he⟩)⟩⟩

theorem exists_extremal (hn : 1 ≤ n) (h : Attainment n) : ∃ f, IsExtremal n f := by
  obtain ⟨f, hf, he⟩ := h
  rcases strict_or_zero hn hf with ha|hz
  · exact ⟨f, ha, fun g hg => he g (of_admissible hg)⟩
  · have hr : IsRotation n (model n 1 1) :=
      ⟨1, 1, norm_one, norm_one, fun _ _ => rfl⟩
    have hle := he _ (of_admissible (model_admissible hn (norm_one (α := ℂ)) (norm_one (α := ℂ))))
    rw [hz, norm_zero, norm_coeff_of_rotation hn hr] at hle
    exact False.elim (not_lt_of_ge hle (by positivity))

/-- Merge repeated nodes, adding their masses. -/
theorem merge {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (α : Fin k → ℂ) (r : Fin k → ℝ) (hα : ∀ j, ‖α j‖ = 1) (hr : ∀ j, 0 < r j)
    (he : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = Complex.exp
      (-(∑ j, (r j : ℂ) * ((1 + α j * z) / (1 - α j * z))))) :
    ∃ m, 1 ≤ m ∧ m ≤ n ∧ Nonempty (Atoms m f) := by
  let S := Finset.univ.image α
  let e := S.equivFin
  let q : Fin k → Fin S.card := fun i => e ⟨α i, Finset.mem_image_of_mem α (Finset.mem_univ i)⟩
  let node : Fin S.card → ℂ := fun j => (e.symm j).val
  have hinj : Function.Injective node := Subtype.val_injective.comp e.symm.injective
  have hnq (i : Fin k) : node (q i) = α i := by simp [node, q]
  have hsurj (j : Fin S.card) : ∃ i, q i = j := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm j).property
    exact ⟨i, hinj ((hnq i).trans hi)⟩
  have hpos : 1 ≤ S.card := Fin.pos (q ⟨0, hk⟩)
  have hle : S.card ≤ k := Finset.card_image_le.trans_eq (by simp)
  let mass (j : Fin S.card) := ∑ i : Fin k with q i = j, r i
  refine ⟨S.card, hpos, hle.trans hkn, ⟨⟨node, hinj, ?_, mass, ?_, ?_⟩⟩⟩
  · intro j
    obtain ⟨i, rfl⟩ := hsurj j
    rw [hnq, hα]
  · intro j
    obtain ⟨i, hi⟩ := hsurj j
    exact Finset.sum_pos (fun i _ => hr i)
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  · intro z hz
    rw [he z hz]
    congr 2
    rw [← Finset.sum_fiberwise Finset.univ q]
    apply Finset.sum_congr rfl
    intro j _
    unfold mass
    rw [Complex.ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← (Finset.mem_filter.mp hi).2, hnq]

theorem represents_maxima (hn : 1 ≤ n) (h : Representation n) : RepresentsMaxima n := by
  intro f he hnrm
  obtain ⟨c, hc, hc'⟩ := unit_nth_root (w := -1) hn (by simp)
  let g (z : ℂ) := f (c * z)
  have hg : Class g := of_admissible (by
    simpa [g] using admissible_rotate he.1 (norm_one (α := ℂ)) hc)
  have h0 : g 0 = (‖g 0‖ : ℂ) := by simpa only [g, mul_zero] using hnrm.1
  have hgcoeff : coeff n g = (‖coeff n f‖ : ℂ) := by
    unfold g
    rw [coeff_scale he.1.1 hc.le, hc', hnrm.2]
    simp
  have himax : ∀ w, Class w → w 0 = (‖w 0‖ : ℂ) → (coeff n w).re ≤ (coeff n g).re := by
    intro w hw _
    rw [hgcoeff, Complex.ofReal_re]
    apply (Complex.re_le_norm _).trans
    rcases strict_or_zero hn hw with ha|hz
    · exact he.2 w ha
    · rw [hz, norm_zero]
      exact norm_nonneg _
  obtain ⟨k, hk, hkn, α, r, hα, hr, hrepr⟩ := h g hg h0 himax
  apply merge hk hkn (fun i => α i * c⁻¹) r (by simp [hα, hc]) hr
  intro z hz
  have hi : ‖c⁻¹‖ = 1 := by simp [hc]
  have hval := hrepr (c⁻¹ * z) (mul_mem_disk hi.le hz)
  have hcn : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; exact zero_lt_one)
  unfold g at hval
  rw [mul_inv_cancel_left₀ hcn] at hval
  rw [hval, ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_assoc, add_comm _ (1 : ℂ), ← neg_sub (1 : ℂ), div_neg, mul_neg]

end Krzyz.Published

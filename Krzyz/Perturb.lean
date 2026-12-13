module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith

/-!
# Compact lexicographic selection by a vanishing perturbation

For continuous real-valued objectives on a nonempty compact first-countable
space, maximizers of `J + δ H` have subsequential limits that first maximize
`J`, then maximize `H` among the `J`-maximizers. The second theorem records a
closed-condition consequence when every `J`-maximizer is in an open interior
region and all perturbed maximizers in that region satisfy the condition.
-/

@[expose] public section
noncomputable section
namespace Krzyz.Perturb

open Filter Topology Set

/-- Choose a maximizer of each positive perturbation. One subsequential limit
is a `J`-maximizer that maximizes `H` among all `J`-maximizers. -/
theorem exists_lexicographic_perturbation_limit
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [FirstCountableTopology K] [Nonempty K]
    (J H : K → ℝ) (hJ : Continuous J) (hH : Continuous H)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0)) :
    ∃ (chosen : ℕ → K) (a : K) (φ : ℕ → ℕ),
      (∀ n, IsMaxOn (fun x => J x + δ n * H x) univ (chosen n)) ∧
      StrictMono φ ∧
      Tendsto (chosen ∘ φ) atTop (𝓝 a) ∧
      IsMaxOn J univ a ∧
      (∀ y, IsMaxOn J univ y → H y ≤ H a) := by
  have hpert_exists : ∀ n, ∃ x : K,
      IsMaxOn (fun y => J y + δ n * H y) univ x := by
    intro n
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
      (hJ.add ((continuous_const : Continuous fun _ : K => δ n).mul hH)).continuousOn
    exact ⟨x, hx⟩
  let chosen : ℕ → K := fun n => Classical.choose (hpert_exists n)
  have hchosen (n : ℕ) :
      IsMaxOn (fun y => J y + δ n * H y) univ (chosen n) :=
    Classical.choose_spec (hpert_exists n)
  obtain ⟨a, -, φ, hφ, hlim⟩ :=
    isCompact_univ.tendsto_subseq (fun n => Set.mem_univ (chosen n))
  have hJmax_exists : ∃ y : K, IsMaxOn J univ y := by
    obtain ⟨y, -, hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hJ.continuousOn
    exact ⟨y, hy⟩
  obtain ⟨y₀, hy₀max⟩ := hJmax_exists
  have hJbound : ∀ y : K, J y ≤ J y₀ := by
    intro y
    exact (isMaxOn_iff.mp hy₀max) y (Set.mem_univ y)

  let xsub : ℕ → K := fun n => chosen (φ n)
  have hxlim : Tendsto xsub atTop (𝓝 a) := by
    simpa [xsub, Function.comp_def] using hlim
  have hδsub : Tendsto (fun n => δ (φ n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hδlim.comp hφ.tendsto_atTop
  have hJlim : Tendsto (fun n => J (xsub n)) atTop (𝓝 (J a)) := by
    simpa [Function.comp_def, xsub] using (hJ.tendsto a).comp hlim
  have hHlim : Tendsto (fun n => H (xsub n)) atTop (𝓝 (H a)) := by
    simpa [Function.comp_def, xsub] using (hH.tendsto a).comp hlim
  have hdiff : Tendsto (fun n => H (xsub n) - H y₀) atTop
      (𝓝 (H a - H y₀)) := by
    simpa using hHlim.sub_const (H y₀)
  have hprod : Tendsto (fun n => δ (φ n) * (H (xsub n) - H y₀)) atTop
      (𝓝 0) := by
    simpa using hδsub.mul hdiff
  have hcomparison_limit :
      Tendsto (fun n => J (xsub n) + δ (φ n) * (H (xsub n) - H y₀))
        atTop (𝓝 (J a)) := by
    simpa using hJlim.add hprod
  have hJlower : J y₀ ≤ J a := by
    apply ge_of_tendsto' hcomparison_limit
    intro n
    have hpert := (isMaxOn_iff.mp (hchosen (φ n))) y₀ (Set.mem_univ y₀)
    have hJle := hJbound (xsub n)
    dsimp [xsub] at hpert hJle ⊢
    nlinarith [hpert, hJle]
  have haJmax : IsMaxOn J univ a := by
    apply isMaxOn_iff.mpr
    intro y hy
    exact (hJbound y).trans hJlower

  have haHmax : ∀ y, IsMaxOn J univ y → H y ≤ H a := by
    intro y hymax
    have hy₀le : J y₀ ≤ J y := (isMaxOn_iff.mp hymax) y₀ (Set.mem_univ y₀)
    have hyle : J y ≤ J y₀ := hJbound y
    have hJeq : J y = J y₀ := le_antisymm hyle hy₀le
    have hpoint : ∀ n, H y ≤ H (xsub n) := by
      intro n
      have hpert := (isMaxOn_iff.mp (hchosen (φ n))) y (Set.mem_univ y)
      have hJle := hJbound (xsub n)
      have hmul : δ (φ n) * H y ≤ δ (φ n) * H (xsub n) := by
        dsimp [xsub] at hpert hJle ⊢
        rw [hJeq] at hpert
        nlinarith [hpert, hJle]
      exact le_of_mul_le_mul_left hmul (hδpos (φ n))
    exact ge_of_tendsto' hHlim hpoint
  exact ⟨chosen, a, φ, hchosen, hφ, hxlim, haJmax, haHmax⟩

/-- The selected limit also satisfies a closed condition if every primary
maximizer lies in an open region where all perturbed maximizers satisfy it. -/
theorem exists_lexicographic_limit_with_closed_condition
    {K : Type*} [TopologicalSpace K] [CompactSpace K]
    [FirstCountableTopology K] [Nonempty K]
    (J H : K → ℝ) (hJ : Continuous J) (hH : Continuous H)
    (δ : ℕ → ℝ) (hδpos : ∀ n, 0 < δ n)
    (hδlim : Tendsto δ atTop (𝓝 0))
    (U C : Set K) (hUopen : IsOpen U) (hCclosed : IsClosed C)
    (hJinside : ∀ x, IsMaxOn J univ x → x ∈ U)
    (hpertgood : ∀ n x,
      IsMaxOn (fun y => J y + δ n * H y) univ x → x ∈ U → x ∈ C) :
    ∃ (chosen : ℕ → K) (a : K) (φ : ℕ → ℕ),
      (∀ n, IsMaxOn (fun x => J x + δ n * H x) univ (chosen n)) ∧
      StrictMono φ ∧
      Tendsto (chosen ∘ φ) atTop (𝓝 a) ∧
      IsMaxOn J univ a ∧
      (∀ y, IsMaxOn J univ y → H y ≤ H a) ∧
      a ∈ C := by
  obtain ⟨chosen, a, φ, hchosen, hφ, hlim, haJmax, haHmax⟩ :=
    exists_lexicographic_perturbation_limit J H hJ hH δ hδpos hδlim
  have haU : a ∈ U := hJinside a haJmax
  have hUevent : ∀ᶠ n in atTop, (chosen ∘ φ) n ∈ U :=
    hlim.eventually (hUopen.mem_nhds haU)
  have hCevent : ∀ᶠ n in atTop, (chosen ∘ φ) n ∈ C :=
    hUevent.mono fun n hn => hpertgood (φ n) (chosen (φ n)) (hchosen (φ n)) hn
  have haC : a ∈ C := hCclosed.mem_of_tendsto hlim hCevent
  exact ⟨chosen, a, φ, hchosen, hφ, hlim, haJmax, haHmax, haC⟩

end Krzyz.Perturb
end

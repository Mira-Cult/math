module

public import Krzyz.Statement
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Integrating the interval comparison

The final comparison starts from the integrated density identity.
Its sign gives the coefficient bound and controls the equality case.
The hypotheses below are supplied by the period construction using the
analytic estimates. The density and comparison identities are proved separately.
-/

open Set MeasureTheory
open scoped BigOperators

@[expose] public section
noncomputable section
namespace Krzyz

/-- Data on one period. The sets in the application are the positive
intervals in inverse phase coordinates. The proof only needs open pieces.
Values of ρ at the exceptional endpoints can be set to zero. -/
structure Period (N : ℕ) where
  domain : Set ℝ
  measurable : MeasurableSet domain
  pieces : Fin N → Set ℝ
  inside : ∀ i, pieces i ⊆ domain
  isOpen : ∀ i, IsOpen (pieces i)
  pairwise : Pairwise (Function.onFun Disjoint pieces)
  ρ : ℝ → ℝ
  ψ : ℝ → ℝ
  H : Fin N → ℝ → ℝ

namespace Period
variable {N n : ℕ} {M : ℝ} (p : Period N)

def F (x : ℝ) : ℝ := p.ψ x - Real.cos x

def K (i : Fin N) (x : ℝ) : ℝ := p.F x + p.ψ x - p.H i x

def remainder : Set ℝ := p.domain \ ⋃ i, p.pieces i

def outside : ℝ := ∫ x in p.remainder, p.ρ x * p.ψ x

def pieceIntegral (i : Fin N) : ℝ := ∫ x in p.pieces i, p.ρ x * p.K i x

/-- The mean of the model, the coefficient identity (1), and the result
of integrating (3) with (5). All integrability needed below is explicit. -/
structure Moments (n : ℕ) (M : ℝ) : Prop where
  intPsi : IntegrableOn (fun x => p.ρ x * p.ψ x) p.domain
  intCos : IntegrableOn (fun x => p.ρ x * Real.cos x) p.domain
  intCorrection : ∀ i, IntegrableOn (fun x => p.ρ x * (p.F x - p.H i x)) (p.pieces i)
  mean : (∫ x in p.domain, p.F x) = 2 * Real.pi * (n : ℝ) / Real.exp 1
  coeff : (∫ x in p.domain, p.ρ x * Real.cos x) = -(Real.pi * (n : ℝ) * M)
  balance : (∫ x in p.domain, p.F x) =
    (∫ x in p.domain, p.ρ x * p.F x) +
    ∑ i, ∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)

/-- Positivity of the density on each piece, of the model term on the
complement, and the non-strict part of the interval comparison (B). -/
structure Comparison : Prop where
  density : ∀ i, ∀ x ∈ p.pieces i, 0 < p.ρ x
  outside : ∀ x ∈ p.remainder, 0 ≤ p.ρ x * p.ψ x
  lower : ∀ i, ∀ x ∈ p.pieces i, 0 ≤ p.K i x

lemma remainder_measurable : MeasurableSet p.remainder :=
  p.measurable.diff (MeasurableSet.iUnion fun i => (p.isOpen i).measurableSet)

lemma intPiece (h : p.Moments n M) (i : Fin N) :
    IntegrableOn (fun x => p.ρ x * p.K i x) (p.pieces i) := by
  have e : (fun x => p.ρ x * p.K i x) =
      fun x => p.ρ x * p.ψ x + p.ρ x * (p.F x - p.H i x) := by
    funext x
    unfold K
    ring
  rw [e]
  exact (h.intPsi.mono_set (p.inside i)).add (h.intCorrection i)

/-- Identity (6). The nonnegative terms are actual Lebesgue integrals. -/
theorem deficit (h : p.Moments n M) :
    Real.pi * (n : ℝ) * (2 / Real.exp 1 - M) =
      p.outside + ∑ i, p.pieceIntegral i := by
  have hpart : (∫ x in p.domain, p.ρ x * p.ψ x) =
      p.outside + ∑ i, ∫ x in p.pieces i, p.ρ x * p.ψ x := by
    have hu : (⋃ i, p.pieces i) ⊆ p.domain := iUnion_subset p.inside
    have heq : p.domain = p.remainder ∪ ⋃ i, p.pieces i :=
      (sdiff_union_of_subset hu).symm
    rw [heq, remainder, setIntegral_union disjoint_sdiff_left
      (MeasurableSet.iUnion fun i => (p.isOpen i).measurableSet)
      (h.intPsi.mono_set sdiff_subset) (h.intPsi.mono_set hu)]
    rw [integral_iUnion_fintype (fun i => (p.isOpen i).measurableSet)
      p.pairwise (fun i => h.intPsi.mono_set (p.inside i))]
    rfl
  have hF : (∫ x in p.domain, p.ρ x * p.F x) =
      (∫ x in p.domain, p.ρ x * p.ψ x) - (∫ x in p.domain, p.ρ x * Real.cos x) := by
    simp only [F, mul_sub]
    exact integral_sub h.intPsi h.intCos
  have hK (i : Fin N) : p.pieceIntegral i = (∫ x in p.pieces i, p.ρ x * p.ψ x) +
      (∫ x in p.pieces i, p.ρ x * (p.F x - p.H i x)) := by
    rw [← integral_add (h.intPsi.mono_set (p.inside i)) (h.intCorrection i)]
    unfold pieceIntegral
    congr 1
    funext x
    unfold K
    ring
  have e := h.balance
  rw [h.mean, hF, hpart, h.coeff] at e
  simp_rw [hK]
  rw [Finset.sum_add_distrib]
  rw [mul_sub,
    show Real.pi * (n : ℝ) * (2 / Real.exp 1) = 2 * Real.pi * (n : ℝ) / Real.exp 1 by ring, e]
  ring

lemma outside_nonneg (c : p.Comparison) : 0 ≤ p.outside :=
  setIntegral_nonneg p.remainder_measurable c.outside

lemma pieceIntegral_nonneg (c : p.Comparison) (i : Fin N) : 0 ≤ p.pieceIntegral i :=
  setIntegral_nonneg (p.isOpen i).measurableSet fun x hx =>
    mul_nonneg (c.density i x hx).le (c.lower i x hx)

/-- The coefficient bound follows already from the weak comparison. -/
theorem bound (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison) :
    M ≤ 2 / Real.exp 1 := by
  have hp : 0 < Real.pi * (n : ℝ) := by positivity
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ hp
  rw [p.deficit h]
  exact add_nonneg (p.outside_nonneg c) (Finset.sum_nonneg fun i _ => p.pieceIntegral_nonneg c i)

/-- Each patch is a positive-measure subset of the interior of a different
model interval in one period. It can be shortened to avoid a period cut
or the finitely many endpoints. The last field only uses the consequence
of strictness in (B) for pieces which meet two different patches. -/
structure ModelPatches (n : ℕ) where
  patch : Fin n → Set ℝ
  positive : ∀ j, 0 < volume (patch j)
  inside : ∀ j, patch j ⊆ p.domain
  weight : ∀ j, ∀ x ∈ patch j, 0 < p.ρ x * p.ψ x
  continuous : ∀ i, ContinuousOn (p.K i) (p.pieces i)
  strict : ∀ (i : Fin N) (j k : Fin n), j ≠ k →
    (p.pieces i ∩ patch j).Nonempty → (p.pieces i ∩ patch k).Nonempty →
    ∃ x ∈ p.pieces i, 0 < p.K i x

lemma pieceIntegral_pos (h : p.Moments n M) (c : p.Comparison) (i : Fin N)
    (hc : ContinuousOn (p.K i) (p.pieces i))
    (hex : ∃ x ∈ p.pieces i, 0 < p.K i x) : 0 < p.pieceIntegral i := by
  have hnonneg : 0 ≤ᵐ[volume.restrict (p.pieces i)] (fun x => p.ρ x * p.K i x) :=
    (ae_restrict_mem (p.isOpen i).measurableSet).mono fun x hx =>
      mul_nonneg (c.density i x hx).le (c.lower i x hx)
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (p.intPiece h i)).mpr
  have ho := hc.isOpen_inter_preimage (p.isOpen i) (isOpen_Ioi (a := (0 : ℝ)))
  obtain ⟨x, hx, hx'⟩ := hex
  apply lt_of_lt_of_le (ho.measure_pos volume ⟨x, hx, hx'⟩)
  exact measure_mono fun y hy =>
    ⟨(mul_pos (c.density i y hy.1) (show 0 < p.K i y from hy.2)).ne', hy.1⟩

/-- When the bound is reached, the remainder cannot contain an entire
positive patch. This does not rely on continuity of ρ at any endpoint. -/
lemma meets_patch (h : p.Moments n M) (c : p.Comparison)
    (m : p.ModelPatches n) (hz : p.outside = 0) (j : Fin n) :
    ∃ i : Fin N, (p.pieces i ∩ m.patch j).Nonempty := by
  by_contra hmiss
  have hnonneg : 0 ≤ᵐ[volume.restrict p.remainder] (fun x => p.ρ x * p.ψ x) :=
    (ae_restrict_mem p.remainder_measurable).mono c.outside
  have hi : IntegrableOn (fun x => p.ρ x * p.ψ x) p.remainder :=
    h.intPsi.mono_set sdiff_subset
  apply (lt_irrefl (0 : ℝ))
  apply lt_of_lt_of_eq _ hz
  apply (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hi).mpr
  apply lt_of_lt_of_le (m.positive j)
  apply measure_mono
  intro x hx
  refine ⟨(m.weight j x hx).ne', m.inside j hx, ?_⟩
  intro hmem
  obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
  exact hmiss ⟨i, x, hi, hx⟩

/-- At equality each gap in the comparison vanishes *pointwise* on its
open piece. Only the comparison function needs to be continuous there. -/
theorem tight (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison)
    (hc : ∀ i, ContinuousOn (p.K i) (p.pieces i)) (hM : 2 / Real.exp 1 ≤ M) :
    p.outside = 0 ∧ ∀ i, ∀ x ∈ p.pieces i, p.K i x = 0 := by
  have he := p.deficit h
  rw [le_antisymm (p.bound hn h c) hM, sub_self, mul_zero] at he
  have ha := p.outside_nonneg c
  have hpiece (i : Fin N) (_ : i ∈ Finset.univ) := p.pieceIntegral_nonneg c i
  have hs := Finset.sum_nonneg hpiece
  have hz : ∑ i, p.pieceIntegral i = 0 := by linarith
  refine ⟨by linarith, fun i x hx => ?_⟩
  by_contra hne
  have hp := p.pieceIntegral_pos h c i (hc i) ⟨x, hx, (c.lower i x hx).lt_of_ne (Ne.symm hne)⟩
  exact hp.ne' ((Finset.sum_eq_zero_iff_of_nonneg hpiece).mp hz i (Finset.mem_univ i))

/-- The selected extremizer has at least n pieces. In the application N
is the minimum atom count among maximizers and is at most n. -/
theorem full_degree (hn : 1 ≤ n) (h : p.Moments n M) (c : p.Comparison)
    (m : p.ModelPatches n) (hM : 2 / Real.exp 1 ≤ M) : n ≤ N := by
  obtain ⟨hz, he⟩ := p.tight hn h c m.continuous hM
  choose f hf using p.meets_patch h c m hz
  have hinj : Function.Injective f := by
    intro j k hjk
    by_contra hj
    obtain ⟨x, hx, hp⟩ := m.strict (f j) j k hj (hf j) (hjk.symm ▸ hf k)
    exact hp.ne' (he _ x hx)
  simpa using Fintype.card_le_of_injective f hinj

end Period
end Krzyz

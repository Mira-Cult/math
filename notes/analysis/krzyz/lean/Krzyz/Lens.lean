module

public import Krzyz.Traces
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The compact lens over a single pole

The upper boundary is parametrized by x + i w(x) and the lower
boundary by its conjugate. Their common image is a real segment.
The sign of the imaginary part inside the lens identifies the real
fibers and selects the lower arc for approach from the upper side.
-/

open Set Filter Topology Complex ComplexConjugate

@[expose] public section
noncomputable section
namespace Krzyz.Phase

/-- The closed region between two conjugate graphs. -/
def lens (w : ℝ → ℝ) (l r : ℝ) : Set ℂ :=
  {z | z.re ∈ Icc l r ∧ |z.im| ≤ w z.re}

theorem isCompact_lens {w : ℝ → ℝ} (hw : Continuous w) (l r : ℝ) :
    IsCompact (lens w l r) := by
  have hc : IsClosed (lens w l r) :=
    (isClosed_Icc.preimage continuous_re).inter
      (isClosed_le continuous_im.abs (hw.comp continuous_re))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := l) (b := r)).bddAbove_image hw.continuousOn
  let F (p : ℝ × ℝ) : ℂ := p.1 + p.2 * I
  have hF : Continuous F := by unfold F; fun_prop
  have hk : IsCompact (Icc l r ×ˢ Icc (-M) M) := isCompact_Icc.prod isCompact_Icc
  apply (hk.image hF).of_isClosed_subset hc
  intro z hz
  have hi : |z.im| ≤ M := hz.2.trans (hM ⟨z.re, hz.1, rfl⟩)
  exact ⟨(z.re, z.im), ⟨hz.1, abs_le.mp hi⟩, re_add_im z⟩

variable {n N : ℕ} {f : ℂ → ℂ}

/-- Real interval and boundary data for the slit inverse at node j. -/
structure LensData (a : Atoms N f) (n : ℕ) (j : Fin N) (w χ : ℝ → ℝ)
    (l u r : ℝ) : Prop where
  degree : 1 ≤ n
  pole : a.node j * lift n u = 1
  left : l < u
  right : u < r
  continuous : Continuous w
  zeroLeft : w l = 0
  zeroRight : w r = 0
  positive : ∀ x ∈ Ioo l r, 0 < w x
  regular : ∀ x ∈ Icc l r, x ≠ u → RegularAt a n x
  slopePos : ∀ x ∈ Ioo l r, x ≠ u → 0 < (slope a n (lift n x)).re
  below : ∀ z : ℂ, 0 < z.im → ((Q a n z).im < 0 ↔ z.im < w z.re)
  increasing : StrictMono χ
  arc : ∀ x : ℝ, Q a n (x + w x * I) = χ x
  roots : ∀ z, slope a n z = 0 → ‖z‖ = 1

namespace LensData

variable {a : Atoms N f} {j : Fin N} {w χ : ℝ → ℝ} {l u r : ℝ}
    (h : LensData a n j w χ l u r)

include h

lemma real_mem {x : ℝ} (hx : x ∈ Icc l r) : (x : ℂ) ∈ lens w l r := by
  refine ⟨hx, ?_⟩
  rw [ofReal_im, abs_zero, ofReal_re]
  rcases hx.1.eq_or_lt with he | hl
  · rw [← he, h.zeroLeft]
  rcases hx.2.eq_or_lt with he | hr
  · rw [he, h.zeroRight]
  exact (h.positive x ⟨hl, hr⟩).le

lemma open_of_positive {x : ℝ} (hx : x ∈ Icc l r) (hp : 0 < w x) : x ∈ Ioo l r := by
  refine ⟨hx.1.lt_of_ne ?_, hx.2.lt_of_ne ?_⟩
  · intro he
    exact hp.ne (by rw [← he, h.zeroLeft])
  · intro he
    exact hp.ne (by rw [he, h.zeroRight])

/-- On the real axis the only pole in the interval is u. All nonreal
points are regular by the norm of the lift. -/
theorem onePole : OnePole a n j (u : ℂ) (lens w l r) where
  degree := h.degree
  compact := isCompact_lens h.continuous l r
  inside := h.real_mem ⟨h.left.le, h.right.le⟩
  pole := h.pole
  regular := by
    intro z hz hne
    by_cases hi : z.im = 0
    · have he : z = (z.re : ℂ) := Complex.ext rfl hi
      have hx : z.re ≠ u := fun e => hne (he.trans (congrArg ofReal e))
      rw [he]
      exact h.regular z.re hz.1 hx
    exact regular_nonreal a h.degree hi

lemma lower {z : ℂ} (hz : z.im < 0) :
    0 < (Q a n z).im ↔ |z.im| < w z.re := by
  have hi : 0 < (conj z).im := by rw [conj_im]; exact neg_pos.mpr hz
  simpa only [conj_Q, conj_re, conj_im, neg_lt_zero, abs_of_neg hz] using h.below _ hi

/-- Both conjugate graphs have the same image. -/
lemma boundary {z : ℂ} (hz : |z.im| = w z.re) : Q a n z = χ z.re := by
  have top (y : ℂ) (hy : y.im = w y.re) : Q a n y = χ y.re := by
    have he := h.arc y.re
    rwa [← hy, re_add_im] at he
  by_cases hi : 0 ≤ z.im
  · rw [abs_of_nonneg hi] at hz
    exact top z hz
  rw [abs_of_neg (lt_of_not_ge hi)] at hz
  have he := top (conj z) (by rw [conj_im, conj_re]; exact hz)
  rw [conj_Q, conj_re] at he
  simpa using congrArg (conj : ℂ → ℂ) he

/-- A nonreal point mapping to a real value is on a boundary arc,
strictly between the endpoints. -/
lemma real_fiber {z : ℂ} (hz : z ∈ lens w l r) (hi : z.im ≠ 0)
    (hr : (Q a n z).im = 0) : (Q a n z).re ∈ Ioo (χ l) (χ r) := by
  have he : |z.im| = w z.re := by
    apply hz.2.eq_of_not_lt
    intro ht
    rcases lt_or_gt_of_ne hi with hn | hp
    · exact hr.symm.not_lt ((h.lower hn).mpr ht)
    · rw [abs_of_pos hp] at ht
      exact hr.not_lt ((h.below z hp).mpr ht)
  have hx := h.open_of_positive hz.1 ((abs_pos.mpr hi).trans_le hz.2)
  rw [h.boundary he, ofReal_re]
  exact ⟨h.increasing hx.1, h.increasing hx.2⟩

lemma strict_height {z : ℂ} (hz : z ∈ lens w l r)
    (ht : Q a n z ∈ Slit.target (χ l) (χ r)) : |z.im| < w z.re := by
  apply hz.2.lt_of_ne
  intro he
  rw [h.boundary he, Slit.mem_target, ofReal_im, ofReal_re] at ht
  exact ht.elim (fun e => e rfl) (fun hv => hv.elim
    (h.increasing.monotone hz.1.1).not_gt (h.increasing.monotone hz.1.2).not_gt)

lemma interior_of_target {z : ℂ} (hz : z ∈ lens w l r)
    (ht : Q a n z ∈ Slit.target (χ l) (χ r)) : z ∈ interior (lens w l r) := by
  have hh := h.strict_height hz ht
  have hx := h.open_of_positive hz.1 ((abs_nonneg _).trans_lt hh)
  refine mem_interior.mpr ⟨(re ⁻¹' Ioo l r) ∩ {y : ℂ | |y.im| < w y.re},
    ?_, (isOpen_Ioo.preimage continuous_re).inter
      (isOpen_lt continuous_im.abs (h.continuous.comp continuous_re)), hx, hh⟩
  exact fun _ hy => ⟨Ioo_subset_Icc_self hy.1, hy.2.le⟩

/-- The real slope and the root location together give regular fibers
off the slit. The nonreal derivative case is in OnePole.regular_of_roots. -/
lemma quotient_regular :
    h.onePole.quotient.Regular (Slit.target (χ l) (χ r)) := by
  apply h.onePole.regular_of_roots _ h.roots
    (fun _ hz _ ht => h.interior_of_target hz ht)
  intro z hz hne ht him
  have he : z = (z.re : ℂ) := Complex.ext rfl him
  have hu : z.re ≠ u := fun e => hne (he.trans (congrArg ofReal e))
  have hx := h.open_of_positive hz.1 ((abs_nonneg _).trans_lt (h.strict_height hz ht))
  rw [he, (hasDerivAt_Q a h.degree (h.regular z.re hz.1 hu)).deriv]
  refine div_ne_zero (neg_ne_zero.mpr ?_) (by exact_mod_cast Nat.ne_of_gt h.degree)
  intro hs
  have hh := h.slopePos z.re hx hu
  rw [hs, zero_re] at hh
  exact lt_irrefl _ hh

/-- A real interval not containing the pole, with slope positive
on the interior, gives a decreasing piece of the phase. -/
lemma down {S : Set ℝ} (hc : Convex ℝ S) (hs : S ⊆ Icc l r) (hu : u ∉ S) :
    StrictAntiOn (fun x : ℝ => (h.onePole.quotient.Q x).re) S := by
  have hd (x : ℝ) (hx : x ∈ S) :
      HasDerivAt h.onePole.quotient.Q (-(slope a n (lift n x)) / n) x := by
    have hxu : x ≠ u := fun he => hu (he ▸ hx)
    exact (hasDerivAt_Q a h.degree (h.regular x (hs hx) hxu)).congr_of_eventuallyEq
      (h.onePole.germ (ofReal_injective.ne hxu))
  apply strictAntiOn_of_deriv_neg hc
    (fun x hx => (hd x hx).real_of_complex.continuousAt.continuousWithinAt)
  intro x hx
  have hxo := interior_mono hs hx
  rw [interior_Icc] at hxo
  have hxs := interior_subset hx
  have hp := h.slopePos x hxo (fun he => hu (he ▸ hxs))
  rw [(hd x hxs).real_of_complex.deriv, ← ofReal_natCast, div_ofReal_re, neg_re]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr hp) (by exact_mod_cast Nat.zero_lt_of_lt h.degree)

lemma at_endpoint {x : ℝ} (hx : x ≠ u) (hw : w x = 0) :
    h.onePole.quotient.Q x = χ x := by
  rw [h.onePole.value (ofReal_injective.ne hx)]
  simpa [hw] using h.arc x

/-- All hypotheses of slit continuation for this single lens. -/
theorem geometry : Slit.Geometry h.onePole.quotient l u r (χ l) (χ r) where
  left := h.left
  right := h.right
  order := h.increasing (h.left.trans h.right)
  atLeft := h.at_endpoint h.left.ne h.zeroLeft
  atRight := h.at_endpoint h.right.ne' h.zeroRight
  pole := sub_self _
  trace := by
    intro x hx hne
    refine ⟨h.real_mem hx, sub_ne_zero.mpr (ofReal_injective.ne hne), ?_⟩
    apply conj_eq_iff_im.mp
    rw [← h.onePole.reflection, conj_ofReal]
  realFiber := by
    intro z hz hd hi ho
    have hzu : z ≠ (u : ℂ) := sub_ne_zero.mp hd
    rw [h.onePole.value hzu] at hi ho
    have he : z.im = 0 := by
      by_contra hne
      exact ho (h.real_fiber hz hne hi)
    exact ⟨z.re, hz.1, Complex.ext rfl he⟩
  downLeft := h.down (convex_Ico l u)
    (fun _ hx => ⟨hx.1, (hx.2.trans h.right).le⟩) (fun hx => lt_irrefl _ hx.2)
  downRight := h.down (convex_Ioc u r)
    (fun _ hx => ⟨(h.left.trans hx.1).le, hx.2⟩) (fun hx => lt_irrefl _ hx.1)
  regular := h.quotient_regular

/-- The local side condition used by OnePole.traces. -/
theorem side {x : ℝ} (hx : x ∈ Ioo l r) :
    ∀ᶠ y in 𝓝 (conj ((x : ℂ) + w x * I)), 0 < (Q a n y).im → y ∈ lens w l r := by
  have ho : IsOpen ((re ⁻¹' Ioo l r) ∩ (im ⁻¹' Iio 0)) :=
    (isOpen_Ioo.preimage continuous_re).inter (isOpen_Iio.preimage continuous_im)
  have he : conj ((x : ℂ) + w x * I) ∈ (re ⁻¹' Ioo l r) ∩ (im ⁻¹' Iio 0) := by
    simpa using And.intro hx (h.positive x hx)
  filter_upwards [ho.mem_nhds he] with y hy
  exact fun hp => ⟨Ioo_subset_Icc_self hy.1, ((h.lower hy.2).mp hp).le⟩

end LensData
end Krzyz.Phase

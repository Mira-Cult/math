module

public import Krzyz.Slit
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Values of the slit inverse on the two parts of the real axis

Off the slit, uniqueness transfers reflection symmetry to the branch
and its derivative. Over the open slit, a local sign condition selects
the inverse from the lower arc when approaching from above.
-/

open Filter Topology Set ComplexConjugate
@[expose] public section
noncomputable section
namespace Krzyz.Slit

variable {p : QuotientOn} {l r : ℝ} {X : ℂ → ℂ}

/-- The root property produced by Geometry.branch. -/
def IsInverse (p : QuotientOn) (X : ℂ → ℂ) (l r : ℝ) : Prop :=
  ∀ q ∈ target l r, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q)

theorem real_outside (h : IsInverse p X l r)
    (hr : ∀ q z, p.Solves q z → p.Solves (conj q) (conj z))
    {t : ℝ} (ht : (t : ℂ) ∈ target l r) :
    (X t).im = 0 ∧ (deriv X t).im = 0 := by
  have he {w : ℂ} (hw : w ∈ target l r) : (conj ∘ X ∘ conj) w = X w := by
    have hc : conj w ∈ target l r := by simpa [mem_target] using hw
    exact (h w hw).2 _ (by simpa using hr _ _ (h _ hc).1)
  have heq : (conj ∘ X ∘ conj) =ᶠ[𝓝 (t : ℂ)] X :=
    eventuallyEq_of_mem ((isOpen l r).mem_nhds ht) fun _ hb => he hb
  constructor
  · simpa [Complex.conj_eq_iff_im] using he ht
  · have hd := heq.deriv_eq
    rw [deriv_conj_conj] at hd
    simpa [Complex.conj_eq_iff_im] using hd

def upper : Set ℂ := {w | 0 < w.im}

lemma upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im

/-- At a simple preimage z on the lower boundary arc, points sufficiently
close to z with Im Q positive lie inside the region and away from the pole.
The inverse on the upper side of the slit is therefore this local branch. -/
theorem upper_value (h : IsInverse p X l r) {z : ℂ}
    (ha : AnalyticAt ℂ p.Q z) (hn : deriv p.Q z ≠ 0)
    (hside : ∀ᶠ y in 𝓝 z, 0 < (p.Q y).im → y ∈ p.K ∧ p.D y ≠ 0) :
    Tendsto X (𝓝[upper] (p.Q z)) (𝓝 z) ∧
    Tendsto (deriv X) (𝓝[upper] (p.Q z)) (𝓝 (deriv p.Q z)⁻¹) := by
  let g := ha.hasStrictDerivAt.localInverse p.Q (deriv p.Q z) z hn
  have hg : AnalyticAt ℂ g (p.Q z) := ha.analyticAt_localInverse hn
  have hval : g (p.Q z) = z := ha.hasStrictDerivAt.eventually_left_inverse hn |>.self_of_nhds
  have hder : deriv g (p.Q z) = (deriv p.Q z)⁻¹ :=
    (ha.hasStrictDerivAt.to_localInverse hn).hasDerivAt.deriv
  have ht : Tendsto g (𝓝 (p.Q z)) (𝓝 z) := by
    simpa only [hval] using hg.continuousAt.tendsto
  have he : ∀ᶠ w in 𝓝 (p.Q z), w ∈ upper → g w = X w := by
    filter_upwards [ht.eventually hside, ha.hasStrictDerivAt.eventually_right_inverse hn]
      with w hw hr
    intro hu
    have eq : p.Q (g w) = w := hr
    have hpos : 0 < (p.Q (g w)).im := by rw [eq]; exact hu
    obtain ⟨hk, hD⟩ := hw hpos
    exact (h w (mem_target.mpr (Or.inl (ne_of_gt hu)))).2 _
      ⟨hk, (div_eq_iff hD).mp eq⟩
  have heq : ∀ᶠ w in 𝓝[upper] (p.Q z), g =ᶠ[𝓝 w] X := by
    filter_upwards [self_mem_nhdsWithin, he.eventually_nhds.filter_mono nhdsWithin_le_nhds]
      with w hw hnear
    filter_upwards [hnear, upper_open.mem_nhds hw] with v hv hv'
    exact hv hv'
  have hd := hg.deriv.continuousAt.tendsto
  rw [hder] at hd
  exact ⟨(ht.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.eq_of_nhds),
    (hd.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun _ h => h.deriv_eq)⟩

/-- Equation (2) on the open slit. Y is the continuation of the primary
inverse through t. Here X denotes the separate branch on the slit plane. -/
theorem conjugate_trace (h : IsInverse p X l r) {t : ℝ} {Y : ℂ → ℂ}
    (hsym : ∀ w, p.Q (conj w) = conj (p.Q w))
    (hY : DifferentiableAt ℂ Y t) (hi : p.Q ∘ Y =ᶠ[𝓝 (t : ℂ)] id)
    (ha : AnalyticAt ℂ p.Q (conj (Y t)))
    (hside : ∀ᶠ y in 𝓝 (conj (Y t)), 0 < (p.Q y).im → y ∈ p.K ∧ p.D y ≠ 0) :
    Tendsto X (𝓝[upper] (t : ℂ)) (𝓝 (conj (Y t))) ∧
    Tendsto (deriv X) (𝓝[upper] (t : ℂ)) (𝓝 (conj (deriv Y t))) := by
  let G := conj ∘ Y ∘ conj
  have hg : HasDerivAt G (conj (deriv Y t)) (t : ℂ) := by
    simpa only [Complex.conj_ofReal] using hY.hasDerivAt.conj_conj
  have he : G t = conj (Y t) := by simp [G]
  have hc : Tendsto (conj : ℂ → ℂ) (𝓝 (t : ℂ)) (𝓝 (t : ℂ)) := by
    simpa using (continuous_star.continuousAt (x := (t : ℂ))).tendsto
  have hlocal : id =ᶠ[𝓝 (t : ℂ)] p.Q ∘ G := by
    filter_upwards [hc.eventually hi] with z hz
    change z = p.Q (conj (Y (conj z)))
    rw [hsym, show p.Q (Y (conj z)) = conj z from hz, starRingEnd_self_apply]
  have hq : p.Q (conj (Y t)) = (t : ℂ) := he ▸ hlocal.eq_of_nhds.symm
  have ha' : AnalyticAt ℂ p.Q (G t) := by rw [he]; exact ha
  have hd := ((ha'.differentiableAt.hasDerivAt.comp _ hg).congr_of_eventuallyEq
    hlocal).unique (hasDerivAt_id _)
  rw [he] at hd
  have hn := left_ne_zero_of_mul (hd.trans_ne one_ne_zero)
  have hc' := upper_value h ha hn hside
  rwa [hq, inv_eq_of_mul_eq_one_right hd] at hc'

end Krzyz.Slit

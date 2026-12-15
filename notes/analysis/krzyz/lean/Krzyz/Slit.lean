module

public import Krzyz.Pole
public import Mathlib.Analysis.Convex.PathConnected

/-!
# A single pole over the complement of a real segment

Use the two decreasing real arcs to locate a fiber with just one point.
Compact continuation then provides the holomorphic branch on the entire
slit plane. The geometric assumptions are isolated in Geometry.
-/

open Set Filter Topology Bornology Asymptotics
@[expose] public section
noncomputable section
namespace Krzyz.Slit

def bypass (U : Set ℝ) : Set ℂ := {z | z.im ≠ 0 ∨ z.re ∈ U}

private lemma bypass_connected {U : Set ℝ} (hc : Convex ℝ U) (hu : U.Nonempty) :
    IsPreconnected (bypass U) := by
  obtain ⟨x, hx⟩ := hu
  have hstar : StarConvex ℝ (x : ℂ) (bypass U) := by
    intro y hy a b ha hb hab
    by_cases hb0 : b = 0
    · have ha1 : a = 1 := by linarith
      simpa [ha1, hb0, bypass] using hx
    rcases hy with hy|hy
    · left
      simp [hb0, hy]
    · right
      simpa only [Complex.add_re, Complex.smul_re, Complex.ofReal_re] using hc hx hy ha hb hab
  exact (hstar.isPathConnected (Or.inr hx)).isConnected.isPreconnected

/-- All nonreal points and the real points outside [l,r]. -/
def target (l r : ℝ) : Set ℂ := bypass (Iio l) ∪ bypass (Ioi r)

lemma mem_target {z : ℂ} {l r : ℝ} :
    z ∈ target l r ↔ z.im ≠ 0 ∨ z.re < l ∨ r < z.re := by
  simp only [target, bypass, mem_union, mem_ofPred, mem_Iio, mem_Ioi]
  tauto

lemma connected (l r : ℝ) : IsPreconnected (target l r) := by
  apply IsPreconnected.union' _ (bypass_connected (convex_Iio l) nonempty_Iio)
    (bypass_connected (convex_Ioi r) nonempty_Ioi)
  exact ⟨Complex.I, Or.inl (by simp), Or.inl (by simp)⟩

lemma isOpen (l r : ℝ) : IsOpen (target l r) := by
  have h := isOpen_ne_fun Complex.continuous_im (continuous_const (y := (0 : ℝ)))
  exact (h.union (isOpen_lt Complex.continuous_re continuous_const)).union
    (h.union (isOpen_lt continuous_const Complex.continuous_re))

/-- Here [a,b] is the real trace of the compact region, u the pole,
and [l,r] the slit. The real-fiber hypothesis says a nonreal point of
the compact set can only map to the real line in the *open* slit.
Regularity excludes critical points and boundary fibers off the slit. -/
structure Geometry (p : QuotientOn) (a u b l r : ℝ) : Prop where
  left : a < u
  right : u < b
  order : l < r
  atLeft : p.Q a = (l : ℂ)
  atRight : p.Q b = (r : ℂ)
  pole : p.D u = 0
  trace : ∀ x ∈ Icc a b, x ≠ u → (x : ℂ) ∈ p.K ∧ p.D x ≠ 0 ∧ (p.Q x).im = 0
  realFiber : ∀ z ∈ p.K, p.D z ≠ 0 → (p.Q z).im = 0 → (p.Q z).re ∉ Ioo l r →
    ∃ x ∈ Icc a b, z = (x : ℂ)
  downLeft : StrictAntiOn (fun x : ℝ => (p.Q x).re) (Ico a u)
  downRight : StrictAntiOn (fun x : ℝ => (p.Q x).re) (Ioc u b)
  regular : p.Regular (target l r)

namespace Geometry
variable {p : QuotientOn} {a u b l r : ℝ} (g : Geometry p a u b l r)

include g

lemma real_unique {q z w : ℂ} (hi : q.im = 0) (hout : q.re ∉ Ioo l r)
    (hz : p.Solves q z) (hw : p.Solves q w) : z = w := by
  have locate {t : ℂ} (ht : p.Solves q t) :
      ∃ x : ℝ, t = (x : ℂ) ∧ ((x ∈ Ico a u ∧ q.re ≤ l) ∨ (x ∈ Ioc u b ∧ r ≤ q.re)) := by
    have hv := p.value ht
    obtain ⟨x, hx, rfl⟩ := g.realFiber t ht.1 (p.den_ne ht)
      (by rwa [hv]) (by rwa [hv])
    refine ⟨x, rfl, ?_⟩
    have hne : x ≠ u := fun he => p.den_ne ht (he.symm ▸ g.pole)
    rcases lt_or_gt_of_ne hne with h|h
    · have hm := g.downLeft.antitoneOn ⟨le_rfl, g.left⟩ ⟨hx.1, h⟩ hx.1
      exact Or.inl ⟨⟨hx.1, h⟩, by simpa only [hv, g.atLeft, Complex.ofReal_re] using hm⟩
    · have hm := g.downRight.antitoneOn ⟨h, hx.2⟩ ⟨g.right, le_rfl⟩ hx.2
      exact Or.inr ⟨⟨h, hx.2⟩, by simpa only [hv, g.atRight, Complex.ofReal_re] using hm⟩
  obtain ⟨x, rfl, hx⟩ := locate hz
  obtain ⟨y, rfl, hy⟩ := locate hw
  have he := congrArg Complex.re ((p.value hz).trans (p.value hw).symm)
  apply congrArg Complex.ofReal
  rcases hx with ⟨hx, hx'⟩|⟨hx, hx'⟩ <;> rcases hy with ⟨hy, hy'⟩|⟨hy, hy'⟩
  · exact g.downLeft.injOn hx hy he
  · linarith [g.order]
  · linarith [g.order]
  · exact g.downRight.injOn hx hy he

lemma seed : ∃ q ∈ target l r, ∃! z, p.Solves q z := by
  obtain ⟨x, hax, hxu⟩ := exists_between g.left
  obtain ⟨hx, hd, hi⟩ := g.trace x ⟨hax.le, (hxu.trans g.right).le⟩ hxu.ne
  have hm := g.downLeft ⟨le_rfl, g.left⟩ ⟨hax.le, hxu⟩ hax
  have hl : (p.Q x).re < l := by simpa only [g.atLeft, Complex.ofReal_re] using hm
  have hs : p.Solves (p.Q x) x := ⟨hx, (div_mul_cancel₀ _ hd).symm⟩
  exact ⟨p.Q x, mem_target.mpr (Or.inr (Or.inl hl)), x, hs,
    fun _ h => g.real_unique hi (fun hc => hl.not_ge hc.1.le) h hs⟩

theorem branch : ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X (target l r) ∧
    ∀ q ∈ target l r, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q) :=
  p.branch g.regular (connected l r) (isOpen l r) g.seed

lemma endpoint {x : ℝ} (hx : x ∈ ({a,b} : Set ℝ)) :
    (p.Q x ∉ target l r) ∧ ∀ z, p.Solves (p.Q x) z → z = (x : ℂ) := by
  have hb : x ∈ Icc a b ∧ x ≠ u ∧ ((p.Q x).re = l ∨ (p.Q x).re = r) := by
    have hab := g.left.trans g.right
    rcases hx with rfl|hx
    · exact ⟨⟨le_rfl, hab.le⟩, g.left.ne, Or.inl (by rw [g.atLeft, Complex.ofReal_re])⟩
    · obtain rfl : x = b := hx
      exact ⟨⟨hab.le, le_rfl⟩, g.right.ne', Or.inr (by rw [g.atRight, Complex.ofReal_re])⟩
  obtain ⟨hk, hd, him⟩ := g.trace x hb.1 hb.2.1
  have ho : (p.Q x).re ∉ Ioo l r := by
    intro h
    exact hb.2.2.elim (fun he => h.1.ne' he) (fun he => h.2.ne he)
  constructor
  · rw [mem_target]
    simp only [him, ne_eq, not_true_eq_false, false_or, not_or, not_lt]
    rcases hb.2.2 with h|h <;> rw [h] <;> constructor <;> linarith [g.order]
  · exact fun _ hz => g.real_unique him ho hz ⟨hk, (div_mul_cancel₀ _ hd).symm⟩

omit g in
lemma outside_compact (l r : ℝ) : ∀ᶠ q in cobounded ℂ, q ∈ target l r := by
  filter_upwards [tendsto_norm_cobounded_atTop.eventually
    (eventually_gt_atTop (|l| + |r|))] with q hq
  rw [mem_target]
  by_contra! hn
  have h := Complex.norm_le_abs_re_add_abs_im q
  rw [hn.1, abs_zero, add_zero] at h
  have hb : |q.re| ≤ |l| + |r| := by
    rw [abs_le]
    constructor <;> linarith [hn.2.1, hn.2.2, le_abs_self r, neg_le_abs l, abs_nonneg l,
      abs_nonneg r]
  exact hq.not_ge (h.trans hb)

omit g in
def Contact (p : QuotientOn) (x : ℝ) : Prop :=
  AnalyticAt ℂ p.Q x ∧ deriv p.Q x = 0 ∧
    (iteratedDeriv 2 p.Q x ≠ 0 ∨ iteratedDeriv 3 p.Q x ≠ 0)

/-- Local estimates along every approach to an endpoint in the slit plane. -/
theorem bounds {X : ℂ → ℂ} (ha : AnalyticOnNhd ℂ X (target l r))
    (hs : ∀ q ∈ target l r, p.Solves q (X q))
    {x : ℝ} (hx : x ∈ ({a,b} : Set ℝ)) (hc : Contact p x) :
    (fun q => X q - x) =O[𝓝[target l r] (p.Q x)]
      (fun q => ‖q - p.Q x‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[𝓝[target l r] (p.Q x)] (fun q => ‖q - p.Q x‖ ^ ((-2 : ℝ) / 3)) := by
  have hsub : target l r ⊆ {p.Q x}ᶜ := fun q hq (he : q = p.Q x) =>
    (g.endpoint hx).1 (he ▸ hq)
  have ht : Tendsto id (𝓝[target l r] (p.Q x)) (𝓝[≠] (p.Q x)) :=
    tendsto_id.mono_right (nhdsWithin_mono _ hsub)
  exact p.estimates (isOpen l r) ha hs ht self_mem_nhdsWithin
    (g.endpoint hx).2 hc.1 hc.2.1 hc.2.2

omit g in
/-- The far-field estimate for the whole branch, with no radial restriction. -/
theorem far_field {X : ℂ → ℂ} (ha : AnalyticOnNhd ℂ X (target l r))
    (hs : ∀ q ∈ target l r, p.Solves q (X q))
    (hu : (u : ℂ) ∈ p.K) (hd : ∀ z, p.D z = z - u) (hf : AnalyticAt ℂ p.F u) :
    Tendsto X (cobounded ℂ) (𝓝 (u : ℂ)) ∧
      deriv X =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have he := (outside_compact l r).mono hs
  refine ⟨p.tends_to_pole hd he, p.derivative_decay hu hd hf he ?_⟩
  filter_upwards [outside_compact l r] with q hq
  refine ⟨(ha _ hq).differentiableAt, ?_⟩
  filter_upwards [(isOpen _ _).mem_nhds hq] with w hw
  exact p.value (hs _ hw)

end Geometry
end Krzyz.Slit

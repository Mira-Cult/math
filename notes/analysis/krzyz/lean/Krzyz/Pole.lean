module

public import Krzyz.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# The inverse at infinity

When D(z) = z − u, the branch approaching the single pole satisfies
q² X'(q) → −F(u). This is stronger than the decay needed for the
distant translates in §3.
-/

open Filter Topology Set Bornology Asymptotics
@[expose] public section
noncomputable section
namespace Krzyz.QuotientOn

variable (p : QuotientOn) {X : ℂ → ℂ} {u : ℂ}

def reciprocal : QuotientOn where
  K := p.K
  compact := p.compact
  F := p.D
  D := p.F
  num := p.den
  den := p.num
  coprime := fun z hz hF hD => p.coprime z hz hD hF

lemma reciprocal_value (z : ℂ) : p.reciprocal.Q z = (p.Q z)⁻¹ := by
  simp [Q, reciprocal]

theorem tends_to_pole (hd : ∀ z, p.D z = z - u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q)) :
    Tendsto X (cobounded ℂ) (𝓝 u) := by
  have he {z : ℂ} (hz : p.reciprocal.Solves 0 z) : z = u := by
    have he' : p.D z = 0 * p.F z := hz.2
    rwa [hd, zero_mul, sub_eq_zero] at he'
  apply tendsto_def.mpr
  intro S hS
  have hu := p.reciprocal.confine (q := 0) (U := interior S) isOpen_interior
    (fun z hz => show z ∈ interior S from (he hz).symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  filter_upwards [tendsto_inv₀_cobounded.eventually hu, hs, eventually_ne_cobounded (0 : ℂ)]
    with q hq hsol hn
  have hx : p.reciprocal.Solves q⁻¹ (X q) := by
    refine ⟨hsol.1, ?_⟩
    change p.D (X q) = q⁻¹ * p.F (X q)
    rw [hsol.2, inv_mul_cancel_left₀ hn]
  exact (show interior S ⊆ S from interior_subset) (hq _ hx)

theorem scaled_derivative (hu : u ∈ p.K) (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q))
    (ha : ∀ᶠ q in cobounded ℂ,
      DifferentiableAt ℂ X q ∧ p.Q ∘ X =ᶠ[𝓝 q] id) :
    Tendsto (fun q => q ^ 2 * deriv X q) (cobounded ℂ) (𝓝 (-p.F u)) := by
  have hn := p.coprime u hu (by rw [hd, sub_self])
  have hx := p.tends_to_pole hd hs
  have hr : p.reciprocal.Q = (fun z => (z - u) / p.F z) := by
    funext z
    exact congrArg (· / p.F z) (hd z)
  have hg : AnalyticAt ℂ p.reciprocal.Q u := by
    rw [hr]
    exact (analyticAt_id.sub analyticAt_const).div hf hn
  have hval : deriv p.reciprocal.Q u = (p.F u)⁻¹ := by
    rw [hr, (((hasDerivAt_id' u).sub_const u).fun_div hf.differentiableAt.hasDerivAt hn).deriv]
    simp only [sub_self, zero_mul, sub_zero, one_mul]
    field_simp
  have hlim := ((hg.deriv.continuousAt.tendsto.comp hx).inv₀
    (hval.symm ▸ inv_ne_zero hn)).neg
  rw [hval, inv_inv] at hlim
  apply hlim.congr'
  filter_upwards [ha, eventually_ne_cobounded (0 : ℂ),
    hx.eventually hg.eventually_analyticAt] with q hq hqn hag
  have he : (fun t : ℂ => t⁻¹) =ᶠ[𝓝 q] p.reciprocal.Q ∘ X := by
    filter_upwards [hq.2] with w hw
    exact (congrArg Inv.inv hw.symm).trans (p.reciprocal_value _).symm
  have e : deriv p.reciprocal.Q (X q) * deriv X q = -(q ^ 2)⁻¹ :=
    ((hag.differentiableAt.hasDerivAt.comp q hq.1.hasDerivAt).congr_of_eventuallyEq he).unique
      (hasDerivAt_inv hqn)
  have hneq : deriv p.reciprocal.Q (X q) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at e
    exact neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 hqn)) e.symm
  change -(deriv p.reciprocal.Q (X q))⁻¹ = q ^ 2 * deriv X q
  apply mul_left_cancel₀ hneq
  rw [mul_neg, mul_inv_cancel₀ hneq, mul_left_comm, e, mul_neg,
    mul_inv_cancel₀ (pow_ne_zero 2 hqn)]

theorem derivative_decay (hu : u ∈ p.K) (hd : ∀ z, p.D z = z - u)
    (hf : AnalyticAt ℂ p.F u)
    (hs : ∀ᶠ q in cobounded ℂ, p.Solves q (X q))
    (ha : ∀ᶠ q in cobounded ℂ,
      DifferentiableAt ℂ X q ∧ p.Q ∘ X =ᶠ[𝓝 q] id) :
    deriv X =O[cobounded ℂ] (fun q : ℂ => (‖q‖ ^ 2)⁻¹) := by
  have h := p.scaled_derivative hu hd hf hs ha
  apply IsBigO.of_bound (‖-p.F u‖ + 1)
  filter_upwards [eventually_ne_cobounded (0 : ℂ),
    h.norm.eventually (gt_mem_nhds (show ‖-p.F u‖ < ‖-p.F u‖ + 1 by linarith))] with q hq he
  rw [Real.norm_of_nonneg (by positivity), ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos (norm_pos_iff.mpr hq) 2), mul_comm]
  rw [norm_mul, norm_pow] at he
  exact he.le

end Krzyz.QuotientOn

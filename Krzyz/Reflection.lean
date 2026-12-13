module

public import Krzyz.HalfPlane
public import Krzyz.Germs

/-!
# Uniqueness from matched intervals

D is the difference of the primary inverses. At a point where the
boundary heights differ, Z is the difference of the two inverse
branches over the common slit. We need one such pair at a time.
-/

open Set Filter Topology Complex ComplexConjugate
@[expose] public section
noncomputable section
namespace Krzyz.HalfPlane
open Krzyz.Slit (upper)

variable {D Z G : ℂ → ℂ} {x T : ℝ}

private lemma closed_side (hd : DiffContOnCl ℂ D upper) (hg : AnalyticAt ℂ G x)
    (he : D =ᶠ[𝓝[upper] (x : ℂ)] G) :
    ∀ᶠ w in 𝓝 (x : ℂ), 0 ≤ w.im → D w = G w := by
  have he' : ∀ᶠ w in 𝓝 (x : ℂ), w ∈ upper → D w = G w := eventually_nhdsWithin_iff.mp he
  filter_upwards [he'.eventually_nhds, hg.eventually_analyticAt] with w hw hw'
  intro hi
  have hcl : w ∈ closure upper := by rw [upper, closure_setOfPred_lt_im]; exact hi
  let : NeBot (𝓝[upper] w) := mem_closure_iff_nhdsWithin_neBot.mp hcl
  exact tendsto_nhds_unique_of_eventuallyEq ((hd.continuousOn w hcl).mono subset_closure)
    hw'.continuousAt.continuousWithinAt (eventually_nhdsWithin_iff.mpr hw)

/-- A local primary continuation G and its conjugate continuation for the
slit difference give the even extension used by the maximum principle. -/
lemma even_of_conjugate (hd : DiffContOnCl ℂ D upper) (hz : DiffContOnCl ℂ Z upper)
    (h : ConjugateGerms D Z x) :
    (Z x).im = -(D x).im ∧ EvenExtension (D - Z) x := by
  obtain ⟨G, hg, hp, hs⟩ := h
  have hc : AnalyticAt ℂ (conj ∘ G ∘ conj) x := by
    have ht : Tendsto (conj : ℂ → ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
      simpa using (continuous_star.continuousAt (x := (x : ℂ))).tendsto
    have he : ∀ᶠ w in 𝓝 (x : ℂ), DifferentiableAt ℂ (conj ∘ G ∘ conj) w := by
      filter_upwards [ht.eventually hg.eventually_analyticAt] with w hw
      simpa using hw.differentiableAt.conj_conj
    exact analyticAt_iff_eventually_differentiableAt.mpr he
  have hd' := closed_side hd hg hp
  have hz' := closed_side hz hc hs
  constructor
  · rw [hd'.self_of_nhds (by simp), hz'.self_of_nhds (by simp)]
    simp
  refine ⟨G - (conj ∘ G ∘ conj), hg.sub hc, ?_, ?_⟩
  · intro w
    simp
    ring
  filter_upwards [hd', hz'] with w hw hw'
  exact fun hi => congrArg₂ (· - ·) (hw hi) (hw' hi)

/-- Local conjugacy at x with global trace conditions on Z. In the
application a point outside the common slit supplies the exterior
condition. The hypothesis only asks for a zero of Im Z. -/
structure MatchingAt (D Z : ℂ → ℂ) (x : ℝ) : Prop where
  regular : DiffContOnCl ℂ Z upper
  bounded : ∃ C, ∀ z ∈ upper, |(Z z).im| ≤ C
  trace : ∀ y : ℝ, (Z y).im = 0 ∨ (Z y).im = -(D y).im
  exterior : ∃ y : ℝ, (Z y).im = 0
  germs : ConjugateGerms D Z x

/-- The comparison argument of §7 uses no separation between distinct
intervals. They may share an endpoint. -/
structure Matched (D : ℂ → ℂ) (T : ℝ) : Prop where
  pos : 0 < T
  periodic : Function.Periodic (fun y : ℝ => (D y).im) T
  regular : DiffContOnCl ℂ D upper
  bounded : ∃ C, ∀ z ∈ upper, |(D z).im| ≤ C
  pieces : ∀ x : ℝ, (D x).im ≠ 0 → ∃ Z, MatchingAt D Z x

namespace Matched

variable (h : Matched D T)

include h

lemma neg : Matched (-D) T := by
  obtain ⟨C, hC⟩ := h.bounded
  refine ⟨h.pos, ?_, h.regular.neg, ⟨C, ?_⟩, ?_⟩
  · intro y
    simpa using congrArg Neg.neg (h.periodic y)
  · intro z hz
    simpa using hC z hz
  intro x hx
  obtain ⟨Z, s⟩ := h.pieces x (by simpa using hx)
  obtain ⟨B, hB⟩ := s.bounded
  refine ⟨-Z, s.regular.neg, ⟨B, ?_⟩, ?_, ?_, s.germs.neg⟩
  · intro z hz
    simpa using hB z hz
  · intro y
    rcases s.trace y with hy|hy <;> simp [hy]
  · obtain ⟨y, hy⟩ := s.exterior
    exact ⟨y, by simp [hy]⟩

theorem nonpos (y : ℝ) : (D y).im ≤ 0 := by
  have hc : Continuous (fun z : ℝ => (D z).im) :=
    continuous_im.comp (h.regular.continuousOn.comp_continuous continuous_ofReal
      (fun x => real_mem x))
  obtain ⟨x, _, hx⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr h.pos.le) hc.continuousOn
  have hm (t : ℝ) : (D t).im ≤ (D x).im := by
    obtain ⟨w, hw, he⟩ := h.periodic.exists_mem_Ico h.pos t 0
    rw [zero_add] at hw
    exact he.le.trans (hx (Ico_subset_Icc_self hw))
  by_contra! hp
  have hx' := hp.trans_le (hm y)
  obtain ⟨Z, s⟩ := h.pieces x hx'.ne'
  obtain ⟨C, hC⟩ := h.bounded
  obtain ⟨B, hB⟩ := s.bounded
  have hb : ∃ L, ∀ z ∈ upper, ((D - Z) z).im ≤ L := by
    refine ⟨C + B, fun z hz => ?_⟩
    rw [Pi.sub_apply, sub_im, sub_eq_add_neg]
    exact add_le_add ((le_abs_self _).trans (hC z hz)) ((neg_le_abs _).trans (hB z hz))
  obtain ⟨hinner, href⟩ := even_of_conjugate h.regular s.regular s.germs
  have hm' (t : ℝ) : ((D - Z) t).im ≤ ((D - Z) x).im := by
    simp only [Pi.sub_apply, sub_im, hinner]
    rcases s.trace t with ht|ht <;> linarith [hm t]
  obtain ⟨w, hw⟩ := s.exterior
  have he := strong (h.regular.sub s.regular) hb hm' href w
  simp only [Pi.sub_apply, sub_im, hinner, hw] at he
  linarith [hm w]

theorem boundary (x : ℝ) : (D x).im = 0 :=
  le_antisymm (h.nonpos x) (by simpa using h.neg.nonpos x)

theorem constant : ∃ c : ℝ, ∀ z ∈ upper, D z = c :=
  real_constant h.regular h.bounded h.boundary

end Matched
end Krzyz.HalfPlane

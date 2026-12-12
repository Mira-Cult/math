module

public import Krzyz.Endpoint
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# Continuing a single inverse branch

In §3 clearing a simple pole makes the inverse equation F(z) = q D(z)
continuous on the compact closure K. At regular interior solutions the
inverse function theorem preserves each local solution. Compactness
prevents new ones appearing from elsewhere. This gives a way of doing
the root count on a connected target without integrating around corners.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Asymptotics
namespace Krzyz

/-- F/D on a compact set. No convention for the value at a pole is
needed in the inverse equation. -/
structure QuotientOn where
  K : Set ℂ
  compact : IsCompact K
  F : ℂ → ℂ
  D : ℂ → ℂ
  num : ContinuousOn F K
  den : ContinuousOn D K
  coprime : ∀ z ∈ K, D z = 0 → F z ≠ 0

namespace QuotientOn

variable (p : QuotientOn) {q z : ℂ} {T : Set ℂ}

def Q (z : ℂ) : ℂ := p.F z / p.D z

def Solves (q z : ℂ) : Prop := z ∈ p.K ∧ p.F z = q * p.D z

def Regular (T : Set ℂ) : Prop :=
  ∀ q ∈ T, ∀ z, p.Solves q z →
    z ∈ interior p.K ∧ AnalyticAt ℂ p.Q z ∧ deriv p.Q z ≠ 0

lemma den_ne (h : p.Solves q z) : p.D z ≠ 0 := by
  intro hd
  exact p.coprime z h.1 hd (h.2.trans (by simp [hd]))

lemma value (h : p.Solves q z) : p.Q z = q := (div_eq_iff (p.den_ne h)).mpr h.2

lemma near (h : p.Solves q z) (hi : z ∈ interior p.K) :
    ∀ᶠ y in 𝓝 z, p.Solves (p.Q y) y := by
  have hk := mem_interior_iff_mem_nhds.mp hi
  have hc := p.den.continuousAt hk
  filter_upwards [hk, hc.eventually_ne (p.den_ne h)] with y hy hn
  exact ⟨hy, (div_mul_cancel₀ (p.F y) hn).symm⟩

/-- All roots for nearby parameters stay in any open set containing
the entire fiber at q. This holds at the endpoints as well. -/
lemma confine {U : Set ℂ} (hu : IsOpen U) (h : ∀ z, p.Solves q z → z ∈ U) :
    ∀ᶠ w in 𝓝 q, ∀ z, p.Solves w z → z ∈ U := by
  let A := p.K \ U
  have hA : IsCompact A := p.compact.diff hu
  let : CompactSpace ↥A := isCompact_iff_compactSpace.mp hA
  let R : Set (ℂ × ↥A) := {t | p.F t.2 = t.1 * p.D t.2}
  have hF : Continuous (fun t : ℂ × ↥A => p.F t.2) :=
    p.num.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun t => t.2.property.1)
  have hD : Continuous (fun t : ℂ × ↥A => p.D t.2) :=
    p.den.comp_continuous (continuous_subtype_val.comp continuous_snd) (fun t => t.2.property.1)
  have hr : IsClosed R := isClosed_eq hF (continuous_fst.mul hD)
  have hc : IsClosed (Prod.fst '' R) := isClosedMap_fst_of_compactSpace _ hr
  have hn : q ∈ (Prod.fst '' R)ᶜ := by
    rintro ⟨⟨w, z⟩, he, rfl⟩
    exact z.property.2 (h _ ⟨z.property.1, he⟩)
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with w hw
  intro z hz
  by_contra hout
  exact hw ⟨(w, ⟨z, hz.1, hout⟩), hz.2, rfl⟩

lemma persist (r : p.Regular T) (hq : q ∈ T) (h : p.Solves q z)
    {U : Set ℂ} (hu : U ∈ 𝓝 z) : ∀ᶠ w in 𝓝 q, ∃ y ∈ U, p.Solves w y := by
  obtain ⟨hi, ha, hn⟩ := r q hq z h
  have he : map p.Q (𝓝 z) = 𝓝 q := (ha.hasStrictDerivAt.map_nhds_eq hn).trans
    (congrArg _ (p.value h))
  rw [← he]
  apply Eventually.mono (image_mem_map (m := p.Q) (inter_mem hu (p.near h hi)))
  rintro _ ⟨y, ⟨hy, hs⟩, rfl⟩
  exact ⟨y, hy, hs⟩

def single : Set ℂ := {q | ∃! z, p.Solves q z}

lemma single_near (r : p.Regular T) (hq : q ∈ T) (h : q ∈ p.single) :
    q ∈ interior p.single := by
  obtain ⟨z, hz, hz'⟩ := h
  obtain ⟨_, ha, hn⟩ := r q hq z hz
  let g := ha.hasStrictDerivAt.localInverse p.Q (deriv p.Q z) z hn
  have hleft : ∀ᶠ y in 𝓝 z, g (p.Q y) = y := ha.hasStrictDerivAt.eventually_left_inverse hn
  let U := interior {y | g (p.Q y) = y}
  have hu : z ∈ U := mem_interior_iff_mem_nhds.mpr hleft
  have haU := p.confine (U := U) isOpen_interior
    (fun y hy => show y ∈ U from hz' y hy ▸ hu)
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [haU, p.persist r hq hz (isOpen_interior.mem_nhds hu)] with w hw hex
  obtain ⟨x, hx, hs⟩ := hex
  have hid (y) (hy : p.Solves w y) : g w = y := by
    have hy' : g (p.Q y) = y := (show U ⊆ {z | g (p.Q z) = z} from interior_subset) (hw y hy)
    rwa [p.value hy] at hy'
  exact ⟨x, hs, fun y hy => (hid y hy).symm.trans (hid x hs)⟩

lemma multiple_near (r : p.Regular T) (hq : q ∈ T) (h : q ∉ p.single) :
    q ∈ interior p.singleᶜ := by
  apply mem_interior_iff_mem_nhds.mpr
  by_cases he : ∃ z, p.Solves q z
  · obtain ⟨z, hz⟩ := he
    have he' : ∃ y, p.Solves q y ∧ y ≠ z := by
      by_contra! hn
      exact h ⟨z, hz, hn⟩
    obtain ⟨y, hy, hne⟩ := he'
    obtain ⟨U, V, hU, hV, hu, hv, hd⟩ := t2_separation hne
    filter_upwards [p.persist r hq hy (hU.mem_nhds hu),
      p.persist r hq hz (hV.mem_nhds hv)] with w hx ht
    obtain ⟨x, hxU, hx'⟩ := hx
    obtain ⟨t, htV, ht'⟩ := ht
    intro hw
    exact disjoint_iff_forall_ne.mp hd hxU htV (ExistsUnique.unique hw hx' ht')
  · filter_upwards [p.confine (q := q) isOpen_empty (fun z hz => (he ⟨z, hz⟩).elim)] with w hw
    rintro ⟨z, hz, _⟩
    exact hw z hz

theorem unique (r : p.Regular T) (hT : IsPreconnected T)
    (hseed : ∃ q ∈ T, ∃! z, p.Solves q z) : ∀ q ∈ T, ∃! z, p.Solves q z := by
  have hd : Disjoint (interior p.single) (interior p.singleᶜ) :=
    disjoint_compl_right.mono interior_subset interior_subset
  have hc : T ⊆ interior p.single ∪ interior p.singleᶜ := by
    intro q hq
    by_cases h : q ∈ p.single
    · exact Or.inl (p.single_near r hq h)
    · exact Or.inr (p.multiple_near r hq h)
  obtain ⟨q, hq, he⟩ := hseed
  have hs := hT.subset_left_of_subset_union isOpen_interior isOpen_interior hd hc
    ⟨q, hq, p.single_near r hq he⟩
  exact fun _ hw => (show T ⊆ p.single from hs.trans interior_subset) hw

/-- One regular solution over one point of the target (and no other
solutions there) suffices for a holomorphic inverse on the whole target. -/
theorem branch (r : p.Regular T) (hT : IsPreconnected T) (ho : IsOpen T)
    (hseed : ∃ q ∈ T, ∃! z, p.Solves q z) :
    ∃ X : ℂ → ℂ, AnalyticOnNhd ℂ X T ∧
      ∀ q ∈ T, p.Solves q (X q) ∧ (∀ z, p.Solves q z → z = X q) := by
  classical
  have hu := p.unique r hT hseed
  have hex : ∀ q ∈ T, ∃ z, p.Solves q z ∧ ∀ y, p.Solves q y → y = z := hu
  choose! X hX using hex
  refine ⟨X, DifferentiableOn.analyticOnNhd ?_ ho, hX⟩
  intro q hq
  have he := (hX q hq).1
  obtain ⟨hi, ha, hn⟩ := r q hq _ he
  have hlocal : ∀ᶠ z in 𝓝 (X q), X (p.Q z) = z := by
    have ht := ha.continuousAt.eventually (ho.eventually_mem (show p.Q (X q) ∈ T by
      rw [p.value he]; exact hq))
    filter_upwards [p.near he hi, ht] with z hz hz'
    exact ((hX _ hz').2 _ hz).symm
  have hd := ha.hasStrictDerivAt.to_local_left_inverse hn hlocal
  rw [p.value he] at hd
  exact hd.hasDerivAt.differentiableAt.differentiableWithinAt

/-- Compactness also proves convergence at a boundary point with only
one possible preimage, without requiring a nonzero derivative there. -/
theorem approaches_endpoint {X : ℂ → ℂ} {l : Filter ℂ} {a : ℂ} (ht : Tendsto id l (𝓝 q))
    (hX : ∀ᶠ w in l, p.Solves w (X w)) (h : ∀ z, p.Solves q z → z = a) :
    Tendsto X l (𝓝 a) := by
  apply tendsto_def.mpr
  intro S hS
  have he := p.confine (q := q) (U := interior S) isOpen_interior
    (fun z hz => show z ∈ interior S from (h z hz).symm ▸ mem_interior_iff_mem_nhds.mpr hS)
  filter_upwards [ht.eventually he, hX] with w hw hwX
  exact (show interior S ⊆ S from interior_subset) (hw _ hwX)

/-- The remaining local inputs for the bounds are geometric (which point
maps to the endpoint) and differential (the contact has order two or three). -/
theorem estimates {X : ℂ → ℂ} {l : Filter ℂ} {a : ℂ}
    (ho : IsOpen T) (hX : AnalyticOnNhd ℂ X T)
    (hs : ∀ w ∈ T, p.Solves w (X w))
    (hl : Tendsto id l (𝓝[≠] (p.Q a))) (hT : ∀ᶠ w in l, w ∈ T)
    (hu : ∀ z, p.Solves (p.Q a) z → z = a)
    (ha : AnalyticAt ℂ p.Q a) (hc : deriv p.Q a = 0)
    (hh : iteratedDeriv 2 p.Q a ≠ 0 ∨ iteratedDeriv 3 p.Q a ≠ 0) :
    (fun q => X q - a) =O[l] (fun q => ‖q - p.Q a‖ ^ ((1 : ℝ) / 3)) ∧
    deriv X =O[l] (fun q => ‖q - p.Q a‖ ^ ((-2 : ℝ) / 3)) := by
  apply Endpoint.estimates _ hl ha hc hh
  refine ⟨p.approaches_endpoint (hl.mono_right nhdsWithin_le_nhds)
    (hT.mono hs) hu, ?_⟩
  filter_upwards [hT] with w hw
  refine ⟨(hX w hw).differentiableAt, ?_⟩
  filter_upwards [ho.mem_nhds hw] with z hz
  exact p.value (hs z hz)

end QuotientOn
end Krzyz

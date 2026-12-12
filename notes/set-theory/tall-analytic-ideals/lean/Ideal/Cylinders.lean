module

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Logic.Equiv.Nat

/-! # Restricting rows to open slices

All row arrays are encoded by one stream over a discrete alphabet. Pinning
finitely many entries is an open map and hence preserves residual sets on
pullback. Pairing two streams is done by a homeomorphism.
-/

@[expose] public section

open Set Filter Topology

namespace TallIdeal

variable {A : Type*}

section
variable [TopologicalSpace A] [DiscreteTopology A]

/-- Every neighborhood of a stream contains one of its prefix cylinders. -/
theorem prefix_mem {x : ℕ → A} {s : Set (ℕ → A)} (h : s ∈ 𝓝 x) :
    ∃ n, PiNat.cylinder x n ⊆ s := by
  obtain ⟨t, ⟨y, n, rfl⟩, hx, ht⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => A)).mem_nhds_iff.mp h
  refine ⟨n, fun z hz => ht ?_⟩
  exact PiNat.mem_cylinder_iff.mpr fun i hi =>
    (PiNat.mem_cylinder_iff.mp hz i hi).trans (PiNat.mem_cylinder_iff.mp hx i hi)

/-- Fix the first n entries, leaving all later entries at their original indices. -/
def pin (p : ℕ → A) (n : ℕ) (x : ℕ → A) (i : ℕ) : A :=
  if i < n then p i else x i

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem pin_mem (p : ℕ → A) (n : ℕ) (x : ℕ → A) :
    pin p n x ∈ PiNat.cylinder p n :=
  PiNat.mem_cylinder_iff.mpr fun _ hi => ite_eq_left hi

omit [DiscreteTopology A] in
theorem pin_continuous (p : ℕ → A) (n : ℕ) : Continuous (pin p n) := by
  apply continuous_pi
  intro i
  by_cases h : i < n
  · simp only [pin, ite_eq_left h]
    exact continuous_const
  · simp only [pin, ite_eq_right h]
    exact continuous_apply i

theorem pin_open (p : ℕ → A) (n : ℕ) : IsOpenMap (pin p n) := by
  intro s hs
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨k, hk⟩ := prefix_mem (hs.mem_nhds hx)
  refine mem_of_superset ((PiNat.isOpen_cylinder (fun _ => A) (pin p n x) (max k n)).mem_nhds
      (PiNat.self_mem_cylinder _ _)) ?_
  intro y hy
  have hy' := PiNat.mem_cylinder_iff.mp hy
  refine ⟨pin x n y, hk (PiNat.mem_cylinder_iff.mpr ?_), ?_⟩
  · intro i hi
    by_cases h : i < n
    · exact ite_eq_left h
    · simpa [pin, h] using hy' i (lt_of_lt_of_le hi (le_max_left k n))
  · funext i
    by_cases h : i < n
    · simpa [pin, h] using (hy' i (lt_of_lt_of_le h (le_max_right k n))).symm
    · simp [pin, h]

/-- Pin one further entry at the end of a prefix. -/
def fixNext (p : ℕ → A) (n : ℕ) (a : A) : (ℕ → A) → ℕ → A :=
  pin (Function.update p n a) (n+1)

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem fixNext_mem (p : ℕ → A) (n : ℕ) (a : A) (x : ℕ → A) :
    fixNext p n a x ∈ PiNat.cylinder p n := by
  refine PiNat.mem_cylinder_iff.mpr fun i hi => ?_
  simp [fixNext, pin, Nat.lt_succ_of_lt hi, Function.update_of_ne hi.ne]

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem fixNext_here (p : ℕ → A) (n : ℕ) (a : A) (x : ℕ → A) :
    fixNext p n a x n = a := by
  simp [fixNext, pin]

omit [TopologicalSpace A] [DiscreteTopology A] in
theorem fixNext_other (p : ℕ → A) {n i : ℕ} (hi : i ≠ n)
    (a b : A) (x : ℕ → A) : fixNext p n a x i = fixNext p n b x i := by
  simp [fixNext, pin, Function.update_of_ne hi]

end

/-- Identify one stream with two independent streams. -/
def splitRows (A : Type*) [TopologicalSpace A] :
    (ℕ → A) ≃ₜ (ℕ → A) × (ℕ → A) :=
  (Homeomorph.piCongrLeft (Y := fun _ => A) Equiv.natSumNatEquivNat).symm.trans
    (Homeomorph.sumPiEquivProdPi ℕ ℕ (fun _ => A))

theorem splitRows_mono [TopologicalSpace A] [Preorder A] :
    Monotone (splitRows A) := by
  intro x y h
  exact ⟨fun i => h (Equiv.natSumNatEquivNat (.inl i)),
    fun i => h (Equiv.natSumNatEquivNat (.inr i))⟩

theorem pin_mono [Preorder A] (p : ℕ → A) (n : ℕ) : Monotone (pin p n) := by
  intro x y h i
  by_cases hi : i < n
  · simp [pin, hi]
  · simpa [pin, hi] using h i

/-- A slice of a two-row cylinder, leaving all but a finite prefix free. -/
def slice [TopologicalSpace A] (p q : ℕ → A) (m n : ℕ) (a : A) :
    (ℕ → A) → (ℕ → A) × (ℕ → A) :=
  Prod.map (pin p m) (fixNext q n a) ∘ splitRows A

theorem slice_continuous [TopologicalSpace A] [DiscreteTopology A]
    (p q : ℕ → A) (m n : ℕ) (a : A) : Continuous (slice p q m n a) :=
  ((pin_continuous _ _).prodMap (pin_continuous _ _)).comp (splitRows A).continuous

theorem slice_open [TopologicalSpace A] [DiscreteTopology A]
    (p q : ℕ → A) (m n : ℕ) (a : A) : IsOpenMap (slice p q m n a) :=
  ((pin_open _ _).prodMap (pin_open _ _)).comp (splitRows A).isOpenMap

theorem slice_mono [TopologicalSpace A] [Preorder A]
    (p q : ℕ → A) (m n : ℕ) (a : A) : Monotone (slice p q m n a) := by
  intro x y h
  exact ⟨pin_mono p m (splitRows_mono h).1,
    pin_mono (Function.update q n a) (n+1) (splitRows_mono h).2⟩

/-- Pullback to every choice of the next entry at once. -/
theorem slices_residual [TopologicalSpace A] [DiscreteTopology A]
    {s : Set ((ℕ → A) × (ℕ → A))} {U : Set ((ℕ → A) × (ℕ → A))}
    (ho : IsOpen U) (hne : U.Nonempty) (h : ∀ᶠ z in residual _, z ∈ U → z ∈ s) :
    ∃ (p q : ℕ → A) (m n : ℕ), ∀ a : A, slice p q m n a ⁻¹' s ∈ residual _ := by
  obtain ⟨⟨p, q⟩, hpq⟩ := hne
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.mp (ho.mem_nhds hpq)
  obtain ⟨m, hm⟩ := prefix_mem hu
  obtain ⟨n, hn⟩ := prefix_mem hv
  refine ⟨p, q, m, n, fun a => ?_⟩
  have ht := tendsto_residual_of_isOpenMap (slice_continuous p q m n a) (slice_open p q m n a)
  filter_upwards [ht.eventually h] with x hx
  exact hx (huv ⟨hm (pin_mem _ _ _), hn (fixNext_mem _ _ _ _)⟩)

end TallIdeal

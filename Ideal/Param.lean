module

public import Ideal.Basic
public import Mathlib.Topology.MetricSpace.PiNat

/-! # Continuous witnesses for an analytic ideal

Using a continuous parametrization of the entire ideal allows all limits below
to be taken in Baire space alone. Smallness of the resulting output then uses
downward closure.
-/

@[expose] public section

open Set Filter Topology

namespace TallIdeal

variable {I : Set (Set ℕ)}

/-- Analyticity yields a total parametrization since an ideal contains the empty set. -/
theorem param_exists (hI : Law I) (ha : MeasureTheory.AnalyticSet (codes I)) :
    Nonempty (Param I) := by
  classical
  have hex : ∀ s : Set ℕ, ∃ x : ℕ → Bool, decode x = s := by
    intro s
    refine ⟨fun i => decide (i ∈ s), ?_⟩
    ext i
    simp [decode]
  rw [MeasureTheory.AnalyticSet] at ha
  rcases ha with he | ⟨f, hc, hf⟩
  · obtain ⟨x, hx⟩ := hex ∅
    have hx' : x ∈ codes I := by
      change decode x ∈ I
      rw [hx]
      exact hI.finite Set.finite_empty
    rw [he] at hx'
    exact (Set.notMem_empty x hx').elim
  · refine ⟨⟨f, hc, ?_, ?_⟩⟩
    · intro y
      change f y ∈ codes I
      rw [← hf]
      exact mem_range_self y
    · intro s hs
      obtain ⟨x, hx⟩ := hex s
      have hx' : x ∈ codes I := show decode x ∈ I from hx.symm ▸ hs
      rw [← hf] at hx'
      obtain ⟨y, hy⟩ := hx'
      exact ⟨y, by rw [hy, hx]⟩

/-- A Borel set of binary sequences is analytic. -/
theorem codes_analytic (hb : MeasurableSet (codes I)) : MeasureTheory.AnalyticSet (codes I) := by
  let : PolishSpace (ℕ → Bool) := { }
  exact hb.analyticSet

/-- Continuity of a map to the Cantor set, expressed as clopenness of each bit. -/
def ClopenBits {X : Type*} [TopologicalSpace X] (g : X → Set ℕ) : Prop :=
  ∀ i, IsClopen {x | i ∈ g x}

theorem ClopenBits.comp {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g : X → Set ℕ} (hg : ClopenBits g) {h : Y → X} (hh : Continuous h) :
    ClopenBits (g ∘ h) :=
  fun i => (hg i).preimage hh

theorem ClopenBits.union {X : Type*} [TopologicalSpace X]
    {g h : X → Set ℕ} (hg : ClopenBits g) (hh : ClopenBits h) :
    ClopenBits (fun x => g x ∪ h x) :=
  fun i => (hg i).union (hh i)

theorem clopenBits_const {X : Type*} [TopologicalSpace X] (s : Set ℕ) :
    ClopenBits (fun _ : X => s) := by
  intro i
  by_cases h : i ∈ s
  · simpa [h] using (isClopen_univ : IsClopen (Set.univ : Set X))
  · simpa [h] using (isClopen_empty : IsClopen (∅ : Set X))

/-- A witness starting with the first n digits of s and covering D. -/
def Param.Starts (p : Param I) (n : ℕ) (s : ℕ → ℕ) (D : Set ℕ) : Prop :=
  ∃ y : ℕ → ℕ, (∀ i < n, y i = s i) ∧ D ⊆ decode (p.f y)

theorem Param.starts_mono {p : Param I} {n : ℕ} {s : ℕ → ℕ} {C D : Set ℕ}
    (h : p.Starts n s D) (hCD : C ⊆ D) : p.Starts n s C := by
  obtain ⟨y, hy, hD⟩ := h
  exact ⟨y, hy, hCD.trans hD⟩

theorem Param.starts_extend {p : Param I} {n : ℕ} {s : ℕ → ℕ} {D : Set ℕ}
    (h : p.Starts n s D) : ∃ j, p.Starts (n+1) (Function.update s n j) D := by
  obtain ⟨y, hy, hD⟩ := h
  refine ⟨y n, y, ?_, hD⟩
  intro i hi
  by_cases he : i = n
  · simp [he]
  · rw [Function.update_of_ne he]
    exact hy i (by omega)

/-- The witness relation with a fixed prefix is closed, including for
nonseparable spaces of input rows. -/
theorem Param.isClosed_starts {X : Type*} [TopologicalSpace X] (p : Param I)
    (n : ℕ) (s : ℕ → ℕ) {g : X → Set ℕ} (hg : ClopenBits g) :
    IsClosed {z : X × (ℕ → ℕ) | (∀ i < n, z.2 i = s i) ∧
      g z.1 ⊆ decode (p.f z.2)} := by
  apply IsClosed.inter
  · change IsClosed {z : X × (ℕ → ℕ) | ∀ i < n, z.2 i = s i}
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_apply i).comp continuous_snd) continuous_const
  · change IsClosed {z : X × (ℕ → ℕ) | ∀ i, i ∈ g z.1 → p.f z.2 i = true}
    simp only [imp_iff_not_or, ofPred_forall]
    refine isClosed_iInter fun i => ?_
    exact ((hg i).2.preimage continuous_fst).isClosed_compl.union
      (isClosed_eq ((continuous_apply i).comp (p.cont.comp continuous_snd)) continuous_const)

end TallIdeal

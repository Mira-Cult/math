module

public import Ideal.Rows
public import Mathlib.Tactic.Choose

/-! # States and the smallness of every path

A state stores its old rows as a single continuous monotone set-valued
function on an unconstrained stream. Fixed letters and omitted coordinates
are built into that function. Only the residual invariant is needed to
obtain compatible finite approximations to an infinite witness.
-/

@[expose] public section

open Set Filter Topology

namespace TallIdeal

variable {I : Set (Set ℕ)}

/-- A reservoir, witness prefix, output so far and residual invariant. -/
structure State (hI : Law I) (p : Param I) where
  R : Set ℕ
  n : ℕ
  s : ℕ → ℕ
  out : Set ℕ
  G : Row hI → Set ℕ
  bits : ClopenBits G
  mono : Monotone G
  good : ∀ F ∈ I, F ⊆ R → {x | p.Starts n s (out ∪ G x ∪ F)} ∈ residual (Row hI)

namespace State

variable {hI : Law I} {p : Param I}

/-- Initially there are no constraints on witness, output or reservoir. -/
def root (hI : Law I) (p : Param I) : State hI p where
  R := univ
  n := 0
  s := fun _ => 0
  out := ∅
  G := fun _ => ∅
  bits := clopenBits_const _
  mono := monotone_const
  good := by
    intro F hF _
    obtain ⟨y, hy⟩ := p.onto F hF
    exact Eventually.of_forall fun _ => ⟨y, by simp, by simp [hy]⟩

/-- Add an output point and extend the witness prefix by one digit. -/
def Step (b : State hI p) (a : ℕ) (c : State hI p) : Prop :=
  c.n = b.n + 1 ∧ (∀ i < b.n, c.s i = b.s i) ∧ c.out = insert a b.out

/-- Each state admits some witness to the entire output so far. -/
theorem feasible (b : State hI p) : p.Starts b.n b.s b.out := by
  obtain ⟨x, hx⟩ := (dense_of_mem_residual
    (b.good ∅ (hI.finite Set.finite_empty) (Set.empty_subset _))).nonempty
  exact Param.starts_mono hx (subset_union_left.trans subset_union_left)

/-- The witness prefixes force convergence of arbitrary choices of witnesses.
Continuity of the parametrization keeps each previously emitted point in
the limiting small set. -/
theorem path_small (b : ℕ → State hI p) (a : ℕ → ℕ)
    (hroot : b 0 = root hI p) (step : ∀ n, Step (b n) (a n) (b (n+1))) :
    range a ∈ I := by
  have hlen : ∀ n, (b n).n = n := by
    intro n
    induction n with
    | zero => rw [hroot]; rfl
    | succ n ih => rw [(step n).1, ih]
  have he : ∀ n, ∃ y, (∀ i < n, y i = (b n).s i) ∧ (b n).out ⊆ decode (p.f y) := by
    intro n
    have h := (b n).feasible
    rw [hlen] at h
    exact h
  choose y hy hout using he
  let z (i : ℕ) := (b (i+1)).s i
  have lim : Tendsto y atTop (𝓝 z) := by
    apply tendsto_pi_nhds.mpr
    intro i
    rw [nhds_discrete, tendsto_pure, eventually_atTop]
    refine ⟨i+1, ?_⟩
    intro n hn
    rw [hy n i hn]
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact ((step n).2.1 i (by rw [hlen]; exact hn)).trans ih
  refine hI.lower ?_ (p.small z)
  rintro _ ⟨i, rfl⟩
  have hmem (n : ℕ) (hn : i+1 ≤ n) : a i ∈ (b n).out := by
    induction n, hn using Nat.le_induction with
    | base => rw [(step i).2.2]; exact mem_insert _ _
    | succ n _ ih => rw [(step n).2.2]; exact mem_insert_of_mem _ ih
  have hlim : Tendsto (fun n => p.f (y n) (a i)) atTop (𝓝 (p.f z (a i))) :=
    (((continuous_apply (a i)).comp p.cont).tendsto z).comp lim
  rw [nhds_discrete, tendsto_pure, eventually_atTop] at hlim
  obtain ⟨k, hk⟩ := hlim
  change p.f z (a i) = true
  rw [← hk (max k (i+1)) (le_max_left _ _)]
  exact hout _ (hmem _ (le_max_right _ _))

end State

end TallIdeal

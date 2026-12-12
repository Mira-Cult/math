module

public import Krzyz.TraceData
public import Krzyz.Reduction

/-!
# Degenerate configurations at minimum degree

Allow repeated locations and zero masses in the compact parameter
space. A normalized extremizer at minimum degree cannot have either
kind of redundancy.
-/

open Set Filter Topology Complex
@[expose] public section
noncomputable section
namespace Krzyz.Trace

variable {N n : ℕ} {v : Fin N → ℂ} {m : Fin N → ℝ}

/-- Discard the zero masses, then combine equal nodes. -/
theorem compress (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j) :
    ∃ k, k ≤ N ∧ (k = N → (∀ j, 0 < m j) ∧ Function.Injective v) ∧
      Nonempty (Atoms k (atomFn 1 v m)) := by
  let S := Finset.univ.filter (fun j => 0 < m j)
  let P := S.image v
  let e := P.equivFin
  let node : Fin P.card → ℂ := fun j => (e.symm j).val
  let mass (w : ℂ) := ∑ i ∈ S with v i = w, m i
  have hS : S.card ≤ N := (Finset.card_filter_le _ _).trans_eq (by simp)
  have hP : P.card ≤ S.card := Finset.card_image_le
  refine ⟨P.card, hP.trans hS, ?_, ⟨⟨node, Subtype.val_injective.comp e.symm.injective,
    ?_, mass ∘ node, ?_, ?_⟩⟩⟩
  · intro h
    have hs : S = Finset.univ :=
      (Finset.card_eq_iff_eq_univ S).mp (by rw [Fintype.card_fin]; omega)
    have hi : Set.InjOn v (S : Set (Fin N)) := Finset.card_image_iff.mp (by change P.card = S.card; omega)
    rw [hs, Finset.coe_univ, injOn_univ] at hi
    refine ⟨?_, hi⟩
    intro j
    have hj : j ∈ S := hs.symm ▸ Finset.mem_univ j
    exact (Finset.mem_filter.mp hj).2
  · intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm j).property
    exact (congrArg norm hi).symm.trans (hv i)
  · intro j
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (e.symm j).property
    exact Finset.sum_pos (fun t ht => (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2)
      ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
  · intro z _
    let F (w : ℂ) := (mass w : ℂ) * herglotz w z
    have hsum : ∑ i, (m i : ℂ) * herglotz (v i) z = ∑ i ∈ S, (m i : ℂ) * herglotz (v i) z := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi
      have hi0 : m i = 0 := le_antisymm (not_lt.mp (fun h =>
        hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))) (hm i)
      simp [hi0]
    have he : ∑ j, F (node j) = ∑ w ∈ P, F w := by
      rw [← Finset.sum_coe_sort P F]
      exact e.symm.sum_comp (fun w => F w.val)
    have hvP : ∀ i ∈ S, v i ∈ P := fun i hi => Finset.mem_image_of_mem _ hi
    unfold atomFn
    rw [one_mul, hsum, ← Finset.sum_fiberwise_of_maps_to hvP]
    change exp (-_) = exp (-(∑ j, F (node j)))
    rw [he]
    congr 2
    apply Finset.sum_congr rfl
    intro w _
    unfold F mass
    rw [ofReal_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(Finset.mem_filter.mp hi).2]

/-- At the minimum support size there was nothing to discard or merge. -/
lemma support_full (hN : N ≤ n) (hv : ∀ j, ‖v j‖ = 1) (hm : ∀ j, 0 ≤ m j)
    (hf : IsExtremal n (atomFn 1 v m)) (h0 : Normalized n (atomFn 1 v m))
    (hmin : ∀ k, 1 ≤ k → k ≤ n → HasDegree n k → N ≤ k) :
    (∀ j, 0 < m j) ∧ Function.Injective v := by
  obtain ⟨k, hk, he, ⟨a⟩⟩ := compress hv hm
  have hp : 1 ≤ k := by
    by_contra! h
    have : k = 0 := by omega
    subst k
    have hs := (hf.1.2 0 (Metric.mem_ball_self zero_lt_one)).2
    rw [a.repr _ (Metric.mem_ball_self zero_lt_one)] at hs
    simp at hs
  exact he (hk.antisymm (hmin k hp (hk.trans hN) ⟨_, hf, h0, ⟨a⟩⟩))

end Krzyz.Trace

module

public import OneWitness.Failures

/-!
# Count distinct failures by their stored transformations

Let `T` be the first failure of the unseeded scan, with infinity
allowed. The marks *strictly before* `T` are the only marks to the
right that the letter at the cut can affect. We count these marks
up to a given endpoint. This serves both the interval test and the
residue update.

The finite set `summaries` identifies a failure by the product of the
tail strictly before it. Ties give the same product. Distinct failures
give different products because a seed failing at the earlier position
distinguishes them by rank.
-/

@[expose] public section

noncomputable section

namespace UnaryDyn.OneWitness

open scoped Classical

variable {Q : Type} [Fintype Q] {n : ℕ}

/-- The last feasible cut of the unseeded scan. It may be the end of the domain. -/
theorem feasible_cut (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) :
    ∃ c : ℕ, a.val < c ∧ c ≤ n ∧
      (label w a).R (cutoff Q (j.val + 2)) id = run (segment w (a.val + 1) c) ∧
      ∀ p : Fin n, a < p → (p.val < c ↔ j.val + 2 ≤ scanRank w a (p.val + 1)) := by
  by_cases h : j.val + 2 ≤ scanRank w a n
  · refine ⟨n, a.isLt, le_rfl, ?_, ?_⟩
    · simp only [label, cutoff_val (threshold_le j)]
      exact right_full _ _ _ h
    · intro p hap
      exact iff_of_true p.isLt
        (h.trans (scanRank_anti w a _ _ (Nat.lt_succ_of_lt hap) p.isLt le_rfl))
  · have hd : j.val + 2 ≤ rk (id : Tr Q) := by rw [rk_id]; exact threshold_le j
    obtain ⟨q, hq, hqn⟩ :=
      fails_exists (w := w) (a := a) (j := j) hd a.isLt le_rfl (Nat.lt_of_not_ge h)
    refine ⟨q.val, hq.after, hqn.le, hq.summary, ?_⟩
    intro p hap
    have hi := hq.low_iff (b := p.val + 1) (Nat.lt_succ_of_lt hap)
    change p.val < q.val ↔ j.val + 2 ≤ rankAt w a id (p.val + 1)
    omega

/-- Marks after slot `a` and before cut `b`, at which the unseeded
scan is still feasible even after reading the marked letter. -/
def early (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) (b : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun p => a < p ∧ p.val < b ∧ hit (label w p) j ∧
    j.val + 2 ≤ scanRank w a (p.val + 1)

theorem mem_early {w : Fin n → Tr Q} {a p : Fin n} {j : Threshold Q} {b : ℕ} :
    p ∈ early w a j b ↔ a < p ∧ p.val < b ∧ hit (label w p) j ∧
      j.val + 2 ≤ scanRank w a (p.val + 1) := by
  simp only [early, Finset.mem_filter, Finset.mem_univ, true_and]

/-- A seed must fail within both the feasible unseeded prefix and
the supplied product `u` from the cut to the requested endpoint. -/
def eligible (z : Label Q) (j : Threshold Q) (u : Tr Q) (t : Threshold Q) : Prop :=
  j ≤ t ∧
  rk (thenT (seed z t) (z.R (cutoff Q (j.val + 2)) id)) < j.val + 2 ∧
  rk (thenT (seed z t) u) < j.val + 2

/-- Deduplicate the corresponding right summaries on a fixed finite table. -/
def summaries (z : Label Q) (j : Threshold Q) (u : Tr Q) : Finset (Tr Q) :=
  (Finset.univ.filter (eligible z j u)).image fun t =>
    z.R (cutoff Q (j.val + 2)) (seed z t)

theorem summaries_le (z : Label Q) (j : Threshold Q) (u : Tr Q) :
    (summaries z j u).card ≤ Fintype.card Q - 1 := by
  unfold summaries
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans ?_)
  rw [Finset.card_univ, Fintype.card_fin]

/-- The table contains precisely the products before the early marks.
Several seeds can fail at the same mark. -/
theorem summaries_eq (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) {b : ℕ}
    (ha : a.val < b) :
    summaries (label w a) j (run (segment w (a.val + 1) b)) =
      (early w a j b).image (fun p : Fin n => run (segment w (a.val + 1) p)) := by
  obtain ⟨c, hac, hcn, hc, hf⟩ := feasible_cut w a j
  ext g
  simp only [summaries, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, eligible, hc]
  constructor
  · rintro ⟨t, ⟨ht, hc', hb'⟩, rfl⟩
    have hi : j.val + 2 ≤ rk (seed (label w a) t) :=
      (Nat.add_le_add_right (show j.val ≤ t.val from ht) 2).trans (seed_high w a t)
    obtain ⟨p, hp, hpc⟩ :=
      fails_exists (j := j) (w := w) (a := a) hi hac hcn hc'
    exact ⟨p, mem_early.mpr ⟨hp.after, (hp.low_iff ha).mp hb', hp.mark_seed,
      (hf p hp.after).mp hpc⟩, hp.summary.symm⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨hap, hpb, hm, hr⟩ := mem_early.mp hp
    have hv := hr.trans (scanRank_anti w a p.val _ hap (Nat.le_succ _) p.isLt)
    obtain ⟨t, ht, h⟩ := fails_of_hit hap hm hv
    exact ⟨t, ⟨ht, (h.low_iff hac).mpr ((hf p hap).mpr hr), (h.low_iff ha).mpr hpb⟩,
      h.summary⟩

/-- A seed that fails first at `p` still has high rank just before `p`,
but has low rank just before any later position. -/
private theorem distinct_products {w : Fin n → Tr Q} {a p q : Fin n}
    {j : Threshold Q} {b : ℕ} (hp : p ∈ early w a j b) (hpq : p < q) :
    run (segment w (a.val + 1) p) ≠ run (segment w (a.val + 1) q) := by
  obtain ⟨hap, _, hm, hr⟩ := mem_early.mp hp
  have hv := hr.trans (scanRank_anti w a p.val _ hap (Nat.le_succ _) p.isLt)
  obtain ⟨t, _, h⟩ := fails_of_hit hap hm hv
  intro he
  have h₁ := h.high
  rw [rankAt, he] at h₁
  exact Nat.not_le_of_lt ((h.low_iff (b := q.val) (lt_trans hap hpq)).mpr hpq) h₁

/-- The number of early marks is a finite lookup on the label and the
product through the endpoint. No position or length is an argument. -/
theorem early_card (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) {b : ℕ}
    (ha : a.val < b) :
    (early w a j b).card =
      (summaries (label w a) j (run (segment w (a.val + 1) b))).card := by
  rw [summaries_eq w a j ha]
  symm
  apply Finset.card_image_iff.mpr
  intro p hp q hq he
  rcases lt_trichotomy p q with h | h | h
  · exact (distinct_products hp h he).elim
  · exact h
  · exact (distinct_products hq h he.symm).elim

end UnaryDyn.OneWitness

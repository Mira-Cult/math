module

public import Regular.Labels

/-!
# First failures of seeded scans

Cut the word after a slot `a`. Each suffix of the prefix through `a`
can seed a scan of the tail. To represent all eligible suffix images
we take the longest suffix at each rank threshold, using `left_snoc`
to compute it from the label at `a`. While the unseeded scan remains
feasible, markers coincide with first failures of these seeds. Only
the proof mentions actual failure positions.
-/

@[expose] public section

noncomputable section

namespace UnaryDyn.OneWitness

variable {Q : Type} [Fintype Q] {n : ℕ}

theorem threshold_le (j : Threshold Q) : j.val + 2 ≤ Fintype.card Q := by
  have := j.isLt
  omega

theorem hit_label (w : Fin n → Tr Q) (p : Fin n) (j : Threshold Q) :
    hit (label w p) j ↔
      rk (thenT (left (j.val + 2) id (segment w 0 p)) (w p)) < j.val + 2 := by
  simp only [hit, label, cutoff_val (threshold_le j)]

/-- The longest feasible suffix is an actual suffix, including possibly the empty one. -/
theorem left_suffix (r : ℕ) (f : Tr Q) (u : List (Tr Q)) :
    ∃ v w, u = v ++ w ∧ left r f u = run w := by
  induction u using List.reverseRecOn generalizing f with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | append_singleton u A ih =>
    rw [left_snoc]
    split
    · obtain ⟨v, w, h, e⟩ := ih (thenT A f)
      exact ⟨v, w ++ [A], by rw [h, List.append_assoc], by rw [run_snoc, e]⟩
    · exact ⟨u ++ [A], [], by rw [List.append_nil], rfl⟩

/-- A suffix ending at the cut position, reconstructed from its label. -/
def seed (z : Label Q) (t : Threshold Q) : Tr Q :=
  if t.val + 2 ≤ rk z.letter then
    thenT (z.L (cutoff Q (t.val + 2)) z.letter) z.letter
  else id

theorem seed_label (w : Fin n → Tr Q) (a : Fin n) (t : Threshold Q) :
    seed (label w a) t = left (t.val + 2) id (segment w 0 (a.val + 1)) := by
  rw [segment_split w (Nat.zero_le a.val) (Nat.le_succ _), segment_single, left_snoc]
  simp only [seed, label, cutoff_val (threshold_le t), thenT_id]
  rfl

theorem seed_high (w : Fin n → Tr Q) (a : Fin n) (t : Threshold Q) :
    t.val + 2 ≤ rk (seed (label w a) t) := by
  rw [seed_label]
  exact left_valid _ id _ (by rw [rk_id]; exact threshold_le t)

/-- An eligible suffix that fails on the next letter forces a marker. -/
theorem mark_of_suffix (u v : List (Tr Q)) (A : Tr Q) {r : ℕ}
    (h : r ≤ rk (run v)) (hd : rk (thenT (run v) A) < r) :
    rk (thenT (left r id (u ++ v)) A) < r := by
  rw [left_high r id u v h, thenT_assoc]
  exact lt_of_le_of_lt (rk_thenT_le_right _ _) hd

/-- If the tail `v` is feasible, the marker is witnessed by a seed from
the earlier prefix `u`. The witness rank is that of the part inside `u`. -/
theorem suffix_of_mark (u v : List (Tr Q)) (A : Tr Q) (j : Threshold Q)
    (hv : j.val + 2 ≤ rk (run v))
    (hm : rk (thenT (left (j.val + 2) id (u ++ v)) A) < j.val + 2) :
    ∃ t : Threshold Q, j ≤ t ∧
      j.val + 2 ≤ rk (thenT (left (t.val + 2) id u) (run v)) ∧
      rk (thenT (left (t.val + 2) id u) (thenT (run v) A)) < j.val + 2 := by
  let f := left (j.val + 2) (run v) u
  have h : j.val + 2 ≤ rk (thenT f (run v)) := left_valid _ _ _ hv
  have hf := h.trans (rk_thenT_le_left f (run v))
  have hf' := rk_le f
  let t : Threshold Q := ⟨rk f - 2, by omega⟩
  have ht : t.val + 2 = rk f := by dsimp [t]; omega
  have hi : im (left (t.val + 2) id u) = im f := by
    obtain ⟨v', w', he, he'⟩ := left_suffix (j.val + 2) (run v) u
    change f = run w' at he'
    rw [ht, he', he]
    exact im_left_rank _ _ rfl
  refine ⟨t, Nat.le_of_add_le_add_right (ht ▸ hf : j.val + 2 ≤ t.val + 2), ?_, ?_⟩
  · rwa [rk_congr_thenT hi]
  · rw [rk_congr_thenT hi]
    rw [left_high (j.val + 2) id u v hv, thenT_id, thenT_assoc] at hm
    exact hm

/-- Seeded rank at a cut `b`, starting immediately after slot `a`. -/
def rankAt (w : Fin n → Tr Q) (a : Fin n) (f : Tr Q) (b : ℕ) : ℕ :=
  rk (thenT f (run (segment w (a.val + 1) b)))

theorem rankAt_anti (w : Fin n → Tr Q) (a : Fin n) (f : Tr Q) {p q : ℕ}
    (hp : a.val < p) (hpq : p ≤ q) : rankAt w a f q ≤ rankAt w a f p := by
  unfold rankAt
  rw [segment_split w (show a.val + 1 ≤ p from hp) hpq, run_append, ← thenT_assoc]
  exact rk_thenT_le_left _ _

/-- The seeded scan first goes below the threshold on reading `p`. -/
structure Fails (w : Fin n → Tr Q) (a : Fin n) (j : Threshold Q) (f : Tr Q)
    (p : Fin n) : Prop where
  after : a < p
  high : j.val + 2 ≤ rankAt w a f p.val
  low : rankAt w a f (p.val + 1) < j.val + 2

variable {w : Fin n → Tr Q} {a p : Fin n} {f : Tr Q} {j : Threshold Q} {b : ℕ}

theorem fails_exists (h : j.val + 2 ≤ rk f) (ha : a.val < b) (hb : b ≤ n)
    (hl : rankAt w a f b < j.val + 2) :
    ∃ p : Fin n, Fails w a j f p ∧ p.val < b := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases he : b = a.val
    · subst b
      simp only [rankAt, segment_self, run_nil, thenT_id] at hl
      omega
    by_cases ht : rankAt w a f b < j.val + 2
    · obtain ⟨p, hp, hpb⟩ := ih (by omega) (by omega) ht
      exact ⟨p, hp, by omega⟩
    · exact ⟨⟨b, hb⟩, ⟨show a.val < b by omega, Nat.le_of_not_lt ht, hl⟩, Nat.lt_succ_self b⟩

theorem Fails.low_iff (hp : Fails w a j f p) (ha : a.val < b) :
    rankAt w a f b < j.val + 2 ↔ p.val < b := by
  constructor
  · intro hl
    by_contra h
    have := hp.high.trans (rankAt_anti w a f ha (Nat.le_of_not_lt h))
    omega
  · intro h
    exact lt_of_le_of_lt (rankAt_anti w a f (Nat.lt_succ_of_lt hp.after) h) hp.low

theorem Fails.low_letter (hp : Fails w a j f p) :
    rk (thenT f (thenT (run (segment w (a.val + 1) p)) (w p))) < j.val + 2 := by
  have h := hp.low
  rw [rankAt, segment_split w (show a.val + 1 ≤ p.val from hp.after) (Nat.le_succ _),
    segment_single, run_snoc] at h
  exact h

/-- The transformation in the seeded right summary stops just before the failure. -/
theorem Fails.summary (hp : Fails w a j f p) :
    (label w a).R (cutoff Q (j.val + 2)) f = run (segment w (a.val + 1) p) := by
  simp only [label, cutoff_val (threshold_le j)]
  rw [segment_at w p (show a.val + 1 ≤ p.val from hp.after) p.isLt,
      right_high _ _ _ _ hp.high, right_cons, thenT_assoc f,
      ite_eq_right (Nat.not_le.mpr hp.low_letter), thenT_id]

theorem Fails.mark (hp : Fails w a j f p)
    (hf : ∃ u v, segment w 0 (a.val + 1) = u ++ v ∧ f = run v) :
    hit (label w p) j := by
  obtain ⟨u, v, hu, rfl⟩ := hf
  rw [hit_label, segment_split w (Nat.zero_le _) (show a.val + 1 ≤ p.val from hp.after),
    hu, List.append_assoc]
  apply mark_of_suffix
  · rw [run_append]
    exact hp.high
  · rw [run_append, thenT_assoc]
    exact hp.low_letter

theorem Fails.mark_id (hp : Fails w a j id p) : hit (label w p) j :=
  hp.mark ⟨_, [], (List.append_nil _).symm, rfl⟩

theorem Fails.mark_seed {t : Threshold Q} (hp : Fails w a j (seed (label w a) t) p) :
    hit (label w p) j :=
  hp.mark (by rw [seed_label]; exact left_suffix _ _ _)

/-- Every marker while the unseeded scan is still feasible is a first
failure of a seed computed at the cut position. -/
theorem fails_of_hit (ha : a < p) (hh : hit (label w p) j)
    (hr : j.val + 2 ≤ scanRank w a p.val) :
    ∃ t : Threshold Q, j ≤ t ∧ Fails w a j (seed (label w a) t) p := by
  have hap : a.val + 1 ≤ p.val := ha
  rw [hit_label, segment_split w (Nat.zero_le _) hap] at hh
  obtain ⟨t, ht, h₁, h₂⟩ := suffix_of_mark _ _ _ j hr hh
  refine ⟨t, ht, ha, ?_, ?_⟩
  · rw [seed_label]
    exact h₁
  · rw [seed_label, rankAt, segment_split w hap (Nat.le_succ _), segment_single, run_snoc]
    exact h₂

end UnaryDyn.OneWitness

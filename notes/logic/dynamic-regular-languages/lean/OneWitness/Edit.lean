module

public import OneWitness.Residues
public import Regular.Update

/-!
# The change in the prefix counters under one edit

We count a failure at the edit itself separately. On the strict
tail we use the same early mark table as in the interval test.
Ties with the first unseeded failure belong to the unchanged part,
as do all later marks.
-/

@[expose] public section

noncomputable section

namespace UnaryDyn.OneWitness

open scoped Classical

variable {Q : Type} [Fintype Q] {n : ℕ}

theorem marks_unchanged (w : Fin n → Tr Q) (i : Fin n) (A : Tr Q)
    (j : Threshold Q) {b : ℕ} (h : b ≤ i.val) :
    marks (put w i A) j b = marks w j b := by
  ext p
  rw [mem_marks, mem_marks, and_congr_right_iff]
  intro hp
  have hpi : p < i := Nat.lt_of_lt_of_le hp h
  have he : put w i A p = w p := ite_eq_right (ne_of_lt hpi)
  rw [hit_label, hit_label, he, segment_unchanged w i A (Or.inr hpi.le)]

theorem scanRank_put (w : Fin n → Tr Q) (i : Fin n) (A : Tr Q) (b : ℕ) :
    scanRank (put w i A) i b = scanRank w i b := by
  unfold scanRank
  rw [segment_unchanged w i A (Or.inl (Nat.lt_succ_self _))]

/-- After the unseeded scan has fallen below threshold, the marker can
be tested using only the tail. At the first failure it is always true.
Later the left scan cannot get past the already deficient tail. -/
theorem tail_hit (w : Fin n → Tr Q) {i p : Fin n} (j : Threshold Q) (hp : i < p)
    (hl : scanRank w i (p.val + 1) < j.val + 2) :
    hit (label w p) j ↔ j.val + 2 ≤ scanRank w i p.val ∨
      rk (thenT (left (j.val + 2) id (segment w (i.val + 1) p)) (w p)) < j.val + 2 := by
  by_cases h : j.val + 2 ≤ scanRank w i p.val
  · have hf : Fails w i j id p := ⟨hp, h, hl⟩
    exact iff_of_true hf.mark_id (Or.inl h)
  · rw [or_iff_right h, hit_label,
      segment_split w (Nat.zero_le _) (show i.val + 1 ≤ p.val from hp),
      left_low (j.val + 2) id _ _ (Nat.lt_of_not_ge h)]

/-- This includes failures tied with the unseeded failure. -/
theorem late_put (w : Fin n → Tr Q) (i : Fin n) (A : Tr Q) (j : Threshold Q) (b : ℕ) :
    late (put w i A) i j b = late w i j b := by
  ext p
  rw [mem_late, mem_late, scanRank_put, and_congr_right_iff]
  intro hp
  by_cases h : scanRank w i (p.val + 1) < j.val + 2
  · have h' : scanRank (put w i A) i (p.val + 1) < j.val + 2 := by rwa [scanRank_put]
    have he : put w i A p = w p := ite_eq_right (ne_of_gt hp)
    rw [tail_hit _ j hp h', tail_hit _ j hp h, scanRank_put, he,
      segment_unchanged w i A (Or.inl (Nat.lt_succ_self _))]
  · simp only [h, and_false]

/-- Number of potentially affected marks, consisting of the possible
mark at the edit and the early marks after it. -/
def affected (z : Label Q) (j : Threshold Q) (u : Tr Q) : ℕ :=
  (if hit z j then 1 else 0) + (summaries z j u).card

theorem residue_split (w : Fin n → Tr Q) {i x : Fin n} (h : i ≤ x) (j : Threshold Q) :
    residue w x j =
      ((marks w j i.val).card : Residue Q) + (late w i j (x.val + 1)).card +
      (affected (label w i) j (run (segment w (i.val + 1) (x.val + 1))) : Residue Q) := by
  have hi : i.val < x.val + 1 := Nat.lt_succ_of_le h
  rw [residue, marks_split w i j hi, marks_succ, early_card w i j hi, affected,
    Nat.add_assoc (marks w j i.val).card, Nat.cast_add, Nat.cast_add, add_right_comm]

/-- The strict sides at the edited position do not change. -/
def write (z : Label Q) (A : Tr Q) : Label Q :=
  ⟨A, z.L, z.R⟩

theorem write_label (w : Fin n → Tr Q) (i : Fin n) (A : Tr Q) :
    write (label w i) A = label (put w i A) i :=
  splice_eq w i A (fun _ => false)

/-- The finite calculation for an output at or after the edit. The
argument `u` is the product after the edit slot through the output slot. -/
def adjust (old : Residue Q) (z : Label Q) (A u : Tr Q) (j : Threshold Q) : Residue Q :=
  old - (affected z j u : Residue Q) + (affected (write z A) j u : Residue Q)

theorem adjust_eq (w : Fin n → Tr Q) {i x : Fin n} (h : i ≤ x) (A : Tr Q)
    (j : Threshold Q) :
    adjust (residue w x j) (label w i) A (run (segment w (i.val + 1) (x.val + 1))) j =
      residue (put w i A) x j := by
  rw [adjust, write_label, residue_split w h, residue_split (put w i A) h,
    marks_unchanged _ _ _ _ le_rfl, late_put,
    segment_unchanged w i A (Or.inl (Nat.lt_succ_self _)), add_sub_cancel_right]

theorem residue_lt (w : Fin n → Tr Q) {x i : Fin n} (h : x < i) (A : Tr Q)
    (j : Threshold Q) : residue w x j = residue (put w i A) x j := by
  rw [residue, residue, marks_unchanged w i A j (show x.val + 1 ≤ i.val from h)]

theorem residue_start (x : Fin n) (j : Threshold Q) :
    residue (fun _ => id) x j = 0 := by
  have he : marks (fun _ : Fin n => id) j (x.val + 1) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro p hp
    have h := (mem_marks.mp hp).2
    rw [label_start] at h
    simp only [hit, startLabel, thenT_id, rk_id] at h
    exact Nat.not_lt_of_le (threshold_le j) h
  rw [residue, he, Finset.card_empty, Nat.cast_zero]

end UnaryDyn.OneWitness

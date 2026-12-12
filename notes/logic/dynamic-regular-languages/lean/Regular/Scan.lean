module

public import Regular.Rank

/-!
The seeded summaries for the two directions of a word. A seed is carried
through the rank tests but is excluded from the returned transformation.
All functions are total, including on seeds already below the threshold.
-/

@[expose] public section

namespace UnaryDyn

noncomputable section

variable {Q : Type} [Fintype Q]

/-- Product of the longest feasible prefix, scanning from the left. -/
def right (r : ℕ) (f : Tr Q) : List (Tr Q) → Tr Q
  | [] => id
  | A :: w =>
    if r ≤ rk (thenT f A) then thenT A (right r (thenT f A) w) else id

def reverseScan (r : ℕ) (f : Tr Q) : List (Tr Q) → Tr Q
  | [] => id
  | A :: w =>
    if r ≤ rk (thenT A f) then thenT (reverseScan r (thenT A f) w) A else id

/-- Product of the longest feasible suffix, scanning from the right. -/
def left (r : ℕ) (f : Tr Q) (w : List (Tr Q)) : Tr Q :=
  reverseScan r f w.reverse

@[simp] theorem right_nil (r : ℕ) (f : Tr Q) : right r f [] = id := rfl

@[simp] theorem left_nil (r : ℕ) (f : Tr Q) : left r f [] = id := rfl

theorem right_cons (r : ℕ) (f A : Tr Q) (w : List (Tr Q)) :
    right r f (A :: w) =
      if r ≤ rk (thenT f A) then thenT A (right r (thenT f A) w) else id := rfl

theorem left_snoc (r : ℕ) (f A : Tr Q) (w : List (Tr Q)) :
    left r f (w ++ [A]) =
      if r ≤ rk (thenT A f) then thenT (left r (thenT A f) w) A else id := by
  rw [left, List.reverse_append]
  rfl

omit [Fintype Q] in
theorem run_snoc (A : Tr Q) (w : List (Tr Q)) :
    run (w ++ [A]) = thenT (run w) A := by rw [run_append]; rfl

/-! A feasible initial segment can be absorbed into the seed. -/

theorem right_high (r : ℕ) (f : Tr Q) (v w : List (Tr Q))
    (h : r ≤ rk (thenT f (run v))) :
    right r f (v ++ w) = thenT (run v) (right r (thenT f (run v)) w) := by
  induction v generalizing f with
  | nil => rfl
  | cons A v ih =>
    have hA : r ≤ rk (thenT f A) := h.trans (rk_thenT_le_left (thenT f A) (run v))
    rw [List.cons_append, right_cons, ite_eq_left hA, ih (thenT f A) h]
    rfl

theorem left_high (r : ℕ) (f : Tr Q) (u v : List (Tr Q))
    (h : r ≤ rk (thenT (run v) f)) :
    left r f (u ++ v) = thenT (left r (thenT (run v) f) u) (run v) := by
  induction v using List.reverseRecOn generalizing f with
  | nil => rw [List.append_nil]; rfl
  | append_singleton v A ih =>
    rw [run_snoc] at h
    have hA : r ≤ rk (thenT A f) := h.trans (rk_thenT_le_right (run v) (thenT A f))
    rw [← List.append_assoc, left_snoc, ite_eq_left hA, ih (thenT A f) h, run_snoc]
    rfl

/-! If the cutoff already occurs in one part, the rest cannot change it. -/

theorem right_low (r : ℕ) (f : Tr Q) (v w : List (Tr Q))
    (h : rk (thenT f (run v)) < r) :
    right r f (v ++ w) = right r f v := by
  induction v generalizing f with
  | nil =>
    cases w with
    | nil => rfl
    | cons A w =>
      have hA : rk (thenT f A) < r := lt_of_le_of_lt (rk_thenT_le_left f A) h
      rw [List.nil_append, right_cons, ite_eq_right (Nat.not_le.mpr hA), right_nil]
  | cons A v ih =>
    rw [List.cons_append, right_cons, right_cons r f A v, ih (thenT f A) h]

theorem left_low (r : ℕ) (f : Tr Q) (u v : List (Tr Q))
    (h : rk (thenT (run v) f) < r) :
    left r f (u ++ v) = left r f v := by
  induction v using List.reverseRecOn generalizing f with
  | nil =>
    rw [List.append_nil]
    cases u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u A =>
      have hA : rk (thenT A f) < r := lt_of_le_of_lt (rk_thenT_le_right A f) h
      rw [left_snoc, ite_eq_right (Nat.not_le.mpr hA), left_nil]
  | append_singleton v A ih =>
    rw [run_snoc] at h
    rw [← List.append_assoc, left_snoc, left_snoc r f A v, ih (thenT A f) h]

theorem right_valid (r : ℕ) (f : Tr Q) (w : List (Tr Q)) (h : r ≤ rk f) :
    r ≤ rk (thenT f (right r f w)) := by
  induction w generalizing f with
  | nil => exact h
  | cons A w ih =>
    rw [right_cons]
    split
    · exact ih _ ‹_›
    · exact h

theorem left_valid (r : ℕ) (f : Tr Q) (w : List (Tr Q)) (h : r ≤ rk f) :
    r ≤ rk (thenT (left r f w) f) := by
  induction w using List.reverseRecOn generalizing f with
  | nil => exact h
  | append_singleton w A ih =>
    rw [left_snoc]
    split
    · exact ih _ ‹_›
    · exact h

theorem right_full (r : ℕ) (f : Tr Q) (w : List (Tr Q))
    (h : r ≤ rk (thenT f (run w))) : right r f w = run w := by
  simpa only [List.append_nil, right_nil, thenT_id] using right_high r f w [] h

theorem left_full (r : ℕ) (f : Tr Q) (w : List (Tr Q))
    (h : r ≤ rk (thenT (run w) f)) : left r f w = run w := by
  simpa only [List.nil_append, left_nil, id_thenT] using left_high r f [] w h

theorem right_one [Nonempty Q] (w : List (Tr Q)) : right 1 id w = run w :=
  right_full 1 id w (rk_pos _)

theorem left_one [Nonempty Q] (w : List (Tr Q)) : left 1 id w = run w :=
  left_full 1 id w (rk_pos _)

theorem right_all_id (r : ℕ) (f : Tr Q) (w : List (Tr Q))
    (h : ∀ A ∈ w, A = id) : right r f w = id := by
  by_cases hr : r ≤ rk f
  · rw [right_full, run_all_id w h]
    rw [run_all_id w h]
    exact hr
  · exact right_low r f [] w (Nat.not_le.mp hr)

theorem left_all_id (r : ℕ) (f : Tr Q) (w : List (Tr Q))
    (h : ∀ A ∈ w, A = id) : left r f w = id := by
  by_cases hr : r ≤ rk f
  · rw [left_full, run_all_id w h]
    rw [run_all_id w h]
    exact hr
  · simpa only [List.append_nil, left_nil] using left_low r f w [] (Nat.not_le.mp hr)

/-! Detect visited ranks, including when one symbol skips several ranks. -/

theorem right_prefix (r : ℕ) (f : Tr Q) (w : List (Tr Q)) :
    ∃ vs ws, w = vs ++ ws ∧ right r f w = run vs := by
  induction w generalizing f with
  | nil => exact ⟨[], [], rfl, rfl⟩
  | cons A w ih =>
    rw [right_cons]
    split
    · obtain ⟨vs, ws, h, e⟩ := ih (thenT f A)
      exact ⟨A :: vs, ws, by rw [h, List.cons_append], by rw [e, run_cons]⟩
    · exact ⟨[], A :: w, rfl, rfl⟩

theorem right_visit (r : ℕ) (w : List (Tr Q)) :
    rk (right r id w) = r ↔ ∃ vs ws, w = vs ++ ws ∧ rk (run vs) = r := by
  constructor
  · intro h
    obtain ⟨vs, ws, hsplit, e⟩ := right_prefix r id w
    exact ⟨vs, ws, hsplit, e ▸ h⟩
  · rintro ⟨vs, ws, rfl, h⟩
    rw [right_high r id vs ws h.ge]
    exact le_antisymm ((rk_thenT_le_left _ _).trans h.le)
      (right_valid r (run vs) ws h.ge)

/-- At rank r the longest qualifying suffix includes the entire interval.
Its image is therefore a subset of the interval image, of the same size. -/
theorem im_left_rank {r : ℕ} (u v : List (Tr Q)) (h : rk (run v) = r) :
    im (left r id (u ++ v)) = im (run v) := by
  rw [left_high r id u v h.ge]
  exact im_thenT_eq (h.le.trans (left_valid r (run v) u h.ge))

theorem marker_iff {r : ℕ} (u v : List (Tr Q)) (A : Tr Q) (h : rk (run v) = r) :
    rk (thenT (left r id (u ++ v)) A) < r ↔ rk (thenT (run v) A) < r := by
  rw [rk_congr_thenT (im_left_rank u v h)]

/-- Equal seed images give identical decisions throughout the right scan. -/
theorem right_congr {f g : Tr Q} (r : ℕ) (w : List (Tr Q)) (h : im f = im g) :
    right r f w = right r g w := by
  induction w generalizing f g with
  | nil => rfl
  | cons A w ih =>
    rw [right_cons, right_cons r g, rk_congr_thenT h A, ih (im_congr_thenT h A)]

/-- Recover an interval from its two endpoint summaries at its known rank.
The conditional computes the continuation beginning at the right endpoint. -/
def recover (r : ℕ) (head tail A : Tr Q) (extend : Tr Q → Tr Q) : Tr Q :=
  undo head tail (if r ≤ rk (thenT tail A) then thenT A (extend (thenT tail A)) else id)

theorem recover_eq {r : ℕ} (u v w : List (Tr Q)) (A : Tr Q) (h : rk (run v) = r) :
    recover r (right r id (v ++ A :: w)) (left r id (u ++ v)) A
      (fun f => right r f w) = run v := by
  have hi := im_left_rank u v h
  rw [recover, right_high r id v (A :: w) h.ge, id_thenT,
    ← right_cons, right_congr r _ hi]
  exact undo_eq hi (le_antisymm (rk_thenT_le_left _ _)
    (h.le.trans (right_valid r (run v) (A :: w) h.ge)))

/-! Finite splice rules for replacing B by A in a single slot. -/

def spliceRight (r : ℕ) (f old mid A : Tr Q) (extend : Tr Q → Tr Q) : Tr Q :=
  if r ≤ rk (thenT f mid) then
    if r ≤ rk (thenT (thenT f mid) A) then
      thenT (thenT mid A) (extend (thenT (thenT f mid) A))
    else mid
  else old

def spliceLeft (r : ℕ) (f old mid A : Tr Q) (extend : Tr Q → Tr Q) : Tr Q :=
  if r ≤ rk (thenT mid f) then
    if r ≤ rk (thenT A (thenT mid f)) then
      thenT (extend (thenT A (thenT mid f))) (thenT A mid)
    else mid
  else old

theorem right_splice (r : ℕ) (f B A : Tr Q) (v w : List (Tr Q)) :
    right r f (v ++ A :: w) =
      spliceRight r f (right r f (v ++ B :: w)) (run v) A (fun g => right r g w) := by
  rw [spliceRight]
  split
  next h =>
    rw [right_high r f v _ h, right_cons]
    split <;> rfl
  next h =>
    rw [right_low r f v _ (Nat.not_le.mp h), right_low r f v _ (Nat.not_le.mp h)]

theorem left_splice (r : ℕ) (f B A : Tr Q) (u v : List (Tr Q)) :
    left r f (u ++ A :: v) =
      spliceLeft r f (left r f (u ++ B :: v)) (run v) A (fun g => left r g u) := by
  have chunk (X : Tr Q) : u ++ X :: v = (u ++ [X]) ++ v := by
    rw [List.append_assoc, List.singleton_append]
  rw [spliceLeft, chunk A, chunk B]
  split
  next h =>
    rw [left_high r f _ v h, left_snoc]
    split <;> rfl
  next h =>
    rw [left_low r f _ v (Nat.not_le.mp h), left_low r f _ v (Nat.not_le.mp h)]

end

end UnaryDyn

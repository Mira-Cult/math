module

public import Regular.Labels
public import Regular.Words

/-!
# The finite local update rule

The machine uses old labels and order alone. Each test is a threshold
comparison for the interval between the edited slot and the output slot.
Both orientations use the same block of witness variables.
-/

@[expose] public section

noncomputable section

namespace UnaryDyn

variable {Q α : Type} [Fintype Q] {n : ℕ}

/-- The two orientations splice on opposite sides of the edited letter. -/
def splice (zx zi : Label Q) (o : Ordering) (A : Tr Q) (e : Threshold Q → Bool) : Label Q :=
  match o with
  | .lt => ⟨zx.letter, zx.L, fun r f =>
      spliceRight r.val f (zx.R r f) (interval zx zi e) A (zi.R r)⟩
  | .eq => ⟨A, zx.L, zx.R⟩
  | .gt => ⟨zx.letter, (fun r f =>
      spliceLeft r.val f (zx.L r f) (interval zi zx e) A (zi.L r)), zx.R⟩

theorem splice_eq (w : Fin n → Tr Q) (i : Fin n) (A : Tr Q) (e : Threshold Q → Bool) :
    splice (label w i) (label w i) .eq A e = label (put w i A) i := by
  simp only [splice, label, put_same,
    segment_unchanged w i A (Or.inr (le_refl i.val)),
    segment_unchanged w i A (Or.inl (Nat.lt_succ_self i.val))]

theorem splice_lt [Nonempty Q] (w : Fin n → Tr Q) {x i : Fin n} (h : x < i)
    (A : Tr Q) (e : Threshold Q → Bool)
    (he : ∀ j, e j = true ↔ scanRank w x i.val < j.val + 2) :
    splice (label w x) (label w i) .lt A e = label (put w i A) x := by
  have hx : x.val + 1 ≤ i.val := h
  simp only [splice, interval_eq w h e he]
  apply Label.ext
  · exact (ite_eq_right (ne_of_lt h)).symm
  · funext r f
    simp only [label, segment_unchanged w i A (Or.inr (Nat.le_of_lt h))]
  · funext r f
    simp only [label, segment_put w i A hx i.isLt, segment_at w i hx i.isLt]
    exact (right_splice _ _ _ _ _ _).symm

theorem splice_gt [Nonempty Q] (w : Fin n → Tr Q) {x i : Fin n} (h : i < x)
    (A : Tr Q) (e : Threshold Q → Bool)
    (he : ∀ j, e j = true ↔ scanRank w i x.val < j.val + 2) :
    splice (label w x) (label w i) .gt A e = label (put w i A) x := by
  have hi : i.val < x.val := h
  simp only [splice, interval_eq w h e he]
  apply Label.ext
  · exact (ite_eq_right (ne_of_gt h)).symm
  · funext r f
    simp only [label, segment_put w i A (Nat.zero_le _) hi, segment_at w i (Nat.zero_le _) hi]
    exact (left_splice _ _ _ _ _ _).symm
  · funext r f
    simp only [label, segment_unchanged w i A (Or.inl (Nat.lt_succ_of_lt hi))]

/-- Interpret the order tests of the lower endpoint, upper endpoint, and
witnesses using the finite comparison table provided to the matrix. -/
def thresholdTest (j : Threshold Q) (o : Ordering) (zx zi : Label Q)
    (p : Threshold Q → Label Q)
    (lt : Var (Fintype.card Q - 1) → Var (Fintype.card Q - 1) → Prop) : Prop :=
  let atWitness := fun s => hit (p s) s
  let ordered := fun t s => lt (.inr t) (.inr s)
  match o with
  | .lt => markerMatrix j (visited zx) atWitness (fun s => lt (.inl false) (.inr s))
      (fun s => lt (.inr s) (.inl true)) ordered
  | .eq => False
  | .gt => markerMatrix j (visited zi) atWitness (fun s => lt (.inl true) (.inr s))
      (fun s => lt (.inr s) (.inl false)) ordered

/-- The old strict prefix, the written letter, then the old strict suffix. -/
def whole (z : Label Q) (A : Tr Q) : Tr Q :=
  thenT (z.L (cutoff Q 1) id) (thenT A (z.R (cutoff Q 1) id))

open scoped Classical in
/-- The fixed finite rule for a DFA, before compiling into unary predicate syntax. -/
def rule (M : DFA α Q) :
    Machine (Option α) (Label Q) (Threshold Q) (Fintype.card Q - 1) where
  initial := startLabel Q
  initAnswer := decide (M.start ∈ M.accept)
  ans s z := decide (whole z (action M s) M.start ∈ M.accept)
  D zx zi o s e := splice zx zi o (action M s) e
  tests j _ := thresholdTest j

theorem rule_correct (M : DFA α Q) (w : Fin n → Tr Q) (x i : Fin n) (s : Option α) :
    (rule M).D (label w x) (label w i) (cmp x i) s
      ((rule M).testBits (label w) x i s) = label (put w i (action M s)) x := by
  let : Nonempty Q := ⟨M.start⟩
  change splice _ _ _ _ _ = _
  rcases lt_trichotomy x i with h | h | h
  · have hc : cmp x i = .lt := by simp [cmp, h]
    rw [hc]
    apply splice_lt w h
    intro j
    rw [Machine.testBits_eq_true, hc]
    exact (scanRank_lt_iff w h j).symm
  · subst x
    rw [show cmp i i = .eq by simp [cmp]]
    exact splice_eq w _ _ _
  · have hc : cmp x i = .gt := by simp [cmp, h, not_lt_of_gt h]
    rw [hc]
    apply splice_gt w h
    intro j
    rw [Machine.testBits_eq_true, hc]
    exact (scanRank_lt_iff w h j).symm

theorem rule_answer (M : DFA α Q) (w : Fin n → Option α) (i : Fin n) (s : Option α) :
    (rule M).ans s (label (action M ∘ w) i) = true ↔ word (put w i s) ∈ M.accepts := by
  let : Nonempty Q := ⟨M.start⟩
  classical
  have hd : 1 ≤ Fintype.card Q := Fintype.card_pos
  simp only [rule]
  rw [decide_eq_true_iff, DFA.mem_accepts, eval_put]
  simp only [whole, label, cutoff_val hd, left_one, right_one]

end UnaryDyn

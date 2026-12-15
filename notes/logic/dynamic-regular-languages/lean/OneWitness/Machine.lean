module

public import OneWitness.Edit

/-!
# Finite machine for one-witness updates

The decoder extends the splice rule of `Regular.Update` by updating
residues. All its arguments are finite and independent of domain size.
Each threshold test uses one slot between the endpoints, in either
orientation. The decoder receives all test results simultaneously.
-/

@[expose] public section

noncomputable section

namespace UnaryDyn.OneWitness

/-- Each position carries the original logical label together with
one prefix count modulo the state count plus one for each threshold. -/
@[ext] structure Extended (Q : Type) [Fintype Q] where
  base : Label Q
  counts : Threshold Q → Residue Q

variable {Q α : Type} [Fintype Q] {n : ℕ}

instance : Finite (Extended Q) := by
  classical
  apply Finite.of_injective (fun z : Extended Q => (z.base, z.counts))
  intro z y h
  exact Extended.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- Intended value of the decoded bits. -/
def extended (w : Fin n → Tr Q) (x : Fin n) : Extended Q :=
  ⟨label w x, residue w x⟩

/-- The same witness variable is used for both orientations. -/
def test (j : Threshold Q) (o : Ordering) (zx zi : Extended Q)
    (p : Fin 1 → Extended Q) (lt : Var 1 → Var 1 → Prop) : Prop :=
  let qualifies := fun z : Extended Q => hit (p 0).base j ∧
    (p 0).counts j = z.counts j + (ordinal z.base j : Residue Q)
  match o with
  | .lt => lt (.inl false) (.inr 0) ∧ lt (.inr 0) (.inl true) ∧ qualifies zx
  | .eq => False
  | .gt => lt (.inl true) (.inr 0) ∧ lt (.inr 0) (.inl false) ∧ qualifies zi

/-- Reuse the open-interval product from the splice for the counter update.
The product after the edit through the output is empty at equality. -/
def update (zx zi : Extended Q) (o : Ordering) (A : Tr Q) (e : Threshold Q → Bool) :
    Extended Q where
  base := splice zx.base zi.base o A e
  counts := match o with
    | .lt => zx.counts
    | .eq => fun j => adjust (zx.counts j) zi.base A id j
    | .gt => fun j => adjust (zx.counts j) zi.base A
        (thenT (interval zi.base zx.base e) zx.base.letter) j

/-- Only the logical label and the test matrix change. The answer reads
the original label field at the edit as in the many-witness construction. -/
def machine (M : DFA α Q) :
    Machine (Option α) (Extended Q) (Threshold Q) 1 where
  initial := ⟨startLabel Q, fun _ => 0⟩
  initAnswer := (rule M).initAnswer
  ans s z := (rule M).ans s z.base
  D zx zi o s e := update zx zi o (action M s) e
  tests j _ := test j

theorem extended_start (M : DFA α Q) (x : Fin n) :
    extended (fun _ => id) x = (machine M).initial :=
  Extended.ext (label_start x) (funext (residue_start x))

theorem test_lt [Nonempty Q] (M : DFA α Q) (w : Fin n → Tr Q) {x i : Fin n}
    (h : x < i) (s : Option α) (j : Threshold Q) :
    (machine M).testBits (extended w) x i s j = true ↔ scanRank w x i.val < j.val + 2 := by
  rw [Machine.testBits_eq_true, show cmp x i = .lt by simp [cmp, h],
    scanRank_lt_iff_residue w h j]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p 0, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨fun _ => p, hp⟩

theorem test_gt [Nonempty Q] (M : DFA α Q) (w : Fin n → Tr Q) {x i : Fin n}
    (h : i < x) (s : Option α) (j : Threshold Q) :
    (machine M).testBits (extended w) x i s j = true ↔ scanRank w i x.val < j.val + 2 := by
  rw [Machine.testBits_eq_true, show cmp x i = .gt by simp [cmp, h, not_lt_of_gt h],
    scanRank_lt_iff_residue w h j]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p 0, hp⟩
  · rintro ⟨p, hp⟩
    exact ⟨fun _ => p, hp⟩

theorem update_correct (M : DFA α Q) (w : Fin n → Tr Q) (x i : Fin n) (s : Option α) :
    (machine M).D (extended w x) (extended w i) (cmp x i) s
      ((machine M).testBits (extended w) x i s) =
      extended (put w i (action M s)) x := by
  let : Nonempty Q := ⟨M.start⟩
  change update _ _ _ _ _ = _
  rcases lt_trichotomy x i with h | h | h
  · rw [show cmp x i = .lt by simp [cmp, h]]
    apply Extended.ext
    · exact splice_lt w h _ _ (test_lt M w h s)
    · exact funext (residue_lt w h _)
  · subst x
    rw [show cmp i i = .eq by simp [cmp]]
    apply Extended.ext
    · exact write_label w i _
    · funext j
      have h := adjust_eq w (show i ≤ i from le_rfl) (action M s) j
      rw [segment_self, run_nil] at h
      exact h
  · rw [show cmp x i = .gt by simp [cmp, h, not_lt_of_gt h]]
    have ht := test_gt M w h s
    apply Extended.ext
    · exact splice_gt w h _ _ ht
    · funext j
      change adjust (residue w x j) (label w i) (action M s)
        (thenT (interval (label w i) (label w x) _) (w x)) j = _
      have hadj := adjust_eq w h.le (action M s) j
      rw [segment_split w (show i.val + 1 ≤ x.val from h) (Nat.le_succ _),
        segment_single, run_snoc] at hadj
      rw [interval_eq w h _ ht]
      exact hadj

theorem answer_correct (M : DFA α Q) (w : Fin n → Option α) (i : Fin n) (s : Option α) :
    (machine M).ans s (extended (action M ∘ w) i) = true ↔ word (put w i s) ∈ M.accepts :=
  rule_answer M w i s

end UnaryDyn.OneWitness

module

public import Regular.Avoid
public import Mathlib.Data.Finset.Card

/-!
# A word separating the language without double letters

We tag every `a` (true) by zero. Each block of `b`s (false) has a
different positive tag, so one tag test deletes just that whole block.
-/

@[expose] public section

namespace UnaryDyn

/-- A leading `a` followed by the indicated number of tagged `b^e a` blocks. -/
def separatingBlocks (e : ℕ) : ℕ → List (ℕ × Bool)
  | 0 => [(0, true)]
  | n + 1 => (0, true) :: (List.replicate e (n + 1, false) ++ separatingBlocks e n)

/-- The tagged word `a (b^e a)^(k+1)`, with block tags decreasing to one. -/
def separatingWord (e k : ℕ) : List (ℕ × Bool) := separatingBlocks e (k + 1)

private theorem prepend_false (e : ℕ) (l : List Bool) (h : ¬ [true, true] <:+: l) :
    ¬ [true, true] <:+: List.replicate e false ++ l := by
  induction e with
  | zero => exact h
  | succ e ih =>
    simp [List.replicate_succ, List.infix_cons_iff, List.cons_prefix_cons, ih]

private theorem blocks_good (e n : ℕ) (he : 0 < e) :
    ¬ [true, true] <:+: (separatingBlocks e n).map Prod.snd := by
  induction n with
  | zero => simp [separatingBlocks, List.infix_cons_iff, List.cons_prefix_cons]
  | succ n ih =>
    simp only [separatingBlocks, List.map_cons, List.map_append, List.map_replicate,
      List.infix_cons_iff, List.cons_prefix_cons]
    have h := prepend_false e _ ih
    rcases e with _ | e
    · omega
    · simpa [List.replicate_succ, List.cons_prefix_cons] using h

theorem separating_good (e k : ℕ) (he : 0 < e) :
    (separatingWord e k).map Prod.snd ∈ avoidsDouble true :=
  blocks_good e (k + 1) he

private theorem tag_bound {e n : ℕ} {p : ℕ × Bool} (hp : p ∈ separatingBlocks e n) : p.1 ≤ n := by
  induction n with
  | zero =>
    simp [separatingBlocks] at hp
    simp [hp]
  | succ n ih =>
    simp only [separatingBlocks, List.mem_cons, List.mem_append] at hp
    rcases hp with rfl | h | h
    · exact Nat.zero_le _
    · rw [List.eq_of_mem_replicate h]
    · exact Nat.le_succ_of_le (ih h)

private theorem split_blocks (e n j : ℕ) (hj : 0 < j) (hjn : j ≤ n) :
    ∃ u t : List (ℕ × Bool), separatingBlocks e n = u ++ List.replicate e (j, false) ++ t ∧
      (∀ p ∈ u, p.1 ≠ j) ∧ (∀ p ∈ t, p.1 ≠ j) ∧
      [true, true] <:+: (u ++ t).map Prod.snd := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : j = n + 1
    · subst j
      refine ⟨[(0, true)], separatingBlocks e n, rfl, ?_, ?_, ?_⟩
      · simp
      · intro p hp
        have := tag_bound hp
        omega
      · have first : ∃ v, separatingBlocks e n = (0, true) :: v := by
          cases n <;> exact ⟨_, rfl⟩
        obtain ⟨v, hv⟩ := first
        rw [hv]
        exact ⟨[], v.map Prod.snd, rfl⟩
    · obtain ⟨u, t, hsplit, hu, ht, hdouble⟩ := ih (by omega)
      let l := (0, true) :: List.replicate e (n + 1, false)
      refine ⟨l ++ u, t, ?_, ?_, ht, ?_⟩
      · simp [l, separatingBlocks, hsplit, List.append_assoc]
      · intro p hp
        simp only [l, List.mem_append, List.mem_cons] at hp
        rcases hp with (rfl | hm) | hm
        · exact Nat.ne_of_lt hj
        · rw [List.eq_of_mem_replicate hm]
          exact Ne.symm h
        · exact hu p hm
      · rw [List.append_assoc, List.map_append]
        exact hdouble.trans List.infix_append_right

/-- Protecting at most `k` tags leaves a deletable block between two `a`s. -/
theorem separating_bad (e k : ℕ) (he : 0 < e) (S : Finset ℕ) (hS : S.card ≤ k) :
    ∃ (u t : List (ℕ × Bool)) (j : ℕ) (keep : ℕ → Bool),
      separatingWord e k = u ++ List.replicate e (j, false) ++ t ∧
      (∀ i ∈ S, keep i = true) ∧
      (∀ p ∈ u, keep p.1 = true) ∧ keep j = false ∧
      (∀ p ∈ t, keep p.1 = true) ∧ (u ++ t).map Prod.snd ∉ avoidsDouble true := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hcard : (insert 0 S).card < (Finset.range (k + 2)).card := by
    rw [Finset.card_range]
    have := Finset.card_insert_le 0 S
    omega
  obtain ⟨j, hj, hmem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [Finset.mem_range] at hj
  simp only [Finset.mem_insert, not_or] at hmem
  obtain ⟨u, t, hsplit, hu, ht, hdouble⟩ := split_blocks (m + 1) (k + 1) j (by omega) (by omega)
  refine ⟨u, t, j, fun i => decide (i ≠ j), hsplit, ?_, ?_, by simp, ?_, ?_⟩
  · intro i hi
    exact decide_eq_true (fun hij => hmem.2 (hij ▸ hi))
  · exact fun p hp => decide_eq_true (hu p hp)
  · exact fun p hp => decide_eq_true (ht p hp)
  · exact fun havoid => havoid hdouble

end UnaryDyn

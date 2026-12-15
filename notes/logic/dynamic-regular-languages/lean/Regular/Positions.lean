module

public import Mathlib.Data.List.OfFn

/-!
# Positions, open intervals and single-slot edits

We number the domain from zero. Natural numbers index **cuts** in the proof.
Only the order of positions will be accessible in the update formulas.
-/

@[expose] public section

namespace UnaryDyn

variable {n : ℕ} {β γ : Type}

/-- One overwrite. In the input alphabet `Option α`, `none` means erasure. -/
def put (w : Fin n → β) (i : Fin n) (A : β) : Fin n → β :=
  fun j => if j = i then A else w j

@[simp] theorem put_same (w : Fin n → β) (i : Fin n) (A : β) :
    put w i A i = A := ite_eq_left rfl

theorem map_put (f : β → γ) (w : Fin n → β) (i : Fin n) (A : β) :
    f ∘ put w i A = put (f ∘ w) i (f A) := by
  funext j
  by_cases h : j = i <;> simp [put, h]

/-- Read all slots between cuts `lo` (inclusive) and `hi` (exclusive). -/
def segment (w : Fin n → β) (lo hi : ℕ) : List β :=
  ((List.ofFn w).drop lo).take (hi - lo)

theorem segment_length (w : Fin n → β) (lo hi : ℕ) (h : hi ≤ n) :
    (segment w lo hi).length = hi - lo := by
  simp only [segment, List.length_take, List.length_drop, List.length_ofFn]
  omega

@[simp] theorem segment_self (w : Fin n → β) (i : ℕ) : segment w i i = [] := by
  simp [segment]

@[simp] theorem segment_full (w : Fin n → β) : segment w 0 n = List.ofFn w := by
  simp only [segment, List.drop_zero, Nat.sub_zero]
  exact List.take_of_length_le (by simp)

theorem segment_split (w : Fin n → β) {lo mid hi : ℕ} (h : lo ≤ mid) (g : mid ≤ hi) :
    segment w lo hi = segment w lo mid ++ segment w mid hi := by
  unfold segment
  rw [show hi - lo = mid - lo + (hi - mid) by omega, List.take_add,
    List.drop_drop, Nat.add_sub_of_le h]

theorem segment_single (w : Fin n → β) (i : Fin n) :
    segment w i (i.val + 1) = [w i] := by
  apply List.ext_getElem
  · rw [segment_length w _ _ i.isLt]
    simp
  · intro j _ h
    have : j = 0 := by simpa using h
    subst j
    simp [segment]

theorem segment_at (w : Fin n → β) (i : Fin n) {lo hi : ℕ}
    (h : lo ≤ i.val) (g : i.val < hi) :
    segment w lo hi = segment w lo i ++ w i :: segment w (i.val + 1) hi := by
  rw [segment_split w h (Nat.le_of_lt g), segment_split w (Nat.le_succ i.val) g,
    segment_single, List.singleton_append]

theorem segment_congr {w v : Fin n → β} {lo hi : ℕ}
    (h : ∀ j : Fin n, lo ≤ j.val → j.val < hi → w j = v j) :
    segment w lo hi = segment v lo hi := by
  unfold segment
  apply List.ext_getElem
  · simp
  · intro j h₁ _
    simp only [List.length_take, List.length_drop, List.length_ofFn] at h₁
    rw [List.getElem_take, List.getElem_take, List.getElem_drop, List.getElem_drop,
      List.getElem_ofFn, List.getElem_ofFn]
    apply h <;> simp only <;> omega

theorem segment_unchanged (w : Fin n → β) (i : Fin n) (A : β) {lo hi : ℕ}
    (h : i.val < lo ∨ hi ≤ i.val) :
    segment (put w i A) lo hi = segment w lo hi := by
  apply segment_congr
  intro j hj hj'
  exact ite_eq_right (by intro hji; subst j; omega)

theorem segment_put (w : Fin n → β) (i : Fin n) (A : β) {lo hi : ℕ}
    (h : lo ≤ i.val) (g : i.val < hi) :
    segment (put w i A) lo hi = segment w lo i ++ A :: segment w (i.val + 1) hi := by
  rw [segment_at _ i h g, put_same, segment_unchanged w i A (Or.inr le_rfl),
    segment_unchanged w i A (Or.inl (Nat.lt_succ_self _))]

/-- Every prefix of the tail is obtained by choosing a cut, including its endpoints. -/
theorem segment_prefix (w : Fin n → β) {lo : ℕ} (h : lo ≤ n) (P : List β → Prop) :
    (∃ u v, segment w lo n = u ++ v ∧ P u) ↔
      ∃ p, lo ≤ p ∧ p ≤ n ∧ P (segment w lo p) := by
  constructor
  · rintro ⟨u, v, he, hu⟩
    have hl := segment_length w lo n le_rfl
    rw [he, List.length_append] at hl
    refine ⟨lo + u.length, by omega, by omega, ?_⟩
    have hu' : segment w lo (lo + u.length) = u := by
      calc
        _ = (segment w lo n).take u.length := by
          simp only [segment, List.take_take, Nat.add_sub_cancel_left, min_eq_left (show u.length ≤ n - lo by omega)]
        _ = u := by rw [he, List.take_left]
    rwa [hu']
  · rintro ⟨p, hp, hp', hP⟩
    exact ⟨_, _, segment_split w hp hp', hP⟩

theorem mem_const_segment (b : β) {lo hi : ℕ} {a : β}
    (h : a ∈ segment (fun _ : Fin n => b) lo hi) : a = b := by
  obtain ⟨_, ha⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop (List.mem_of_mem_take h))
  exact ha.symm

variable {α : Type}

/-- The current input after a chronological sequence of writes, starting empty. -/
def slotsAfter (edits : List (Fin n × Option α)) : Fin n → Option α :=
  edits.foldl (fun w e => put w e.1 e.2) (fun _ => none)

/-- The represented word ignores empty positions. -/
def word (w : Fin n → Option α) : List α := (List.ofFn w).filterMap id

theorem slotsAfter_snoc (edits : List (Fin n × Option α)) (i : Fin n) (s : Option α) :
    slotsAfter (edits ++ [(i, s)]) = put (slotsAfter edits) i s := by
  simp [slotsAfter]

@[simp] theorem word_empty :
    word (fun _ : Fin n => (none : Option α)) = [] := by
  simp [word]

end UnaryDyn

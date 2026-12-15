import BeeperPA.Main

/-!
# The two blank-tape machines beep infinitely often

These unconditional theorems concern the actual runs from the all-zero tape.
They do not assert that PA proves infinite beeping. Step indices are zero-based:
the event at index `t` occurs on move `t + 1`.
-/

namespace BeeperPA

/-- In the 27-state table, after every cutoff the run takes the marked arm:
state 16 reads 0. A visit to state 16 reading 1 is not a beep. -/
theorem m27_never_stops_beeping (cutoff : Nat) :
    ∃ t : Nat, cutoff < t ∧
      (Spec.run Machine27Marked.M27 t).state = some 16 ∧
      (Spec.run Machine27Marked.M27 t).tape (Spec.run Machine27Marked.M27 t).head = false := by
  obtain ⟨t, ht, hMark⟩ := Main.m27_infinite_marked_beeping.1 (cutoff + 1)
  exact ⟨t, Nat.lt_of_succ_le ht, hMark⟩

/-- In the 28-state table, after every cutoff the run enters beep state 27. -/
theorem m28_never_stops_beeping (cutoff : Nat) :
    ∃ t : Nat, cutoff < t ∧ (Spec.run Machine28State.M28 (t + 1)).state = some 27 := by
  obtain ⟨t, ht, hEnter⟩ := Main.m28_infinite_beeping.1 (cutoff + 1)
  exact ⟨t, Nat.lt_of_succ_le ht, hEnter⟩

#print axioms m27_never_stops_beeping
#print axioms m28_never_stops_beeping

end BeeperPA

import Z2CrownFive165Bridge

namespace Z2CrownFive165Suffix
open Z2RegularTransport Z2CrownFive165Bridge

/-- The only suffix types are blank, required X, and free suffix. -/
private theorem localGuard : ∀ k ∈ [1,7,8], ∀ e ∈ grammar k,
    e.tail ∈ [1,7,8] ∧ e.src ≠ 5 ∧
    (e.src = 2 → e.dst = 2 ∧ e.tail = 7) ∧
    (k = 7 → e.src = 1 ∧ e.dst = 3) := by decide

/-- In any admitted right suffix, at every offset, a logical divider
    is painted 2 and is followed by X painted 3, never an unrelated
    LAST painted 3. This says nothing about the *body* before LAST. -/
theorem dividerThenX {w : Word} (ok : Accept grammar 8 w) (i : Nat) :
    (w i).1 ≠ 5 ∧ ((w i).1 = 2 → (w i).2 = 2 ∧ w (i+1) = (1,3)) := by
  obtain ⟨s,h,step⟩ := ok
  have live (n : Nat) : s n ∈ [1,7,8] := by
    induction n with
    | zero => rw [h]; decide
    | succ k ih => exact (localGuard _ ih _ (step k)).1
  have now := localGuard _ (live i) _ (step i)
  refine ⟨now.2.1, fun eq => ?_⟩
  obtain ⟨paint,next⟩ := now.2.2.1 eq
  have x := (localGuard _ (live (i+1)) _ (step (i+1))).2.2.2 next
  exact ⟨paint,Prod.ext x.1 x.2⟩

end Z2CrownFive165Suffix
#print axioms Z2CrownFive165Suffix.dividerThenX

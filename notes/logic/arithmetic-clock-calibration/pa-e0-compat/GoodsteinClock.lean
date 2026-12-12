import Anchor
import Canonical

open BeeperPA.Ordinal
namespace Aperture.Arrow.Pure.Anchor
open Canonical
abbrev nowAt (n i : Nat) := cnf (i+2) (by omega) (Canonical.run n i)
abbrev guardAt (n : Nat) := height (nowAt n 0).val + 4

theorem boundedRun (n i : Nat) : nowAt n i ≤ nowAt n 0 := by
  induction i with
  | zero => exact E0.le_iff_lt_or_eq.mpr (.inr rfl)
  | succ i ih =>
    by_cases h : Canonical.run n i = 0
    · have endAt : nowAt n (i+1) = 0 := by
        apply Subtype.ext
        change hereditary (i+3) _ (Canonical.run n (i+1)) = .zero
        rw [Canonical.run,h,Canonical.drop,Canonical.shiftZero,Nat.zero_sub,Canonical.zero]
      rw [endAt]; exact E0.zero_le _
    have p : nowAt n (i+1) < nowAt n i := standard i _ (Nat.pos_of_ne_zero h)
    apply E0.le_iff_lt_or_eq.mpr
    rcases E0.le_iff_lt_or_eq.mp ih with k|k
    · exact .inl (E0.lt_trans p k)
    · exact .inl (k ▸ p)

theorem paidRun (n : Nat) (full : Bool) :
    ∃ mark : Nat → Nat,
      (∀ i, KB.valid (block (guardAt n) full) (KB.unpack (mark i))) ∧
      (∀ i, 0 < Canonical.run n i →
        (KB.order (block (guardAt n) full)).lt (mark (i+1)) (mark i)) := by
  obtain ⟨f,hf,cmp⟩ := concreteBelow (nowAt n 0) full
  exact ⟨fun i => f (nowAt n i), fun i => hf _ (boundedRun n i),
    fun i h => (cmp _ _ (boundedRun n (i+1)) (boundedRun n i)).mpr (standard i _ h)⟩


/-- 4 = 2^(2^1); changing 2 to 3 gives 3^3 = 27, then 26.
    The change of *base* preserves the notation; subtraction lowers it. -/
theorem worked :
    shift 2 (by decide) 3 4 = 27 ∧
    Canonical.run 4 1 = 26 ∧
    nowAt 4 0 = E0.tau 3 ∧
    nowAt 4 1 = (E0.omegaPow (E0.ofNat 2) + E0.omegaPow (E0.ofNat 2) +
      E0.omega + E0.omega + E0.ofNat 2) ∧
    nowAt 4 1 < nowAt 4 0 := by decide +kernel

#print axioms worked

#print axioms paidRun
end Aperture.Arrow.Pure.Anchor

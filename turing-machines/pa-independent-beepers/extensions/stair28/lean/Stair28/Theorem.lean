import Stair28.Independence

/-!
# Stair-28: true recurrence, independent of PA

The machine starts on a blank tape in state 0 with head at position 0.
It beeps at tick t when the t-th transition reads blank in state 1.
This file states the conclusions. The exact table is in Literal.lean;
Independence.lean connects its execution to first-order arithmetic.
-/

namespace Stair28

open BeeperPA.Spec.PA

/-- Lean proves that the exact blank-start Stair-28 machine beeps
    infinitely often: every lower bound N has a later marked tick t ≥ N. -/
theorem stair28_beeps_infinitely_often :
    ∀ N : Nat, ∃ t ≥ N, machine.eventSystem.BeepAt t :=
  actual_recurrence

/-- The same theorem written directly in terms of the native run.
    State 1 and the blank ink 0 are the sole marked read. -/
theorem stair28_reads_blank_in_state_one_infinitely_often :
    ∀ N : Nat, ∃ t ≥ N,
      (machine.run t).state = some (1 : State) ∧
        (machine.run t).tape (machine.run t).head = (0 : Ink) := by
  intro N
  obtain ⟨t, ht, mark⟩ := stair28_beeps_infinitely_often N
  exact ⟨t, ht, (event_exactly t).mp mark⟩

/-- First-order arithmetic sentence for that very run:
    “For every N there exists t ≥ N at which Stair-28 beeps.” -/
abbrev stair28BeepsInfinitelyOftenSentence : Form :=
  recurrenceSentence

/-- This sentence expresses the native run claim in the standard natural numbers. -/
theorem stair28_recurrence_sentence_means_infinitely_many_beeps (env : Env) :
    stair28BeepsInfinitelyOftenSentence.holds env ↔
      ∀ N : Nat, ∃ t ≥ N, machine.eventSystem.BeepAt t :=
  recurrence_sentence_exact env

/-- First-order PA has no proof that Stair-28 beeps infinitely often. -/
theorem pa_does_not_prove_stair28_recurrence :
    ¬ Derives stair28BeepsInfinitelyOftenSentence :=
  pa_independent.1

/-- First-order PA has no proof of the negation either. -/
theorem pa_does_not_refute_stair28_recurrence :
    ¬ Derives (.neg stair28BeepsInfinitelyOftenSentence) :=
  pa_independent.2

/-- “PA is consistent” means there is no PA derivation of a contradiction. -/
def PAConsistent : Prop := ¬ Derives Form.bot

/-- From a PA derivation of a contradiction, obtain a PA derivation of p. -/
private theorem pa_proves_anything_from_contradiction
    (h : Derives Form.bot) (p : Form) : Derives p := by
  have step : Derives (.imp (.neg p) (.neg (.eq .zero .zero))) :=
    .mp (.k1 Form.bot (.neg p)) h
  exact .mp (.mp (.k3 (.eq .zero .zero) p) step) (.eqRefl .zero)

/-- External Lean theorem, not an equivalence asserted inside PA:
    PA is consistent iff PA does not prove that Stair-28 beeps infinitely often. -/
theorem pa_consistent_iff_pa_does_not_prove_stair28_recurrence :
    PAConsistent ↔ ¬ Derives stair28BeepsInfinitelyOftenSentence :=
  ⟨fun _ => pa_does_not_prove_stair28_recurrence,
    fun noProof contradiction =>
      noProof (pa_proves_anything_from_contradiction contradiction _)⟩

set_option pp.width 160
#print axioms Stair28.stair28_beeps_infinitely_often
#print axioms Stair28.stair28_reads_blank_in_state_one_infinitely_often
#print axioms Stair28.pa_consistent_iff_pa_does_not_prove_stair28_recurrence
#print axioms Stair28.pa_does_not_refute_stair28_recurrence

end Stair28

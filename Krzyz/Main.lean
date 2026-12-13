module

public import Krzyz.First
public import Krzyz.Published

/-!
# Reduction of the sharp coefficient theorem to the phase construction

The first two parameters name the classical inputs in the notation of
MSUV15. The third is the phase construction from the manuscript.
No hypothesis is needed in degree one.
-/

@[expose] public section
namespace Krzyz

theorem conjecture_of_phase
    (attainment : ∀ n : ℕ, 2 ≤ n → Published.Attainment n)
    (representation : ∀ n : ℕ, 2 ≤ n → Published.Representation n)
    (phase : ∀ n : ℕ, 2 ≤ n → PhaseConstruction n) : Conjecture := by
  intro n hn f hf
  rcases eq_or_lt_of_le hn with he|ht
  · subst n
    exact first hf
  exact conclusion_of_phase hn
    (Published.exists_extremal hn (attainment n ht))
    (Published.represents_maxima hn (representation n ht)) (phase n ht) hf

end Krzyz

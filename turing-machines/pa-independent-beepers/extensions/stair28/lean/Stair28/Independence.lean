import Stair28.Budget
import TMLibPA.PaddedSchedule
import TMLibPA.LineEventBridge

namespace Stair28
open TMLib.Generic
open BeeperPA.Worm BeeperPA.Spec.PA
open TMLibPA

abbrev Event (t : Nat) : Prop := machine.eventSystem.BeepAt t

/-- Exact arithmetic formula at every pretransition clock, produced from
the actual seven-state seven-ink line table, not from the word interpreter
or a clock surrogate. -/
def arithmeticEvent : EventFormula Event :=
  (LineFormula.eventFormula machine rfl).transport (fun t => (machine.eventSystem_beep t).symm)

theorem site_quiet (k : Nat) (hp : isAllZero (siteWord k).reverse = false) :
    ∀ t, siteTime k ≤ t → t < siteTime (k+1) → ¬ Event t := by
  intro t low high seen
  let i := t - siteTime k
  have eq : t=siteTime k+i := by dsimp [i]; omega
  rw [site_step] at high
  have dur : i < (action (siteWord k)).ticks := by dsimp [i]; omega
  rw [eq] at seen
  have m := (site_event k i dur).mp seen
  have z := (action_mark_zero (siteWord k)).mp (by simp [m])
  have yes := (zero_site_semantics _).mpr z
  simp [hp] at yes

theorem site_zeroEvent (k : Nat) (hz : isAllZero (siteWord k).reverse = true) :
    ∃ t, siteTime k≤t ∧ t<siteTime (k+1) ∧ Event t := by
  obtain ⟨z,sp⟩ := (zero_site_semantics _).mp hz
  have marks : (action (siteWord k)).mark=some (z+2) := by simp [action,sp]
  have b := action_mark_bound _ _ marks
  refine ⟨siteTime k+(z+2),by omega,?_,(site_event k (z+2) b).mpr marks⟩
  rw [site_step]
  omega

/-- The reusable proof consumes only authentic local native cut facts. -/
def schedule : PaddedSchedule Event where
  word k := (siteWord k).reverse
  time := siteTime
  raising := site_time_gt
  sizePaid := site_width_clock
  positiveStep := literal_padded_step
  positiveQuiet := site_quiet
  zeroEvent := site_zeroEvent

def paidRestart : schedule.CostedRestart where
  offset := 1
  pad := 1
  coeff := 128
  degree := 3
  restart := by
    intro k hz
    change isAllZero (siteWord k).reverse=true at hz
    obtain ⟨z,sp⟩ := (zero_site_semantics _).mp hz
    have len : (siteWord k).length=z := by rw [split_zero _ _ sp]; simp
    change (action (siteWord k)).word.reverse =
      [(siteWord k).reverse.length+1]++List.replicate 1 0
    simp [action,sp,len]
  stepBudget := by
    intro k
    change siteTime (k+1)≤siteTime k+128*(width (siteWord k)+3)^3
    rw [site_step]
    exact Nat.add_le_add_left (action_ticks_poly _) _

/-- Exact first-order sentence: arbitrarily late actual marked native
pretransitions at the original (q=1, read=0) arm, from true blank. -/
abbrev recurrenceSentence : Form := arithmeticEvent.recurrence

theorem recurrence_closed : recurrenceSentence.freeVars = [] :=
  arithmeticEvent.recurrence_closed

theorem actual_recurrence : Recurs Event := schedule.recurs

theorem actual_super_F_quiet : HasLongQuietIntervals Event :=
  schedule.longQuiet paidRestart.rootBudget_of_costed

theorem recurrence_sentence_exact (env : Env) :
    recurrenceSentence.holds env ↔ Recurs Event :=
  arithmeticEvent.recurrence_exact env

/-- Full Lean-checked first-order PA independence for the original
Stair28 marked recurrence. The refutation direction uses checked external
standard-model PA soundness, not only consistency as a black box. -/
theorem pa_independent : ¬ Derives recurrenceSentence ∧ ¬ Derives (.neg recurrenceSentence) :=
  paidRestart.independent_of_costed arithmeticEvent

#print axioms Stair28.pa_independent
#print axioms Stair28.actual_recurrence

end Stair28

import Stair28.TwoProtectorPositive
import Stair28.Independence

namespace Stair28.TwoProtectorPA
open TMLib.Generic
open TMLibPA BeeperPA.Spec.PA
open TwoProtectorReturn TwoProtectorPositive
set_option autoImplicit false

abbrev Event6 (t : Nat) : Prop := target.eventSystem.BeepAt t

/-- The new event formula is generated from the actual six-state,
six-ink table, not borrowed syntactically from the original. -/
def arithmeticEvent6 : EventFormula Event6 :=
  (LineFormula.eventFormula target rfl).transport (fun t => (target.eventSystem_beep t).symm)

abbrev recurrenceSentence6 : Form := arithmeticEvent6.recurrence

theorem recurrence_closed : recurrenceSentence6.freeVars = [] :=
  arithmeticEvent6.recurrence_closed

theorem actual_recurrence : Recurs Event6 := by
  intro n
  obtain ⟨t,ht,mark⟩ := Stair28.actual_recurrence n
  exact ⟨t,ht,(exact_events t).mpr mark⟩

theorem actual_super_F_quiet : HasLongQuietIntervals Event6 := by
  intro a
  obtain ⟨N,T,positive,large,quiet⟩ := Stair28.actual_super_F_quiet a
  refine ⟨N,T,positive,large,?_⟩
  intro t first last event
  exact quiet t first last ((exact_events t).mp event)

theorem recurrence_sentence_exact (env : Env) :
    recurrenceSentence6.holds env ↔ Recurs Event6 :=
  arithmeticEvent6.recurrence_exact env

/-- This is independence for the target's separately authored
first-order PA sentence, obtained through the actual event quiet
bounds. Semantic equivalence alone is not a proof translation. -/
theorem pa_independent :
    ¬ Derives recurrenceSentence6 ∧ ¬ Derives (.neg recurrenceSentence6) :=
  arithmeticEvent6.independent_of_quiet_and_true actual_super_F_quiet actual_recurrence


private theorem stopped_state (c : Config 6 6 Int)
    (stop : (target.step c).2.stop ≠ none) : (target.step c).1.state = none := by
  cases hs : c.state with
  | none => simp [Machine.step,hs,Tick.stop] at stop
  | some q =>
    cases e : target.transition q (c.tape c.head) with
    | none => simp [Machine.step,hs,e]
    | some arm =>
      cases next : arm.next with
      | none => simp [Machine.step,hs,e,next]
      | some r => simp [Machine.step,hs,e,next,Tick.stop] at stop

private theorem inactive_forever (c : Config 6 6 Int) (h : c.state = none) (n : Nat) :
    (target.advance n c).state = none := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [target.advance_succ_end]
    simp [Machine.step,ih]

private theorem target_run_add (m n : Nat) :
    target.run (m+n) = target.advance n (target.run m) := by
  change target.advance (m+n) target.initial = target.advance n (target.advance m target.initial)
  generalize target.initial = c
  induction m generalizing c with
  | zero => simp [Machine.advance]
  | succ m ih => simpa [Nat.succ_add,Machine.advance] using ih (target.step c).1

/-- Recurrence together with deterministic stopping proves actual
nonhalting; missing arms as well as literal H are excluded from
every native pretransition of the selected blank run. -/
theorem never_stops (t : Nat) : (target.step (target.run t)).2.stop = none := by
  by_cases stop : (target.step (target.run t)).2.stop = none
  · exact stop
  · have next := stopped_state _ stop
    have dead : (target.run (t+1)).state = none := by
      change (target.advance (t+1) target.initial).state = none
      rw [target.advance_succ_end]
      exact next
    obtain ⟨u,late,marked⟩ := actual_recurrence (t+1)
    have eq : u = (t+1)+(u-(t+1)) := by omega
    have state : (target.run u).state = none := by
      rw [eq,target_run_add]
      exact inactive_forever _ dead _
    change target.eventSystem.BeepAt u at marked
    rw [target.eventSystem_beep] at marked
    simp [Machine.step,state,Tick.beep] at marked

#print axioms Stair28.TwoProtectorPA.actual_recurrence
#print axioms Stair28.TwoProtectorPA.never_stops
#print axioms Stair28.TwoProtectorPA.pa_independent

end Stair28.TwoProtectorPA

import BeeperPA.Machine27StairState
import BeeperPA.Stair26.PublicTable

/-! # Reader-facing theorems for the designated-state companion -/

set_option autoImplicit false

namespace BeeperPA.Stair26.StateCompanion

open BeeperPA.Machine27StairState
open BeeperPA.Stair26
open BeeperPA.Worm
open MarkedPALogic

theorem m27_state_spec_binding :
    Spec.parseMachine machineTm = some M27State ∧ M27State.entry = 19 ∧
    M27State.table.length = 27 ∧ qBeep = 26 :=
  ⟨parse_machine, rfl, rfl, rfl⟩

/-- The reviewed entry-19 companion and the public entry-0 Stair26 table
have the same event at every physical transition index. -/
theorem beepAt_iff_publicMarked (t : Nat) :
    Spec.BeepAt M27State qBeep t ↔ MarkedBeepAt PublicTable.machine 11 false t :=
  (beepAt_iff_marked t).trans (PublicTable.marked_trace_same t).symm

/-- True infinite state entries, both after every cutoff and as an unbounded count. -/
theorem m27_state_infinite_beeping :
    Spec.BeepsInfinitelyOften M27State qBeep ∧ Spec.BeepsInfinitelyManyTimes M27State qBeep := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · obtain ⟨t, ht, mark⟩ := Main.m26_infinite_marked_beeping.1 n
    exact ⟨t, ht, (beepAt_iff_marked t).mpr mark⟩
  · obtain ⟨t, ht⟩ := Main.m26_infinite_marked_beeping.2 n
    exact ⟨t, (beepCount_eq_markedBeepCount t).symm ▸ ht⟩

private theorem pa_not_derives_often :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M27State qBeep) := by
  refine pa_unprovable_infinitely_often M27State qBeep
    (fun t env ht h => (beepAtForm_exact M27State qBeep t env ht).mp h) (fun α => ?_)
  let sim := Main.sim26
  obtain ⟨b, _, hF_lt_T, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  have hN1 : 1 ≤ N :=
    Nat.le_trans (by omega : 1 ≤ sim.restartIdx b + 1) (sim.idx_le_tDisp (sim.restartIdx b + 1))
  exact ⟨N, hN1, fun t hNt htF h =>
    hquiet t hNt (Nat.lt_of_le_of_lt htF hF_lt_T) ((beepAt_iff_marked t).mp h)⟩

private theorem pa_not_derives_many :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyManyTimesForm M27State qBeep) := by
  refine pa_unprovable_infinitely_many_times M27State qBeep
    (fun n t env hn ht h => (seenByForm_exact M27State qBeep n t env hn ht).mp h) (fun α => ?_)
  let sim := Main.sim26
  obtain ⟨b, hN_le_T, hF_lt_T, hquiet⟩ := sim.exists_super_F_quiet_battle α
  let N := sim.tDisp (sim.restartIdx b + 1)
  let T := sim.tDisp (sim.restartIdx (b + 1))
  let n := Spec.beepCount M27State qBeep N
  have hn1 : 1 ≤ n := by
    dsimp only [n]
    rw [beepCount_eq_markedBeepCount]
    exact Nat.le_trans (by omega : 1 ≤ b + 1) (sim.markedBeepCount_ge_restarts b)
  have hn_le_N : n ≤ N := Worm.beepCount_le_time M27State qBeep N
  have hF_le_T : Ordinal.E0.F α n ≤ T :=
    Nat.le_of_lt (Nat.lt_of_le_of_lt (e0_F_mono_right hn_le_N) hF_lt_T)
  have hcnt_T : Spec.beepCount M27State qBeep T = n :=
    Worm.beepCount_eq_of_quiet M27State qBeep hN_le_T
      (fun t hlo hhi h => hquiet t hlo hhi ((beepAt_iff_marked t).mp h))
  exact ⟨n, hn1, Nat.le_trans (beepCount_mono M27State qBeep hF_le_T) (Nat.le_of_eq hcnt_T)⟩

def stairBeepState : Fin M27State.table.length := ⟨qBeep, by decide⟩

theorem m27_state_shared_beeping_all_forms :
    let SM := SharedBridge.toSharedMachine M27State isTotal qBeep
    ¬ SM.system.EventuallySilent ∧ ¬ SM.system.FiniteEventTimes ∧
    ¬ (SM.exiting stairBeepState).system.EventuallySilent ∧
    ¬ (SM.exiting stairBeepState).system.FiniteEventTimes ∧
    ¬ (∃ times : List Nat, ∀ t, (SM.system.run t).state = stairBeepState → t ∈ times) := by
  have h := m27_state_infinite_beeping.1
  exact ⟨(SharedBridge.beepsInfinitelyOften_iff_not_eventuallySilent _ isTotal _).mp h,
    (SharedBridge.beepsInfinitelyOften_iff_not_finiteEventTimes _ isTotal _).mp h,
    (SharedBridge.beepsInfinitelyOften_iff_exiting_not_eventuallySilent _ isTotal stairBeepState).mp h,
    (SharedBridge.beepsInfinitelyOften_iff_exiting_not_finiteEventTimes _ isTotal stairBeepState).mp h,
    (SharedBridge.beepsInfinitelyOften_iff_infinite_visits _ isTotal stairBeepState).mp h⟩

/-- First-order PA neither proves nor refutes any of the three designated-state
sentences for the literal 27-state companion. -/
theorem m27_state_pa_unprovability_and_independence :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M27State qBeep) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M27State qBeep)) ∧
    ¬ Spec.PA.Derives (notEventuallySilentForm M27State qBeep) ∧
    ¬ Spec.PA.Derives (.neg (notEventuallySilentForm M27State qBeep)) ∧
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyManyTimesForm M27State qBeep) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyManyTimesForm M27State qBeep)) :=
  ⟨pa_not_derives_often,
   pa_not_derives_neg_infinitely_often _ _ m27_state_infinite_beeping.1,
   fun h => pa_not_derives_often (pa_derives_infinitely_often_of_notEventuallySilent h),
   fun h => pa_sound h PAControls.env0
     ((notEventuallySilentForm_exact _ _).mpr m27_state_infinite_beeping.1 PAControls.env0),
   pa_not_derives_many,
   pa_not_derives_neg_infinitely_many_times _ _ m27_state_infinite_beeping.2⟩

#print axioms m27_state_spec_binding
#print axioms beepAt_iff_publicMarked
#print axioms m27_state_infinite_beeping
#print axioms m27_state_shared_beeping_all_forms
#print axioms m27_state_pa_unprovability_and_independence

end BeeperPA.Stair26.StateCompanion

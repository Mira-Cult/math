import BeeperPA.Stair26.OrdinalEngine
import BeeperPA.Machine26Stair
import BeeperPA.MarkedSharedBridge
import BeeperPA.Machine27Marked
import BeeperPA.Machine28State

/-!
# True infinite beeping independent of first-order Peano Arithmetic

The original Stair26 simulation uses entry 19 and mark (11, false). Its
entry-0 public table is checked in `BeeperPA.Stair26.PublicTable`. M27 uses
transition (16, false); M28 uses visits to state 27. Both start in state 13.
All three start on a blank, two-way binary tape. These are distinct observers. Neither result asserts independence
of ordinary halting.
-/

set_option autoImplicit false

namespace BeeperPA.Main

open BeeperPA
open BeeperPA.Machine26Stair
open BeeperPA.Machine27Marked
open BeeperPA.Machine28State

private theorem cube_scale_5_to_2 (s : Nat) : (s + 5) ^ 3 ≤ 27 * (s + 2) ^ 3 := by
  have h1 : s + 5 ≤ 3 * (s + 2) := by omega
  have h2 : (s + 5) * (s + 5) ≤ (3 * (s + 2)) * (3 * (s + 2)) := Nat.mul_le_mul h1 h1
  have h3 : ((s + 5) * (s + 5)) * (s + 5) ≤ ((3 * (s + 2)) * (3 * (s + 2))) * (3 * (s + 2)) :=
    Nat.mul_le_mul h2 h1
  simpa [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h3

/-! ## 1. Headline Theorems for the 26-State Staircase Marked-Transition Witness (`M26`) -/

/-- Packaging `Machine26Stair.m26_trajectory` into `Stair26.SimulatesMarkedStairWorm M26 11 false`. -/
noncomputable def sim26 : Stair26.SimulatesMarkedStairWorm M26 qMark26 symMark26 :=
  Stair26.SimulatesMarkedStairWorm.ofInitZero
    Machine26Stair.tSeq26
    Machine26Stair.WSeq26
    Machine26Stair.WSeq26_zero
    Machine26Stair.C26
    3
    (fun j => ⟨(Machine26Stair.m26_trajectory j).2.1, (Machine26Stair.m26_trajectory j).2.2.1⟩)
    (fun j hall_f => by
      have htraj := (Machine26Stair.m26_trajectory j).2.2.2
      rcases hsp : Worm.splitTrailingZeros (Machine26Stair.WSeq26 j) with ⟨Y, z⟩
      simp only [hsp] at htraj ⊢
      obtain ⟨hW_next, hquiet⟩ := htraj.2 hall_f
      exact ⟨hquiet, hW_next⟩)
    (fun j hall_t => by
      have htraj := (Machine26Stair.m26_trajectory j).2.2.2
      rcases hsp : Worm.splitTrailingZeros (Machine26Stair.WSeq26 j) with ⟨Y, z⟩
      simp only [hsp] at htraj
      obtain ⟨hW_next, hlen, s, hs_lo, hs_hi, hs_st, hs_tp⟩ := htraj.1 hall_t
      exact ⟨⟨s, hs_lo, hs_hi, hs_st, hs_tp⟩, hlen, hW_next⟩)

/-- Exact `.tm` text binding and structural parameters of `M26` (`Stair26`). -/
theorem m26_spec_binding :
    Spec.parseMachine machine26Tm = some M26 ∧
    M26.entry = 19 ∧
    M26.table.length = 26 ∧
    qMark26 = 11 ∧
    symMark26 = false :=
  ⟨parse_machine26, m26_entry, m26_numStates, rfl, rfl⟩

/-- **Deliverable 1a (`MarkedPA`)**: `M26` fires its single marked transition `(11, false)`
    infinitely often and infinitely many times from a completely blank tape. -/
theorem m26_infinite_marked_beeping :
    MarkedBeepsInfinitelyOften M26 qMark26 symMark26 ∧
    MarkedBeepsInfinitelyManyTimes M26 qMark26 symMark26 :=
  ⟨Stair26.marked_stair_worm_beeps_infinitely_often sim26,
   Stair26.marked_stair_worm_beeps_infinitely_many_times sim26⟩

def markState26 : Fin M26.table.length := ⟨11, by rw [m26_numStates]; decide⟩

/-- **Deliverable 1b (`Shared.Beeping` / `tmlib` Single-Marked-Transition Convention)**:
    Under `(SM.singleMarked markState26 symMark26).system` (identical to
    `PublicEndpoint.marked_finite_iff_P_eq_NP` in `p-equals-np-285`), `M26` is neither
    `EventuallySilent` nor `FiniteEventTimes`. -/
theorem m26_shared_singleMarked_all_forms :
    let SM := SharedBridge.toSharedMachine M26 m26_isTotal 0
    ¬ (SM.singleMarked markState26 symMark26).system.EventuallySilent ∧
    ¬ (SM.singleMarked markState26 symMark26).system.FiniteEventTimes :=
  ⟨(SharedBridge.markedBeepsInfinitelyOften_iff_not_eventuallySilent M26 m26_isTotal markState26 symMark26).mp
     (Stair26.marked_stair_worm_beeps_infinitely_often sim26),
   (SharedBridge.markedBeepsInfinitelyOften_iff_not_finiteEventTimes M26 m26_isTotal markState26 symMark26).mp
     (Stair26.marked_stair_worm_beeps_infinitely_often sim26)⟩

/-- **Deliverable 2 (`PA` Unprovability & Full Independence for `M26`)**:
    Concrete first-order Peano Arithmetic (`Spec.PA.Derives`) neither proves nor refutes
    `markedBeepsInfinitelyOftenForm M26 11 false`, `markedNotEventuallySilentForm M26 11 false`,
    or `markedBeepsInfinitelyManyTimesForm M26 11 false`. -/
theorem m26_pa_unprovability_and_independence :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M26 qMark26 symMark26) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M26 qMark26 symMark26)) ∧
    ¬ Spec.PA.Derives (markedNotEventuallySilentForm M26 qMark26 symMark26) ∧
    ¬ Spec.PA.Derives (.neg (markedNotEventuallySilentForm M26 qMark26 symMark26)) ∧
    ¬ Spec.PA.Derives (markedBeepsInfinitelyManyTimesForm M26 qMark26 symMark26) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyManyTimesForm M26 qMark26 symMark26)) :=
  ⟨Stair26.marked_stair_worm_pa_not_derives_infinitely_often sim26,
   Stair26.marked_stair_worm_pa_not_derives_neg_infinitely_often sim26,
   Stair26.marked_stair_worm_pa_not_derives_notEventuallySilent sim26,
   Stair26.marked_stair_worm_pa_not_derives_neg_notEventuallySilent sim26,
   Stair26.marked_stair_worm_pa_not_derives_infinitely_many_times sim26,
   Stair26.marked_stair_worm_pa_not_derives_neg_infinitely_many_times sim26⟩

/-! ## 2. Headline Theorems for the 27-State Single-Marked-Transition Witness (`M27`) -/

/-- Packaging `Machine27Marked.m27_trajectory` into `Worm.SimulatesMarkedPaddedWorm M27 16 false`. -/
noncomputable def sim27 : Worm.SimulatesMarkedPaddedWorm M27 qMark27 symMark27 where
  tDisp := Machine27Marked.tSeq27
  U := Machine27Marked.WSeq27
  initSeed := 4
  initPad := 6
  hInitSeed := by decide
  hInitWorm := Machine27Marked.WSeq27_zero
  C_step := 1350
  d_step := 3
  hStepTime := fun j => by
    have htraj := Machine27Marked.m27_trajectory j
    refine ⟨htraj.2.1, ?_⟩
    have hc := cube_scale_5_to_2 (Worm.wormSize (Machine27Marked.WSeq27 j))
    have hstep : Machine27Marked.tSeq27 (j + 1) - Machine27Marked.tSeq27 j ≤
        50 * (Worm.wormSize (Machine27Marked.WSeq27 j) + 5) ^ 3 := htraj.2.2.1
    omega
  hPos := fun j hall_f => by
    have htraj := (Machine27Marked.m27_trajectory j).2.2.2
    rcases hsp : Worm.splitTrailingZeros (Machine27Marked.WSeq27 j) with ⟨Y, z⟩
    simp only [hsp] at htraj ⊢
    obtain ⟨⟨pPad, _, hW_next⟩, hno_beep⟩ := htraj.2 hall_f
    exact ⟨hno_beep, z + 1, pPad, Nat.le_refl _, hW_next⟩
  hRestart := fun j hall_t => by
    have htraj := (Machine27Marked.m27_trajectory j).2.2.2
    have hsp_spec := Worm.splitTrailingZeros_spec (Machine27Marked.WSeq27 j)
    rcases hsp : Worm.splitTrailingZeros (Machine27Marked.WSeq27 j) with ⟨Y, z⟩
    simp only [hsp] at htraj hsp_spec
    rcases hsp_spec.2 with ⟨rfl, _, hz_len⟩ | ⟨_, ha_f⟩
    · obtain ⟨hW_next, hones, s, hs_lo, hs_hi, hs_st, hs_tp⟩ := htraj.1 hall_t
      refine ⟨⟨s, hs_lo, hs_hi, hs_st, hs_tp⟩, by omega, z + 1, z + 3, by omega, hW_next⟩
    · rw [hall_t] at ha_f; nomatch ha_f

/-- Exact `.tm` and `events.tsv` text binding and structural parameters of `M27`. -/
theorem m27_spec_binding :
    Spec.parseMachine machine27Tm = some M27 ∧
    events27Tsv = "state\tread\tlabel\n16\t0\tbeep\n" ∧
    M27.entry = 13 ∧
    M27.table.length = 27 ∧
    qMark27 = 16 ∧
    symMark27 = false :=
  ⟨parse_machine27, rfl, m27_entry, m27_numStates, rfl, rfl⟩

/-- **Deliverable 1a (`MarkedPA`)**: `M27` fires its single marked transition `(16, false)`
    infinitely often and infinitely many times from a blank tape. -/
theorem m27_infinite_marked_beeping :
    MarkedBeepsInfinitelyOften M27 qMark27 symMark27 ∧
    MarkedBeepsInfinitelyManyTimes M27 qMark27 symMark27 :=
  ⟨marked_padded_worm_beeps_infinitely_often sim27,
   marked_padded_worm_beeps_infinitely_many_times sim27⟩

def markState27 : Fin M27.table.length := ⟨16, by rw [m27_numStates]; decide⟩

/-- **Deliverable 1b (`Shared.Beeping` / `tmlib` Single-Marked-Transition Convention)**:
    Under `(SM.singleMarked markState27 symMark27).system` (identical to
    `PublicEndpoint.marked_finite_iff_P_eq_NP` in `p-equals-np-285`), `M27` is neither
    `EventuallySilent` nor `FiniteEventTimes`. -/
theorem m27_shared_singleMarked_all_forms :
    let SM := SharedBridge.toSharedMachine M27 m27_isTotal 0
    ¬ (SM.singleMarked markState27 symMark27).system.EventuallySilent ∧
    ¬ (SM.singleMarked markState27 symMark27).system.FiniteEventTimes :=
  ⟨(SharedBridge.markedBeepsInfinitelyOften_iff_not_eventuallySilent M27 m27_isTotal markState27 symMark27).mp
     (marked_padded_worm_beeps_infinitely_often sim27),
   (SharedBridge.markedBeepsInfinitelyOften_iff_not_finiteEventTimes M27 m27_isTotal markState27 symMark27).mp
     (marked_padded_worm_beeps_infinitely_often sim27)⟩

/-- **Deliverable 2 (`PA` Unprovability & Full Independence for `M27`)**:
    Concrete first-order Peano Arithmetic (`Spec.PA.Derives`) neither proves nor refutes
    `markedBeepsInfinitelyOftenForm M27 16 false`, `markedNotEventuallySilentForm M27 16 false`,
    or `markedBeepsInfinitelyManyTimesForm M27 16 false`. -/
theorem m27_pa_unprovability_and_independence :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm M27 qMark27 symMark27) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm M27 qMark27 symMark27)) ∧
    ¬ Spec.PA.Derives (markedNotEventuallySilentForm M27 qMark27 symMark27) ∧
    ¬ Spec.PA.Derives (.neg (markedNotEventuallySilentForm M27 qMark27 symMark27)) ∧
    ¬ Spec.PA.Derives (markedBeepsInfinitelyManyTimesForm M27 qMark27 symMark27) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyManyTimesForm M27 qMark27 symMark27)) :=
  ⟨marked_padded_worm_pa_not_derives_infinitely_often sim27,
   marked_padded_worm_pa_not_derives_neg_infinitely_often sim27,
   marked_padded_worm_pa_not_derives_notEventuallySilent sim27,
   marked_padded_worm_pa_not_derives_neg_notEventuallySilent sim27,
   marked_padded_worm_pa_not_derives_infinitely_many_times sim27,
   marked_padded_worm_pa_not_derives_neg_infinitely_many_times sim27⟩

/-! ## 2. Headline Theorems for the 28-State Designated-Beep Witness (`M28`, `qBeep28 = 27`) -/

/-- Exact `.tm` text parsing and structural parameters of `M28`. -/
theorem m28_spec_binding :
    Spec.parseMachine machine28Tm = some M28 ∧
    M28.entry = 13 ∧
    M28.table.length = 28 ∧
    qBeep28 = 27 :=
  ⟨parse_machine28, m28_entry, m28_numStates, rfl⟩

/-- **Deliverable 1a (`Spec`)**: `M28` visits its designated beep state `27` infinitely often
    and infinitely many times from a blank tape. -/
theorem m28_infinite_beeping :
    Spec.BeepsInfinitelyOften M28 qBeep28 ∧
    Spec.BeepsInfinitelyManyTimes M28 qBeep28 :=
  ⟨m28_beeps_infinitely_often, m28_beeps_infinitely_many_times⟩

def beepState28 : Fin M28.table.length := ⟨27, by rw [m28_numStates]; decide⟩

/-- **Deliverable 1b (`Shared.Beeping` / `tmlib` Companion Exit Convention)**:
    Under `Shared.Beeping` (identical to `PublicEndpoint.companion_finite_visits_iff_P_eq_NP`
    in `p-equals-np-285`), `M28` visits `beepState28 = 27` infinitely often in all equivalent
    formulations. -/
theorem m28_shared_beeping_all_forms :
    let SM := SharedBridge.toSharedMachine M28 m28_isTotal qBeep28
    ¬ SM.system.EventuallySilent ∧
    ¬ SM.system.FiniteEventTimes ∧
    ¬ (SM.exiting beepState28).system.EventuallySilent ∧
    ¬ (SM.exiting beepState28).system.FiniteEventTimes ∧
    ¬ (∃ times : List Nat, ∀ t, (SM.system.run t).state = beepState28 → t ∈ times) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (SharedBridge.beepsInfinitelyOften_iff_not_eventuallySilent M28 m28_isTotal qBeep28).mp
      m28_beeps_infinitely_often
  · exact (SharedBridge.beepsInfinitelyOften_iff_not_finiteEventTimes M28 m28_isTotal qBeep28).mp
      m28_beeps_infinitely_often
  · exact (SharedBridge.beepsInfinitelyOften_iff_exiting_not_eventuallySilent M28 m28_isTotal beepState28).mp
      m28_beeps_infinitely_often
  · exact (SharedBridge.beepsInfinitelyOften_iff_exiting_not_finiteEventTimes M28 m28_isTotal beepState28).mp
      m28_beeps_infinitely_often
  · exact (SharedBridge.beepsInfinitelyOften_iff_infinite_visits M28 m28_isTotal beepState28).mp
      m28_beeps_infinitely_often

/-- **Deliverable 2 (`PA` Unprovability & Full Independence for `M28`)**:
    Concrete first-order Peano Arithmetic (`Spec.PA.Derives`) neither proves nor refutes
    `beepsInfinitelyOftenForm M28 27`, `notEventuallySilentForm M28 27`, or
    `beepsInfinitelyManyTimesForm M28 27`. -/
theorem m28_pa_unprovability_and_independence :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M28 qBeep28) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M28 qBeep28)) ∧
    ¬ Spec.PA.Derives (notEventuallySilentForm M28 qBeep28) ∧
    ¬ Spec.PA.Derives (.neg (notEventuallySilentForm M28 qBeep28)) ∧
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyManyTimesForm M28 qBeep28) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyManyTimesForm M28 qBeep28)) :=
  ⟨m28_pa_not_derives_infinitely_often,
   (m28_pa_independent_infinitely_often).2,
   padded_worm_pa_not_derives_notEventuallySilent sim28,
   (padded_worm_pa_independent_notEventuallySilent sim28).2,
   m28_pa_not_derives_infinitely_many_times,
   (m28_pa_independent_infinitely_many_times).2⟩

/-! ## Controls for the concrete first-order PA formulas -/

theorem pa_specification_controls :
    (¬ Spec.PA.Derives Spec.PA.Form.bot) ∧
    (∀ p : Spec.PA.Form, Spec.PA.Derives p → Spec.PA.SentenceTrue p) ∧
    (∀ M q, Spec.PA.SentenceTrue (Spec.beepsInfinitelyOftenForm M q) ↔ Spec.BeepsInfinitelyOften M q) ∧
    (∀ M q, Spec.PA.SentenceTrue (notEventuallySilentForm M q) ↔ Spec.BeepsInfinitelyOften M q) ∧
    (∀ M q, Spec.PA.SentenceTrue (Spec.beepsInfinitelyManyTimesForm M q) ↔ Spec.BeepsInfinitelyManyTimes M q) ∧
    Spec.PA.Derives (Spec.beepsInfinitelyOftenForm Spec.trivialBeeper 0) ∧
    (∀ M q t, Spec.BeepAt M q t → Spec.PA.Derives (Spec.beepAtNumeralForm M q t)) :=
  ⟨pa_consistent,
   fun _ h => pa_sound h,
   beepsInfinitelyOftenForm_exact,
   notEventuallySilentForm_exact,
   beepsInfinitelyManyTimesForm_exact,
   pa_derives_trivial_beeper,
   pa_derives_finite_beep⟩

theorem marked_pa_specification_controls :
    (∀ M q s, Spec.PA.SentenceTrue (markedBeepsInfinitelyOftenForm M q s) ↔
      MarkedBeepsInfinitelyOften M q s) ∧
    (∀ M q s, Spec.PA.SentenceTrue (markedNotEventuallySilentForm M q s) ↔
      MarkedBeepsInfinitelyOften M q s) ∧
    (∀ M q s, Spec.PA.SentenceTrue (markedBeepsInfinitelyManyTimesForm M q s) ↔
      MarkedBeepsInfinitelyManyTimes M q s) ∧
    Spec.PA.Derives (markedBeepsInfinitelyOftenForm Spec.trivialBeeper 0 false) ∧
    (∀ M q s t, MarkedBeepAt M q s t → Spec.PA.Derives (markedBeepAtNumeralForm M q s t)) :=
  ⟨markedBeepsInfinitelyOftenForm_exact,
   markedNotEventuallySilentForm_exact,
   markedBeepsInfinitelyManyTimesForm_exact,
   pa_derives_trivial_marked_beeper,
   pa_derives_finite_marked_beep⟩

/-- The primary marked-transition PA sentence really is closed and true in the
standard natural numbers, and neither it nor its negation is derivable in PA. -/
theorem m27_true_closed_pa_independent :
    let p := markedBeepsInfinitelyOftenForm M27 qMark27 symMark27
    p.freeVars = [] ∧ Spec.PA.SentenceTrue p ∧
      ¬ Spec.PA.Derives p ∧ ¬ Spec.PA.Derives (.neg p) := by
  exact ⟨by decide, (markedBeepsInfinitelyOftenForm_exact M27 qMark27 symMark27).mpr
    m27_infinite_marked_beeping.1, m27_pa_unprovability_and_independence.1,
    m27_pa_unprovability_and_independence.2.1⟩

/-- The primary designated-state PA sentence really is closed and true in the
standard natural numbers, and neither it nor its negation is derivable in PA. -/
theorem m28_true_closed_pa_independent :
    let p := Spec.beepsInfinitelyOftenForm M28 qBeep28
    p.freeVars = [] ∧ Spec.PA.SentenceTrue p ∧
      ¬ Spec.PA.Derives p ∧ ¬ Spec.PA.Derives (.neg p) := by
  exact ⟨by decide, (beepsInfinitelyOftenForm_exact M28 qBeep28).mpr
    m28_infinite_beeping.1, m28_pa_unprovability_and_independence.1,
    m28_pa_unprovability_and_independence.2.1⟩

#print axioms m26_spec_binding
#print axioms m26_infinite_marked_beeping
#print axioms m26_pa_unprovability_and_independence
#print axioms m27_spec_binding
#print axioms m27_infinite_marked_beeping
#print axioms m27_shared_singleMarked_all_forms
#print axioms m27_pa_unprovability_and_independence
#print axioms m27_true_closed_pa_independent
#print axioms m28_spec_binding
#print axioms m28_infinite_beeping
#print axioms m28_shared_beeping_all_forms
#print axioms m28_pa_unprovability_and_independence
#print axioms m28_true_closed_pa_independent
#print axioms pa_specification_controls
#print axioms marked_pa_specification_controls

end BeeperPA.Main

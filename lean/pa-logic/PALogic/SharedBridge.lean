import Init
import PALogic.Spec
import Shared.Beeping.Machines

/-!
# Equivalence Bridge to `Shared.Beeping` (`tmlib`)

Connects any total `PALogic.Spec.Machine` (`import Init` only) to
`Shared.Beeping.Machines.Machine` under both state-based and marked-transition
observer conventions:
1. Entry convention (`Machine.entering B`): `(SM.entering B).system.BeepAt t ↔ Spec.BeepAt M B.val t`,
2. Exit-from-`B` convention (`Machine.exiting B`):
   `¬ (SM.exiting B).system.FiniteEventTimes` and `¬ (SM.exiting B).system.EventuallySilent`,
3. Single-marked-transition convention (`Machine.singleMarked Q symMark`):
   - `markedBeepAt_iff_singleMarked`: pointwise marked-transition event equivalence at step `t`,
   - `markedBeepsInfinitelyOften_iff_not_eventuallySilent`,
   - `markedBeepsInfinitelyOften_iff_not_finiteEventTimes`.
-/

set_option autoImplicit false

namespace PALogic.SharedBridge

open PALogic.Spec
open Shared.Beeping
open Shared.Beeping.Machines

def dirToMove : Dir → Move
  | .L => .left
  | .R => .right

theorem dirToMove_apply (d : Dir) (p : Int) :
    (dirToMove d).apply p = d.stepHead p := by
  cases d <;> rfl

/-- Total well-formedness predicate for a non-halting `Spec.Machine`. -/
abbrev IsTotalMachine (M : Spec.Machine) : Prop :=
  M.entry < M.table.length ∧
  ∀ i : Fin M.table.length,
    (∃ q0 < M.table.length, (M.table[i.val]'i.isLt).1.next = some q0) ∧
    (∃ q1 < M.table.length, (M.table[i.val]'i.isLt).2.next = some q1)

theorem lookupRow_getElem {T : Table} (i : Nat) (hi : i < T.length) :
    lookupRow T i = some (T[i]'hi) := by
  induction T generalizing i with
  | nil => nomatch hi
  | cons r rs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < rs.length := Nat.lt_of_succ_lt_succ hi
      exact ih j hj

def transToRow {n : Nat} (tr : Trans) (hq : ∃ q < n, tr.next = some q) (qBeep : Nat) : Row n :=
  let q := match h : tr.next with
    | some q =>
      if hlt : q < n then ⟨q, hlt⟩
      else False.elim (by obtain ⟨q', hq', heq⟩ := hq; rw [h] at heq; injection heq with heq'; omega)
    | none =>
      False.elim (by obtain ⟨_, _, heq⟩ := hq; rw [h] at heq; nomatch heq)
  { write := tr.write, move := dirToMove tr.dir, next := q, beep := decide (tr.next = some qBeep) }

theorem transToRow_next_val {n : Nat} (tr : Trans) (hq : ∃ q < n, tr.next = some q) (qBeep : Nat) :
    some (transToRow tr hq qBeep).next.val = tr.next := by
  obtain ⟨q, hlt, heq⟩ := hq
  unfold transToRow
  split
  · next q0 h0 =>
    rw [heq] at h0
    injection h0 with hq0
    subst hq0
    rw [dite_eq_left hlt, heq]
  · next h0 =>
    rw [heq] at h0; nomatch h0

/-- Convert a total `Spec.Machine` with designated beep state `qBeep` into a
    `Shared.Beeping.Machines.Machine M.table.length` whose transition row flag fires iff
    the transition enters `some qBeep`. -/
def toSharedMachine (M : Spec.Machine) (hTot : IsTotalMachine M) (qBeep : Nat) :
    Shared.Beeping.Machines.Machine M.table.length :=
  { table :=
      { rows := Vector.ofFn fun i : Fin M.table.length =>
          let hrow := hTot.2 i
          (transToRow (M.table[i.val]'i.isLt).1 hrow.1 qBeep,
           transToRow (M.table[i.val]'i.isLt).2 hrow.2 qBeep) }
    start := ⟨M.entry, hTot.1⟩
    blank := false
    startHead := 0 }

theorem toSharedMachine_row (M : Spec.Machine) (hTot : IsTotalMachine M) (qBeep : Nat)
    (i : Fin M.table.length) (b : Bool) :
    (toSharedMachine M hTot qBeep).table.row i b =
      if b then transToRow (M.table[i.val]'i.isLt).2 (hTot.2 i).2 qBeep
      else transToRow (M.table[i.val]'i.isLt).1 (hTot.2 i).1 qBeep := by
  cases b <;> simp [toSharedMachine, Table.row]

theorem step_some_eq (M : Spec.Machine) (c : Spec.Config) (q : Nat)
    (hst : c.state = some q) (r : Trans × Trans) (hlook : lookupRow M.table q = some r) :
    Spec.step M c =
      let tr := if c.tape c.head then r.2 else r.1
      { state := tr.next, head := tr.dir.stepHead c.head,
        tape := fun p => if p = c.head then tr.write else c.tape p } := by
  rcases c with ⟨st, hd, tp⟩
  dsimp only at hst
  subst hst
  dsimp only [Spec.step]
  rw [hlook]

theorem run_bisim (M : Spec.Machine) (hTot : IsTotalMachine M) (qBeep : Nat) (t : Nat) :
    let SM := (toSharedMachine M hTot qBeep).system
    (Spec.run M t).state = some (SM.run t).state.val ∧
    (Spec.run M t).head = (SM.run t).head ∧
    (Spec.run M t).tape = (SM.run t).tape := by
  induction t with
  | zero =>
    exact ⟨rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨hst, hhd, htp⟩ := ih
    let SM := toSharedMachine M hTot qBeep
    let sc := SM.system.run t
    have hlook : lookupRow M.table sc.state.val = some (M.table[sc.state.val]'sc.state.isLt) :=
      lookupRow_getElem sc.state.val sc.state.isLt
    have hstep := step_some_eq M (Spec.run M t) sc.state.val hst _ hlook
    have hsm : SM.system.run (t + 1) = (SM.step sc).1 := rfl
    change (Spec.step M (Spec.run M t)).state = some (SM.system.run (t + 1)).state.val ∧
           (Spec.step M (Spec.run M t)).head = (SM.system.run (t + 1)).head ∧
           (Spec.step M (Spec.run M t)).tape = (SM.system.run (t + 1)).tape
    rw [hstep, hhd, htp, hsm]
    dsimp only [Shared.Beeping.Machines.Machine.step, Config.write]
    rw [toSharedMachine_row]
    cases sc.tape sc.head
    · exact ⟨(transToRow_next_val (M.table[sc.state.val]'sc.state.isLt).1 (hTot.2 sc.state).1 qBeep).symm,
             (dirToMove_apply _ _).symm, rfl⟩
    · exact ⟨(transToRow_next_val (M.table[sc.state.val]'sc.state.isLt).2 (hTot.2 sc.state).2 qBeep).symm,
             (dirToMove_apply _ _).symm, rfl⟩

/-- Pointwise beep equivalence (`entering` convention) at every step `t : Nat`. -/
theorem beepAt_iff_shared (M : Spec.Machine) (hTot : IsTotalMachine M)
    (qBeep : Nat) (t : Nat) :
    Spec.BeepAt M qBeep t ↔ (toSharedMachine M hTot qBeep).system.BeepAt t := by
  obtain ⟨hst, hhd, htp⟩ := run_bisim M hTot qBeep t
  let SM := toSharedMachine M hTot qBeep
  let sc := SM.system.run t
  have hlook : lookupRow M.table sc.state.val = some (M.table[sc.state.val]'sc.state.isLt) :=
    lookupRow_getElem sc.state.val sc.state.isLt
  have hstep := step_some_eq M (Spec.run M t) sc.state.val hst _ hlook
  unfold Spec.BeepAt
  change (Spec.step M (Spec.run M t)).state = some qBeep ↔ _
  rw [hstep, hhd, htp, Shared.Beeping.Machines.Machine.beepAt_iff_row_flag]
  change (if sc.tape sc.head = true then (M.table[sc.state.val]'sc.state.isLt).2
          else (M.table[sc.state.val]'sc.state.isLt).1).next = some qBeep ↔
         (SM.table.row sc.state (sc.tape sc.head)).beep = true
  rw [toSharedMachine_row]
  cases sc.tape sc.head
  · simp [transToRow]
  · simp [transToRow]

/-- Infinite-beeping equivalence (`entering` + `EventuallySilent`). -/
theorem beepsInfinitelyOften_iff_not_eventuallySilent
    (M : Spec.Machine) (hTot : IsTotalMachine M) (qBeep : Nat) :
    Spec.BeepsInfinitelyOften M qBeep ↔
      ¬ (toSharedMachine M hTot qBeep).system.EventuallySilent := by
  constructor
  · intro hInf ⟨T, hT⟩
    obtain ⟨t, hTt, hBeep⟩ := hInf T
    exact hT t hTt ((beepAt_iff_shared M hTot qBeep t).mp hBeep)
  · intro hNotSilent N
    apply Classical.byContradiction
    intro hNo
    apply hNotSilent
    refine ⟨N, fun t hNt hBeepS => hNo ⟨t, hNt, ?_⟩⟩
    exact (beepAt_iff_shared M hTot qBeep t).mpr hBeepS

/-- Infinite-beeping equivalence (`entering` + `FiniteEventTimes`). -/
theorem beepsInfinitelyOften_iff_not_finiteEventTimes
    (M : Spec.Machine) (hTot : IsTotalMachine M) (qBeep : Nat) :
    Spec.BeepsInfinitelyOften M qBeep ↔
      ¬ (toSharedMachine M hTot qBeep).system.FiniteEventTimes := by
  rw [beepsInfinitelyOften_iff_not_eventuallySilent M hTot qBeep]
  exact not_congr (toSharedMachine M hTot qBeep).system.eventuallySilent_iff_finiteEventTimes

/-- Pointwise relation to `Machine.exiting B`: exiting `B` at step `t + 1` is entering `B` at step `t`. -/
theorem beepAt_iff_exiting_succ (M : Spec.Machine) (hTot : IsTotalMachine M)
    (B : Fin M.table.length) (t : Nat) :
    Spec.BeepAt M B.val t ↔
      ((toSharedMachine M hTot B.val).exiting B).system.BeepAt (t + 1) := by
  rw [Shared.Beeping.Machines.Machine.exiting_beep_iff]
  obtain ⟨hst, _, _⟩ := run_bisim M hTot B.val (t + 1)
  unfold Spec.BeepAt
  rw [hst]
  constructor
  · intro h; injection h with hval; exact Fin.ext hval
  · intro h; rw [h]

/-- Infinite-beeping equivalence under `Machine.exiting B` (`EventuallySilent`). -/
theorem beepsInfinitelyOften_iff_exiting_not_eventuallySilent
    (M : Spec.Machine) (hTot : IsTotalMachine M) (B : Fin M.table.length) :
    Spec.BeepsInfinitelyOften M B.val ↔
      ¬ ((toSharedMachine M hTot B.val).exiting B).system.EventuallySilent := by
  rw [EventSystem.eventuallySilent_iff_shift _ 1]
  constructor
  · intro hInf ⟨T, hT⟩
    obtain ⟨t, hTt, hBeep⟩ := hInf T
    have hex : ((toSharedMachine M hTot B.val).exiting B).system.BeepAt (1 + t) := by
      have h1 : 1 + t = t + 1 := Nat.add_comm 1 t
      rw [h1]
      exact (beepAt_iff_exiting_succ M hTot B t).mp hBeep
    exact hT t hTt hex
  · intro hNotSilent N
    apply Classical.byContradiction
    intro hNo
    apply hNotSilent
    refine ⟨N, fun t hNt hex => hNo ⟨t, hNt, ?_⟩⟩
    have h1 : 1 + t = t + 1 := Nat.add_comm 1 t
    rw [h1] at hex
    exact (beepAt_iff_exiting_succ M hTot B t).mpr hex

/-- Infinite-beeping equivalence under `Machine.exiting B` (`FiniteEventTimes`). -/
theorem beepsInfinitelyOften_iff_exiting_not_finiteEventTimes
    (M : Spec.Machine) (hTot : IsTotalMachine M) (B : Fin M.table.length) :
    Spec.BeepsInfinitelyOften M B.val ↔
      ¬ ((toSharedMachine M hTot B.val).exiting B).system.FiniteEventTimes := by
  rw [beepsInfinitelyOften_iff_exiting_not_eventuallySilent M hTot B]
  exact not_congr ((toSharedMachine M hTot B.val).exiting B).system.eventuallySilent_iff_finiteEventTimes

/-- Exact equivalence to the explicit state-visit formulation
    `¬ (∃ times : List Nat, ∀ t, (SM.system.run t).state = B → t ∈ times)`. -/
theorem beepsInfinitelyOften_iff_infinite_visits
    (M : Spec.Machine) (hTot : IsTotalMachine M) (B : Fin M.table.length) :
    Spec.BeepsInfinitelyOften M B.val ↔
      ¬ (∃ times : List Nat, ∀ t,
          ((toSharedMachine M hTot B.val).system.run t).state = B → t ∈ times) := by
  rw [beepsInfinitelyOften_iff_exiting_not_finiteEventTimes M hTot B]
  apply not_congr
  constructor
  · rintro ⟨times, htimes⟩
    refine ⟨times, fun t ht => htimes t ?_⟩
    exact (Shared.Beeping.Machines.Machine.exiting_beep_iff _ B t).mpr ht
  · rintro ⟨times, htimes⟩
    refine ⟨times, fun t ht => htimes t ?_⟩
    exact (Shared.Beeping.Machines.Machine.exiting_beep_iff _ B t).mp ht

/-- Pointwise marked-transition beep equivalence at every step `t : Nat` against
    `((toSharedMachine M hTot 0).singleMarked Q symMark).system.BeepAt t`. -/
theorem markedBeepAt_iff_singleMarked
    (M : Spec.Machine) (hTot : IsTotalMachine M)
    (Q : Fin M.table.length) (symMark : Bool) (t : Nat) :
    MarkedBeepAt M Q.val symMark t ↔
      ((toSharedMachine M hTot 0).singleMarked Q symMark).system.BeepAt t := by
  rw [Shared.Beeping.Machines.Machine.singleMarked_beep_iff]
  obtain ⟨hst, hhd, htp⟩ := run_bisim M hTot 0 t
  unfold MarkedBeepAt
  rw [hst, hhd, htp]
  constructor
  · rintro ⟨hq, hsym⟩
    injection hq with hq_val
    exact ⟨Fin.ext hq_val, hsym⟩
  · rintro ⟨hq, hsym⟩
    exact ⟨congrArg (fun x : Fin M.table.length => some x.val) hq, hsym⟩

/-- Infinite marked-beeping equivalence against `¬ EventuallySilent` in `Shared.Beeping`. -/
theorem markedBeepsInfinitelyOften_iff_not_eventuallySilent
    (M : Spec.Machine) (hTot : IsTotalMachine M)
    (Q : Fin M.table.length) (symMark : Bool) :
    MarkedBeepsInfinitelyOften M Q.val symMark ↔
      ¬ ((toSharedMachine M hTot 0).singleMarked Q symMark).system.EventuallySilent := by
  constructor
  · intro hInf ⟨T, hT⟩
    obtain ⟨t, hTt, hBeep⟩ := hInf T
    exact hT t hTt ((markedBeepAt_iff_singleMarked M hTot Q symMark t).mp hBeep)
  · intro hNotSilent N
    apply Classical.byContradiction
    intro hNo
    apply hNotSilent
    refine ⟨N, fun t hNt hBeepS => hNo ⟨t, hNt, ?_⟩⟩
    exact (markedBeepAt_iff_singleMarked M hTot Q symMark t).mpr hBeepS

/-- Infinite marked-beeping equivalence against `¬ FiniteEventTimes` in `Shared.Beeping`. -/
theorem markedBeepsInfinitelyOften_iff_not_finiteEventTimes
    (M : Spec.Machine) (hTot : IsTotalMachine M)
    (Q : Fin M.table.length) (symMark : Bool) :
    MarkedBeepsInfinitelyOften M Q.val symMark ↔
      ¬ ((toSharedMachine M hTot 0).singleMarked Q symMark).system.FiniteEventTimes := by
  rw [← EventSystem.eventuallySilent_iff_finiteEventTimes]
  exact markedBeepsInfinitelyOften_iff_not_eventuallySilent M hTot Q symMark

end PALogic.SharedBridge

namespace PALogic

export SharedBridge
  (markedBeepAt_iff_singleMarked
   markedBeepsInfinitelyOften_iff_not_eventuallySilent
   markedBeepsInfinitelyOften_iff_not_finiteEventTimes)

end PALogic

import BeeperPA.Machine26Stair.Table
import BeeperPA.MarkedPA
import BeeperPA.SharedBridge

/-!
# The designated-state companion of Stair26

State 26 copies state 2. Only the marked arm of state 11 enters the copy.
The projection below identifies the two copies at the same physical time.
-/

set_option autoImplicit false

namespace BeeperPA.Machine27StairState

open Machine26Stair (M26 qMark26 symMark26)

def qBeep : Nat := 26

/-- Split the destination of the marked arm, preserving its write and move. -/
def M27State : Spec.Machine :=
  { M26 with table :=
    (M26.table.modify qMark26 fun (zero, one) => ({ zero with next := some qBeep }, one))
      ++ [M26.table[2]] }

def machineTm : String :=
  "entry=19\n" ++
  "0 0L1 1L2\n" ++
  "1 1L0 1L15\n" ++
  "2 0R22 0L8\n" ++
  "3 0R4 1R4\n" ++
  "4 1L5 1R3\n" ++
  "5 0L19 1L2\n" ++
  "6 0L7 0L23\n" ++
  "7 0L24 1L6\n" ++
  "8 0L9 1L21\n" ++
  "9 1L24 1L8\n" ++
  "10 1R11 1R22\n" ++
  "11 1L26 0R12\n" ++
  "12 0R11 1L16\n" ++
  "13 0R13 0R14\n" ++
  "14 0L14 1L1\n" ++
  "15 0L16 1R20\n" ++
  "16 1R17 1L15\n" ++
  "17 0R18 1R13\n" ++
  "18 0R17 1R17\n" ++
  "19 1L7 0L6\n" ++
  "20 0R15 1R20\n" ++
  "21 1R3 1L8\n" ++
  "22 0R11 0R10\n" ++
  "23 1R3 1R19\n" ++
  "24 0R25 0R23\n" ++
  "25 0R3 0R3\n" ++
  "26 0R22 0L8\n"

set_option maxRecDepth 8192 in
theorem parse_machine : Spec.parseMachine machineTm = some M27State := by
  decide_cbv

private def arm (M : Spec.Machine) (q : Fin M.table.length) (bit : Bool) : Spec.Trans :=
  if bit then M.table[q.val].2 else M.table[q.val].1

theorem isTotal : SharedBridge.IsTotalMachine M27State := by
  have targets : ∀ (q : Fin 27) (bit : Bool), ∃ next : Fin 27,
      (arm M27State q bit).next = some next.val := by decide
  refine ⟨by decide, fun q => ?_⟩
  obtain ⟨i, hi⟩ := targets q false
  obtain ⟨j, hj⟩ := targets q true
  exact ⟨⟨i.val, i.isLt, hi⟩, ⟨j.val, j.isLt, hj⟩⟩

def sourceState (q : Nat) : Nat := if q = qBeep then 2 else q

/-- Forget the copy while keeping the tape and head position. -/
def project (c : Spec.Config) : Spec.Config :=
  { c with state := c.state.map sourceState }

private def sourceRow (q : Fin 27) : Fin 26 :=
  ⟨sourceState q.val, by
    have h := q.isLt
    unfold sourceState qBeep
    split <;> omega⟩

/-- Projecting each of the 54 arms recovers its source action. An arm enters
state 26 exactly when its source state and read bit select the mark. -/
private theorem arms_agree : ∀ (q : Fin 27) (bit : Bool),
    let tr := arm M27State q bit
    arm M26 (sourceRow q) bit = { tr with next := tr.next.map sourceState } ∧
      (tr.next = some qBeep ↔ sourceState q.val = qMark26 ∧ bit = symMark26) := by
  decide

private theorem step_agrees (c : Spec.Config) (q : Fin 27) (hq : c.state = some q.val) :
    project (Spec.step M27State c) = Spec.step M26 (project c) ∧
    ((Spec.step M27State c).state = some qBeep ↔
      (project c).state = some qMark26 ∧ c.tape c.head = symMark26) := by
  let b := c.tape c.head
  let act (tr : Spec.Trans) : Spec.Config :=
    ⟨tr.next, tr.dir.stepHead c.head, fun p => if p = c.head then tr.write else c.tape p⟩
  have hp : (project c).state = some (sourceRow q).val := by simp [project, hq, sourceRow]
  have hs : Spec.step M27State c = act (arm M27State q b) :=
    SharedBridge.step_some_eq _ _ _ hq _ (SharedBridge.lookupRow_getElem _ q.isLt)
  have ho : Spec.step M26 (project c) = act (arm M26 (sourceRow q) b) :=
    SharedBridge.step_some_eq _ _ _ hp _ (SharedBridge.lookupRow_getElem _ (sourceRow q).isLt)
  obtain ⟨ha, hb⟩ := arms_agree q b
  rw [hs, ho, ha, hp, Option.some.injEq]
  exact ⟨rfl, hb⟩

private theorem run_state (t : Nat) : ∃ q : Fin 27, (Spec.run M27State t).state = some q.val :=
  ⟨_, (SharedBridge.run_bisim M27State isTotal qBeep t).1⟩

/-- At every blank-run time, the projected configuration equals Stair26's. -/
theorem project_run (t : Nat) : project (Spec.run M27State t) = Spec.run M26 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    obtain ⟨q, hq⟩ := run_state t
    exact (step_agrees _ q hq).1.trans (congrArg (Spec.step M26) ih)

/-- A mark at time `t` enters the designated state in configuration `t + 1`. -/
theorem beepAt_iff_marked (t : Nat) :
    Spec.BeepAt M27State qBeep t ↔ MarkedBeepAt M26 qMark26 symMark26 t := by
  obtain ⟨q, hq⟩ := run_state t
  unfold MarkedBeepAt
  rw [← project_run t]
  exact (step_agrees _ q hq).2

theorem beepCount_eq_markedBeepCount (t : Nat) :
    Spec.beepCount M27State qBeep t = markedBeepCount M26 qMark26 symMark26 t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hevent := beepAt_iff_marked t
    unfold Spec.BeepAt MarkedBeepAt at hevent
    simp only [Spec.beepCount, markedBeepCount, ih, Bool.and_eq_true, beq_iff_eq, hevent]

#print axioms parse_machine
#print axioms isTotal
#print axioms project_run
#print axioms beepAt_iff_marked
#print axioms beepCount_eq_markedBeepCount

end BeeperPA.Machine27StairState

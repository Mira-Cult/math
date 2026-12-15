import BeeperPA.Main

/-!
# Stair26 as published (entry state 0)

The original simulation uses state 19 at entry. This file checks the published
literal table and proves that swapping labels 0 and 19 preserves the run, tape,
head, and the marked arm (11, read 0). It then instantiates the ordinal argument
for the published table's own first-order PA trace formulas.
-/

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace BeeperPA.Stair26.PublicTable

open BeeperPA BeeperPA.Machine26Stair

/-- Byte-for-byte literal from `machines/M26/machine.tm`. -/
def machineTm : String :=
  "entry=0\n" ++
  "0 1L7 0L6\n" ++
  "1 1L19 1L15\n" ++
  "2 0R22 0L8\n" ++
  "3 0R4 1R4\n" ++
  "4 1L5 1R3\n" ++
  "5 0L0 1L2\n" ++
  "6 0L7 0L23\n" ++
  "7 0L24 1L6\n" ++
  "8 0L9 1L21\n" ++
  "9 1L24 1L8\n" ++
  "10 1R11 1R22\n" ++
  "11 1L2 0R12\n" ++
  "12 0R11 1L16\n" ++
  "13 0R13 0R14\n" ++
  "14 0L14 1L1\n" ++
  "15 0L16 1R20\n" ++
  "16 1R17 1L15\n" ++
  "17 0R18 1R13\n" ++
  "18 0R17 1R17\n" ++
  "19 0L1 1L2\n" ++
  "20 0R15 1R20\n" ++
  "21 1R3 1L8\n" ++
  "22 0R11 0R10\n" ++
  "23 1R3 1R0\n" ++
  "24 0R25 0R23\n" ++
  "25 0R3 0R3\n"

/-- The public entry-0 table; the parser binding below checks every literal row. -/
def machine : Spec.Machine :=
  { entry := 0
    table := [ (⟨true, .L, some 7⟩, ⟨false, .L, some 6⟩)
      , (⟨true, .L, some 19⟩, ⟨true, .L, some 15⟩)
      , (⟨false, .R, some 22⟩, ⟨false, .L, some 8⟩)
      , (⟨false, .R, some 4⟩, ⟨true, .R, some 4⟩)
      , (⟨true, .L, some 5⟩, ⟨true, .R, some 3⟩)
      , (⟨false, .L, some 0⟩, ⟨true, .L, some 2⟩)
      , (⟨false, .L, some 7⟩, ⟨false, .L, some 23⟩)
      , (⟨false, .L, some 24⟩, ⟨true, .L, some 6⟩)
      , (⟨false, .L, some 9⟩, ⟨true, .L, some 21⟩)
      , (⟨true, .L, some 24⟩, ⟨true, .L, some 8⟩)
      , (⟨true, .R, some 11⟩, ⟨true, .R, some 22⟩)
      , (⟨true, .L, some 2⟩, ⟨false, .R, some 12⟩)
      , (⟨false, .R, some 11⟩, ⟨true, .L, some 16⟩)
      , (⟨false, .R, some 13⟩, ⟨false, .R, some 14⟩)
      , (⟨false, .L, some 14⟩, ⟨true, .L, some 1⟩)
      , (⟨false, .L, some 16⟩, ⟨true, .R, some 20⟩)
      , (⟨true, .R, some 17⟩, ⟨true, .L, some 15⟩)
      , (⟨false, .R, some 18⟩, ⟨true, .R, some 13⟩)
      , (⟨false, .R, some 17⟩, ⟨true, .R, some 17⟩)
      , (⟨false, .L, some 1⟩, ⟨true, .L, some 2⟩)
      , (⟨false, .R, some 15⟩, ⟨true, .R, some 20⟩)
      , (⟨true, .R, some 3⟩, ⟨true, .L, some 8⟩)
      , (⟨false, .R, some 11⟩, ⟨false, .R, some 10⟩)
      , (⟨true, .R, some 3⟩, ⟨true, .R, some 0⟩)
      , (⟨false, .R, some 25⟩, ⟨false, .R, some 23⟩)
      , (⟨false, .R, some 3⟩, ⟨false, .R, some 3⟩)
      ] }

theorem spec_binding :
    Spec.parseMachine machineTm = some machine ∧ machine.entry = 0 ∧ machine.table.length = 26 := by
  decide

/-- The row permutation (also applied to all transition destinations). -/
def rename (q : Nat) : Nat := if q = 0 then 19 else if q = 19 then 0 else q

private def renameTrans (tr : Spec.Trans) : Spec.Trans :=
  { tr with next := tr.next.map rename }

private def renameRow (row : Spec.Trans × Spec.Trans) : Spec.Trans × Spec.Trans :=
  (renameTrans row.1, renameTrans row.2)

private def renameConfig (c : Spec.Config) : Spec.Config :=
  { c with state := c.state.map rename }

set_option maxRecDepth 4096 in
private theorem lookup (q : Nat) :
    Spec.lookupRow machine.table (rename q) =
      (Spec.lookupRow M26.table q).map renameRow := by
  by_cases h : q < 26
  · have hq : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 ∨ q = 17 ∨ q = 18 ∨ q = 19 ∨ q = 20 ∨ q = 21 ∨ q = 22 ∨ q = 23 ∨ q = 24 ∨ q = 25 := by omega
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hr : rename q = q := by
      simp [rename, show q ≠ 0 by omega, show q ≠ 19 by omega]
    rw [hr, (PATrace.lookupRow_none_iff machine.table q).2 (by rw [spec_binding.2.2]; omega),
      (PATrace.lookupRow_none_iff M26.table q).2 (by rw [m26_numStates]; omega)]
    rfl

private theorem step_rename (c : Spec.Config) :
    Spec.step machine (renameConfig c) = renameConfig (Spec.step M26 c) := by
  rcases c with ⟨state, head, tape⟩
  cases state with
  | none => rfl
  | some q =>
    simp only [renameConfig, Option.map_some, Spec.step]
    rw [lookup]
    cases Spec.lookupRow M26.table q with
    | none => rfl
    | some row =>
      rcases row with ⟨a, b⟩
      by_cases h : tape head = true <;> simp [renameRow, renameTrans, h]

private theorem run_rename (t : Nat) :
    Spec.run machine t = renameConfig (Spec.run M26 t) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Spec.run, ih, step_rename]

/-- Both numbering conventions mark exactly the same time indices. -/
theorem marked_trace_same (t : Nat) :
    MarkedBeepAt machine 11 false t ↔ MarkedBeepAt M26 11 false t := by
  unfold MarkedBeepAt
  rw [run_rename]
  have state_check (s : Option Nat) : s.map rename = some 11 ↔ s = some 11 := by
    cases s with
    | none => simp
    | some q =>
      by_cases h0 : q = 0
      · simp [h0, rename]
      · by_cases h19 : q = 19
        · simp [h19, rename]
        · simp [rename, h0, h19]
  change ((Spec.run M26 t).state.map rename = some 11 ∧ _) ↔ _
  rw [state_check]
  rfl

noncomputable def simulation : SimulatesMarkedStairWorm machine 11 false where
  tDisp := Main.sim26.tDisp
  U := Main.sim26.U
  hInit := Main.sim26.hInit
  C_step := Main.sim26.C_step
  d_step := Main.sim26.d_step
  hStepTime := Main.sim26.hStepTime
  hPos j h := by
    obtain ⟨quiet, next⟩ := Main.sim26.hPos j h
    exact ⟨fun t lo hi mark => quiet t lo hi ((marked_trace_same t).mp mark), next⟩
  hRestart j h := by
    obtain ⟨⟨t, lo, hi, mark⟩, size, next⟩ := Main.sim26.hRestart j h
    exact ⟨⟨t, lo, hi, (marked_trace_same t).mpr mark⟩, size, next⟩

/-- After every cutoff, the literal public entry-0 table fires its marked arm. -/
theorem never_stops_beeping (cutoff : Nat) :
    ∃ t : Nat, cutoff < t ∧
      (Spec.run machine t).state = some 11 ∧
      (Spec.run machine t).tape (Spec.run machine t).head = false := by
  obtain ⟨t, ht, mark⟩ := marked_stair_worm_beeps_infinitely_often simulation (cutoff + 1)
  exact ⟨t, Nat.lt_of_succ_le ht, mark⟩

/-- PA neither proves nor refutes infinite marked beeping of the public table. -/
theorem pa_independence :
    ¬ Spec.PA.Derives (markedBeepsInfinitelyOftenForm machine 11 false) ∧
    ¬ Spec.PA.Derives (.neg (markedBeepsInfinitelyOftenForm machine 11 false)) :=
  ⟨marked_stair_worm_pa_not_derives_infinitely_often simulation,
   marked_stair_worm_pa_not_derives_neg_infinitely_often simulation⟩

#print axioms spec_binding
#print axioms never_stops_beeping
#print axioms pa_independence

end BeeperPA.Stair26.PublicTable

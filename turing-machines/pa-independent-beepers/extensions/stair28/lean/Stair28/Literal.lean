import TMLib.Generic.Parse
import TMLib.Generic.Observers

namespace Stair28

open TMLib.Generic
open Geometry (LR)

abbrev State := Fin 7
abbrev Ink := Fin 7
abbrev Instruction := Arm 7 7 LR
abbrev Configuration := Config 7 7 Int

abbrev FETCH : State := 0
abbrev SHELF : State := 1
abbrev STRIP : State := 2
abbrev FX : State := 3
abbrev FU : State := 4
abbrev RESTORE : State := 5
abbrev HIGH : State := 6

abbrev G : Ink := 0
abbrev X : Ink := 1
abbrev U : Ink := 2
abbrev O : Ink := 3
abbrev P : Ink := 4
abbrev E : Ink := 5
abbrev B : Ink := 6

def a (w : Ink) (d : LR) (q : State) (m : Bool := false) : Option Instruction :=
  some ⟨w, d, some q, m⟩

/-- The hand-authored role table. No runtime file or search artifact is a
dependency of the proof term. The independent parser is checked below. -/
def trans (q : State) (r : Ink) : Option Instruction :=
  match q.val, r.val with
  | 0, 0 => a B .right SHELF
  | 0, 1 => a G .left FX
  | 0, 4 => a P .left FU
  | 1, 0 => a P .left RESTORE true
  | 1, 1 => a E .right STRIP
  | 1, 4 => a B .right SHELF
  | 2, 1 => a O .right STRIP
  | 2, 4 => a P .right RESTORE
  | 3, 0 => a P .right RESTORE
  | 3, 1 => a X .left FX
  | 3, 3 => a X .right RESTORE
  | 3, 4 => a U .left FX
  | 3, 5 => a E .right HIGH
  | 3, 6 => a X .right RESTORE
  | 4, 0 => a G .right RESTORE
  | 4, 1 => a X .left FU
  | 4, 3 => a X .left FU
  | 4, 4 => a U .left FU
  | 4, 5 => a P .right RESTORE
  | 4, 6 => a P .right RESTORE
  | 5, 0 => a X .left FETCH
  | 5, 1 => a X .right RESTORE
  | 5, 2 => a P .right RESTORE
  | 5, 4 => a P .left FETCH
  | 5, 6 => a P .left FX
  | 6, 0 => a X .right STRIP
  | 6, 1 => a X .right HIGH
  | 6, 2 => a P .right HIGH
  | _, _ => none

def machine : Machine 7 7 Int LR := ⟨Geometry.line, trans, FETCH, G, 0⟩

def tableText : String :=
  "entry=0\n" ++
  "0 6R1 0L3 --- --- 4L4 --- ---\n" ++
  "1 4L5 5R2 --- --- 6R1 --- ---\n" ++
  "2 --- 3R2 --- --- 4R5 --- ---\n" ++
  "3 4R5 1L3 --- 1R5 2L3 5R6 1R5\n" ++
  "4 0R5 1L4 --- 1L4 2L4 4R5 4R5\n" ++
  "5 1L0 1R5 4R5 --- 4L0 --- 4L3\n" ++
  "6 1R2 1R6 4R6 --- --- --- ---\n"

def eventText : String := "state\tread\tlabel\n1\t0\tbeep\n"

abbrev Descriptor := Nat × LR × Option Nat × Bool
def describe {n k} (arm : Arm n k LR) : Descriptor :=
  (arm.write.val, arm.move, arm.next.map Fin.val, arm.marked)

def slots {n k} (M : Machine n k Int LR) : List (List (Option Descriptor)) :=
  List.ofFn fun q => List.ofFn fun r => (M.transition q r).map describe

def summary {n k} (M : Machine n k Int LR) :
    Nat × Nat × Nat × Nat × Int × List (List (Option Descriptor)) :=
  (n,k,M.start.val,M.blank.val,M.startHead,slots M)

local instance : DecidableEq Descriptor := inferInstance
local instance : DecidableEq (Option Descriptor) := inferInstance
local instance : DecidableEq (List (Option Descriptor)) := inferInstance
local instance : DecidableEq (List (List (Option Descriptor))) := inferInstance

/-- Executable independent parse-to-table check; it is not an axiom or
a dependency of the arithmetic proofs below. -/
def parsedMatches : Bool :=
  decide ((match Parse.load Geometry.line Parse.lineMove (0 : Int) 0 tableText eventText with
     | .ok parsed => some (summary parsed.machine)
     | .error _ => none) = some (summary machine))

theorem counts :
    let all := (slots machine).flatten
    (all.length,(all.filter Option.isSome).length,(all.filter Option.isNone).length) =
      (49,28,21) := by decide

theorem only_mark :
    ∀ (q : State) (r : Ink),
      ((trans q r).any Arm.marked = true) ↔ q = SHELF ∧ r = G := by decide

theorem no_explicit_halt :
    ∀ (q : State) (r : Ink), (trans q r).any (fun t => t.next.isNone) = false := by decide

theorem beeps_exactly (c : Configuration) :
    (machine.step c).2.beep = true ↔ c.state = some SHELF ∧ c.tape c.head = G := by
  cases hs : c.state with
  | none => simp [Machine.step, hs, Tick.beep]
  | some q =>
    have hm := only_mark q (c.tape c.head)
    cases ht : trans q (c.tape c.head) with
    | none =>
      simp [Machine.step, machine, hs, ht, Tick.beep]
      simpa [ht] using hm
    | some t =>
      have hm' : t.marked = true ↔ q = SHELF ∧ c.tape c.head = G := by simpa [ht] using hm
      simpa [Machine.step, machine, hs, ht, Tick.beep] using hm'

theorem event_exactly (t : Nat) :
    machine.eventSystem.BeepAt t ↔
      (machine.run t).state = some SHELF ∧ (machine.run t).tape (machine.run t).head = G := by
  rw [machine.eventSystem_beep, beeps_exactly]

end Stair28

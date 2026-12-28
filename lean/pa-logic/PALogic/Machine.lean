import Init

/-! # Binary machines and parsers -/
set_option autoImplicit false

namespace PALogic.Spec

/-! ## 1. Two-Way Infinite Binary Turing Machines & Marked Transitions -/

inductive Dir where
  | L | R
  deriving DecidableEq, Repr

def Dir.stepHead : Dir → Int → Int
  | .L, h => h - 1
  | .R, h => h + 1

/-- One transition arm: written symbol, head move, and next working state (`none` = Halt). -/
structure Trans where
  write : Bool
  dir   : Dir
  next  : Option Nat
  deriving DecidableEq, Repr

/-- Transition table: state `q` has `(onFalse, onTrue)`. -/
abbrev Table := List (Trans × Trans)

/-- Complete binary Turing machine specification with blank-start state `entry`. -/
structure Machine where
  entry : Nat
  table : Table
  deriving DecidableEq, Repr

structure Config where
  state : Option Nat
  head  : Int
  tape  : Int → Bool

def initConfig (M : Machine) : Config :=
  { state := some M.entry, head := 0, tape := fun _ => false }

def lookupRow (T : Table) : Nat → Option (Trans × Trans)
  | 0 => match T with | [] => none | r :: _ => some r
  | q + 1 => match T with | [] => none | _ :: rs => lookupRow rs q

def step (M : Machine) (c : Config) : Config :=
  match c.state with
  | none => c
  | some q =>
    match lookupRow M.table q with
    | none => { c with state := none }
    | some (tr0, tr1) =>
      let tr := if c.tape c.head then tr1 else tr0
      { state := tr.next
      , head  := tr.dir.stepHead c.head
      , tape  := fun p => if p = c.head then tr.write else c.tape p }

def run (M : Machine) : Nat → Config
  | 0     => initConfig M
  | t + 1 => step M (run M t)

/-- State-visit convention: transition `t` enters working state `qBeep`. -/
def BeepAt (M : Machine) (qBeep : Nat) (t : Nat) : Prop :=
  (run M (t + 1)).state = some qBeep

def BeepsInfinitelyOften (M : Machine) (qBeep : Nat) : Prop :=
  ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ BeepAt M qBeep t

def beepCount (M : Machine) (qBeep : Nat) : Nat → Nat
  | 0     => 0
  | t + 1 => beepCount M qBeep t + (if (run M (t + 1)).state == some qBeep then 1 else 0)

def BeepsInfinitelyManyTimes (M : Machine) (qBeep : Nat) : Prop :=
  ∀ n : Nat, ∃ t : Nat, n < beepCount M qBeep t

/-- Single-marked-transition convention: step `t` (starting from `run M t`) fires
    the marked read arm `(qMark, symMark)`, matching `Shared.Beeping.Machines.Machine.singleMarked`. -/
def MarkedBeepAt (M : Machine) (qMark : Nat) (symMark : Bool) (t : Nat) : Prop :=
  (run M t).state = some qMark ∧ (run M t).tape (run M t).head = symMark

/-- `M` fires the marked transition `(qMark, symMark)` at arbitrarily large times. -/
def MarkedBeepsInfinitelyOften (M : Machine) (qMark : Nat) (symMark : Bool) : Prop :=
  ∀ N : Nat, ∃ t : Nat, N ≤ t ∧ MarkedBeepAt M qMark symMark t

/-- Number of steps in `0 .. t-1` at which `M` fires the marked transition `(qMark, symMark)`. -/
def markedBeepCount (M : Machine) (qMark : Nat) (symMark : Bool) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    markedBeepCount M qMark symMark t +
      if ((run M t).state == some qMark) && ((run M t).tape (run M t).head == symMark)
      then 1 else 0

/-- `M` accumulates arbitrarily many firings of `(qMark, symMark)`. -/
def MarkedBeepsInfinitelyManyTimes (M : Machine) (qMark : Nat) (symMark : Bool) : Prop :=
  ∀ n : Nat, ∃ t : Nat, n < markedBeepCount M qMark symMark t

/-- Trivial 1-state positive-control machine that fires `(0, false)` on every step from blank. -/
def trivialBeeper : Machine :=
  { entry := 0
  , table := [({ write := false, dir := .R, next := some 0 },
               { write := false, dir := .R, next := some 0 })] }

/-! ### Exact Text Parser for Marked `.tm` Files (`entry q0` / `mark q3 0` / `qi 0Lqj 1Rqk`) -/

def splitBy (delim : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitBy delim cs with
    | [] => [[c]]
    | w :: ws => if c = delim then [] :: w :: ws else (c :: w) :: ws

def parseDigit : Char → Option Nat
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3 | '4' => some 4
  | '5' => some 5 | '6' => some 6 | '7' => some 7 | '8' => some 8 | '9' => some 9
  | _   => none

def parseNatAux : Nat → List Char → Option Nat
  | acc, [] => some acc
  | acc, c :: cs =>
    match parseDigit c with
    | none => none
    | some d => parseNatAux (10 * acc + d) cs

def parseNat : List Char → Option Nat
  | [] => none
  | cs => parseNatAux 0 cs

def parseTrans : List Char → Option Trans
  | b :: d :: rest =>
    let wOpt := if b = '0' then some false else if b = '1' then some true else none
    let dOpt := if d = 'L' then some Dir.L else if d = 'R' then some Dir.R else none
    let qOpt : Option (Option Nat) :=
      if rest = ['H'] then some none else Option.map some (parseNat rest)
    match wOpt, dOpt, qOpt with
    | some w, some dir, some nxt => some { write := w, dir := dir, next := nxt }
    | _, _, _ => none
  | _ => none

def parseTableRows : Nat → List (List Char) → Option Table
  | _, [] => some []
  | idx, line :: lines =>
    match (splitBy ' ' line).filter (fun w => !w.isEmpty) with
    | [qStr, a0Str, a1Str] =>
      match parseNat qStr, parseTrans a0Str, parseTrans a1Str, parseTableRows (idx + 1) lines with
      | some q, some tr0, some tr1, some rest =>
        if q = idx then some ((tr0, tr1) :: rest) else none
      | _, _, _, _ => none
    | _ => none

def parseMachine (text : String) : Option Machine :=
  let clean := text.toList.filter (fun c => c != '\r')
  match (splitBy '\n' clean).filter (fun l => !l.isEmpty) with
  | hdr :: rows =>
    match splitBy '=' hdr with
    | [['e','n','t','r','y'], eStr] =>
      match parseNat eStr, parseTableRows 0 rows with
      | some e, some tbl => some { entry := e, table := tbl }
      | _, _ => none
    | _ => none
  | [] => none


def parseQState : List Char → Option Nat
  | 'q' :: cs => parseNat cs
  | _ => none

def parseBit : List Char → Option Bool
  | ['0'] => some false
  | ['1'] => some true
  | _ => none

def parseQTrans : List Char → Option Trans
  | b :: d :: rest =>
    let wOpt := if b = '0' then some false else if b = '1' then some true else none
    let dOpt := if d = 'L' then some Dir.L else if d = 'R' then some Dir.R else none
    let qOpt : Option (Option Nat) :=
      if rest = ['H'] then some none else Option.map some (parseQState rest)
    match wOpt, dOpt, qOpt with
    | some w, some dir, some nxt => some { write := w, dir := dir, next := nxt }
    | _, _, _ => none
  | _ => none

def parseQTableRows : Nat → List (List Char) → Option Table
  | _, [] => some []
  | idx, line :: lines =>
    match (splitBy ' ' line).filter (fun w => !w.isEmpty) with
    | [qStr, a0Str, a1Str] =>
      match parseQState qStr, parseQTrans a0Str, parseQTrans a1Str, parseQTableRows (idx + 1) lines with
      | some q, some tr0, some tr1, some rest =>
        if q = idx then some ((tr0, tr1) :: rest) else none
      | _, _, _, _ => none
    | _ => none

/-- Parse a `.tm` file with `entry q<e>`, `mark q<m> <0|1>`, and rows `q<i> <arm0> <arm1>`. -/
def parseMarkedMachine (text : String) : Option (Machine × Nat × Bool) :=
  let clean := text.toList.filter (fun c => c != '\r')
  match (splitBy '\n' clean).filter (fun l => !l.isEmpty) with
  | hdr1 :: hdr2 :: rows =>
    let w1 := (splitBy ' ' hdr1).filter (fun w => !w.isEmpty)
    let w2 := (splitBy ' ' hdr2).filter (fun w => !w.isEmpty)
    match w1, w2 with
    | [['e','n','t','r','y'], eStr], [['m','a','r','k'], mStr, bStr] =>
      match parseQState eStr, parseQState mStr, parseBit bStr, parseQTableRows 0 rows with
      | some e, some qm, some sym, some tbl =>
        some ({ entry := e, table := tbl }, qm, sym)
      | _, _, _, _ => none
    | _, _ => none
  | _ => none


end PALogic.Spec

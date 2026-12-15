import TMLib.Beeping
import TMLib.Halting
import TMLib.Stream

/-!
# `TMLib.Parse`

Verified pure-Lean (`Init` / `Std`) parsers, decidable well-formedness predicates,
and compilation bridges for Mira Turing machine and observer table formats:
1. Compact two-column `.tm` files (`entry=<q>` + `q w0d0n0 w1d1n1`, supporting
   both total transitions like `0R17` and halting transitions `1RH`, `0LZ`, `halt`, `---`).
2. Standard Busy Beaver (`BB`) string format (`1RB0LA_1LC1RZ`, `1RB0LA_1LC---`).
3. Explicit row `.tm` format (`#! start ...` + `q read write dir next [flag]`).
4. Transition observer tables `events.tsv` (`state\tread\tlabel`), compiling to
   `Shared.Beeping.Machines.Flags` and `TMLib.Stream.BitLabels`.
-/

namespace TMLib.Parse

open Shared.Beeping Shared.Beeping.Machines
open TMLib.Halting TMLib.Stream

/-! ### Total Character-List Lexing Utilities -/

/-- Horizontal / inline ASCII whitespace. -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\r' || c == '\n'

private def dropLeadingWs : List Char → List Char
  | [] => []
  | c :: cs => if isWs c then dropLeadingWs cs else c :: cs

/-- Trim leading and trailing ASCII whitespace on a `List Char`. -/
def trimChars (cs : List Char) : List Char :=
  (dropLeadingWs (dropLeadingWs cs).reverse).reverse

/-- Trim leading and trailing ASCII whitespace on a `String`. -/
def trimStr (s : String) : String :=
  String.ofList (trimChars s.toList)

/-- Split `cs` on `sep`, preserving empty fields (needed for TSV). -/
def splitByChar (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    if c == sep then
      [] :: splitByChar sep cs
    else
      match splitByChar sep cs with
      | [] => [[c]]
      | h :: t => (c :: h) :: t

/-- Split a `String` into lines (`'\n'`-delimited, stripping `'\r'`). -/
def splitLines (s : String) : List String :=
  (splitByChar '\n' (s.toList.filter (· != '\r'))).map String.ofList

private def splitWsAux : List Char → List Char → List String
  | [], [] => []
  | [], acc => [String.ofList acc.reverse]
  | c :: cs, [] =>
    if isWs c then splitWsAux cs [] else splitWsAux cs [c]
  | c :: cs, acc =>
    if isWs c then
      String.ofList acc.reverse :: splitWsAux cs []
    else
      splitWsAux cs (c :: acc)

/-- Split a `String` into non-empty whitespace-separated tokens. -/
def splitFields (s : String) : List String :=
  splitWsAux s.toList []

private def parseNatDigits : List Char → Nat → Option Nat
  | [], acc => some acc
  | c :: cs, acc =>
    if '0' ≤ c ∧ c ≤ '9' then
      parseNatDigits cs (acc * 10 + (c.toNat - '0'.toNat))
    else
      none

/-- Parse an unsigned decimal natural number. -/
def parseNat (s : String) : Option Nat :=
  match trimChars s.toList with
  | [] => none
  | c :: cs =>
    if '0' ≤ c ∧ c ≤ '9' then
      parseNatDigits cs (c.toNat - '0'.toNat)
    else
      none

/-- Parse a signed decimal integer. -/
def parseInt (s : String) : Option Int :=
  match trimChars s.toList with
  | '-' :: cs =>
    match cs with
    | [] => none
    | _ => (parseNat (String.ofList cs)).map (fun n => - (Int.ofNat n))
  | '+' :: cs =>
    match cs with
    | [] => none
    | _ => (parseNat (String.ofList cs)).map Int.ofNat
  | cs => (parseNat (String.ofList cs)).map Int.ofNat

/-- Parse `'0'`/`"0"`/`"false"` as `false` and `'1'`/`"1"`/`"true"` as `true`. -/
def parseBit (s : String) : Option Bool :=
  let t := trimStr s
  if t == "0" || t == "false" then some false
  else if t == "1" || t == "true" then some true
  else none

/-- Parse `'L'`/`'l'` as `Dir.left` and `'R'`/`'r'` as `Dir.right`. -/
def parseDirChar (c : Char) : Option Dir :=
  if c == 'L' || c == 'l' then some .left
  else if c == 'R' || c == 'r' then some .right
  else none

def parseDir (s : String) : Option Dir :=
  match trimChars s.toList with
  | [c] => parseDirChar c
  | _ => none

/-! ### Parsed Machine AST and Decidable Well-Formedness -/

/-- Unindexed parsed transition action (`next = none` is Radó write-move-halt). -/
structure RawTrans where
  write : Bool
  dir : Dir
  next : Option Nat
  beep : Bool := false
  deriving DecidableEq, Repr

/-- Parsed state entry storing both symbol branches (`read = 0`, `read = 1`). -/
structure RawStateRow where
  state : Nat
  onZero : Option RawTrans
  onOne : Option RawTrans
  deriving DecidableEq, Repr

/-- Parsed Turing machine representation prior to `Fin numStates` refinement. -/
structure ParsedTM where
  numStates : Nat
  entry : Nat := 0
  blank : Bool := false
  startHead : Int := 0
  beepState : Option Nat := none
  rows : List RawStateRow
  deriving DecidableEq, Repr

/-- Target state index (if not halting) lies within `0 ..< numStates`. -/
def RawTrans.WellFormed (numStates : Nat) (tr : RawTrans) : Prop :=
  match tr.next with
  | none => True
  | some q => q < numStates

/-- Transition targets an in-range working state `q < numStates` (never halts). -/
def RawTrans.WellFormedTotal (numStates : Nat) (tr : RawTrans) : Prop :=
  match tr.next with
  | none => False
  | some q => q < numStates

instance (numStates : Nat) (tr : RawTrans) : Decidable (tr.WellFormed numStates) := by
  unfold RawTrans.WellFormed
  cases tr.next with
  | none => exact isTrue trivial
  | some q => exact inferInstanceAs (Decidable (q < numStates))

instance (numStates : Nat) (tr : RawTrans) : Decidable (tr.WellFormedTotal numStates) := by
  unfold RawTrans.WellFormedTotal
  cases tr.next with
  | none => exact isFalse not_false
  | some q => exact inferInstanceAs (Decidable (q < numStates))

/-- An optional transition slot is well-formed when any present action is well-formed. -/
def SlotWellFormed (numStates : Nat) (slot : Option RawTrans) : Prop :=
  match slot with
  | none => True
  | some tr => tr.WellFormed numStates

/-- An optional transition slot is total and well-formed when present and non-halting. -/
def SlotWellFormedTotal (numStates : Nat) (slot : Option RawTrans) : Prop :=
  match slot with
  | none => False
  | some tr => tr.WellFormedTotal numStates

instance (numStates : Nat) (slot : Option RawTrans) : Decidable (SlotWellFormed numStates slot) := by
  unfold SlotWellFormed
  cases slot with
  | none => exact isTrue trivial
  | some tr => exact inferInstance

instance (numStates : Nat) (slot : Option RawTrans) :
    Decidable (SlotWellFormedTotal numStates slot) := by
  unfold SlotWellFormedTotal
  cases slot with
  | none => exact isFalse not_false
  | some tr => exact inferInstance

theorem SlotWellFormedTotal.toWellFormed {numStates : Nat} {slot : Option RawTrans}
    (h : SlotWellFormedTotal numStates slot) : SlotWellFormed numStates slot := by
  cases slot with
  | none => cases h
  | some tr =>
    rcases tr with ⟨w, d, nxt, b⟩
    cases nxt with
    | none => cases h
    | some q => exact h

/-- Indexed canonical row list check: `rows` has length `idx + rest` and states `idx, idx+1, ...`. -/
def IndexedRowsWF (numStates : Nat) : Nat → List RawStateRow → Prop
  | _, [] => True
  | idx, r :: rs =>
    r.state = idx ∧
    SlotWellFormed numStates r.onZero ∧
    SlotWellFormed numStates r.onOne ∧
    IndexedRowsWF numStates (idx + 1) rs

/-- Indexed canonical total row list check. -/
def IndexedRowsWFTotal (numStates : Nat) : Nat → List RawStateRow → Prop
  | _, [] => True
  | idx, r :: rs =>
    r.state = idx ∧
    SlotWellFormedTotal numStates r.onZero ∧
    SlotWellFormedTotal numStates r.onOne ∧
    IndexedRowsWFTotal numStates (idx + 1) rs

instance (numStates : Nat) : (idx : Nat) → (rs : List RawStateRow) →
    Decidable (IndexedRowsWF numStates idx rs)
  | _, [] => isTrue trivial
  | idx, _ :: rs =>
    haveI := instDecidableIndexedRowsWF numStates (idx + 1) rs
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

instance (numStates : Nat) : (idx : Nat) → (rs : List RawStateRow) →
    Decidable (IndexedRowsWFTotal numStates idx rs)
  | _, [] => isTrue trivial
  | idx, _ :: rs =>
    haveI := instDecidableIndexedRowsWFTotal numStates (idx + 1) rs
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem IndexedRowsWFTotal.toWF {numStates : Nat} :
    ∀ {idx : Nat} {rs : List RawStateRow},
      IndexedRowsWFTotal numStates idx rs → IndexedRowsWF numStates idx rs
  | _, [], _ => trivial
  | _, _ :: _, ⟨hs, h0, h1, hrest⟩ =>
    ⟨hs, h0.toWellFormed, h1.toWellFormed, hrest.toWF⟩

theorem indexedRowsWF_getElem {numStates : Nat} :
    ∀ {idx : Nat} {rs : List RawStateRow} (_ : IndexedRowsWF numStates idx rs)
      (k : Nat) (hk : k < rs.length),
      rs[k].state = idx + k ∧
      SlotWellFormed numStates rs[k].onZero ∧
      SlotWellFormed numStates rs[k].onOne
  | _, [], _, _, hk => by simp at hk
  | idx, r :: rs, ⟨hs, h0, h1, _⟩, 0, _ => by
    simp [hs, h0, h1]
  | idx, _ :: rs, ⟨_, _, _, hrest⟩, k + 1, hk => by
    have hk' : k < rs.length := by simpa using hk
    have ih := indexedRowsWF_getElem hrest k hk'
    refine ⟨?_, ih.2.1, ih.2.2⟩
    simp only [List.getElem_cons_succ, ih.1]
    omega

theorem indexedRowsWFTotal_getElem {numStates : Nat} :
    ∀ {idx : Nat} {rs : List RawStateRow} (_ : IndexedRowsWFTotal numStates idx rs)
      (k : Nat) (hk : k < rs.length),
      rs[k].state = idx + k ∧
      SlotWellFormedTotal numStates rs[k].onZero ∧
      SlotWellFormedTotal numStates rs[k].onOne
  | _, [], _, _, hk => by simp at hk
  | idx, r :: rs, ⟨hs, h0, h1, _⟩, 0, _ => by
    simp [hs, h0, h1]
  | idx, _ :: rs, ⟨_, _, _, hrest⟩, k + 1, hk => by
    have hk' : k < rs.length := by simpa using hk
    have ih := indexedRowsWFTotal_getElem hrest k hk'
    refine ⟨?_, ih.2.1, ih.2.2⟩
    simp only [List.getElem_cons_succ, ih.1]
    omega

/-- Optional beep state (if specified) is in range. -/
def BeepStateWF (numStates : Nat) : Option Nat → Prop
  | none => True
  | some b => b < numStates

instance (numStates : Nat) (mb : Option Nat) : Decidable (BeepStateWF numStates mb) := by
  cases mb with
  | none => exact isTrue trivial
  | some b => exact inferInstanceAs (Decidable (b < numStates))

/-- Decidable well-formedness predicate for a partial/halting `ParsedTM`:
positive state count, valid `entry` (and optional `beepState`), exact canonical
state rows `0 ..< numStates`, and all non-halting transitions in range. -/
def ParsedTM.WellFormed (tm : ParsedTM) : Prop :=
  0 < tm.numStates ∧
  tm.entry < tm.numStates ∧
  BeepStateWF tm.numStates tm.beepState ∧
  tm.rows.length = tm.numStates ∧
  IndexedRowsWF tm.numStates 0 tm.rows

/-- Decidable well-formedness predicate for a total `ParsedTM` (no `---` or `H` transitions). -/
def ParsedTM.WellFormedTotal (tm : ParsedTM) : Prop :=
  0 < tm.numStates ∧
  tm.entry < tm.numStates ∧
  BeepStateWF tm.numStates tm.beepState ∧
  tm.rows.length = tm.numStates ∧
  IndexedRowsWFTotal tm.numStates 0 tm.rows

instance (tm : ParsedTM) : Decidable tm.WellFormed :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

instance (tm : ParsedTM) : Decidable tm.WellFormedTotal :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem ParsedTM.WellFormedTotal.toWellFormed {tm : ParsedTM}
    (h : tm.WellFormedTotal) : tm.WellFormed :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.toWF⟩

/-! ### Verified Compilation to `Halting.Machine` and `Shared.Beeping.Machines.Machine` -/

/-- Refine a well-formed `Option RawTrans` into an `Option (Halting.Trans n)`. -/
def compileSlot (n : Nat) (slot : Option RawTrans) (h : SlotWellFormed n slot) :
    Option (Halting.Trans n) :=
  match slot, h with
  | none, _ => none
  | some tr, htr =>
    match hnext : tr.next with
    | none => some ⟨tr.write, tr.dir, none, tr.beep⟩
    | some q =>
      have hq : q < n := by
        dsimp [SlotWellFormed, RawTrans.WellFormed] at htr
        rw [hnext] at htr
        exact htr
      some ⟨tr.write, tr.dir, some ⟨q, hq⟩, tr.beep⟩

/-- Refine a total `Option RawTrans` directly into a `Shared.Beeping.Machines.Row n`. -/
def compileRowTotal (n : Nat) (slot : Option RawTrans) (h : SlotWellFormedTotal n slot) :
    Shared.Beeping.Machines.Row n :=
  match slot, h with
  | none, hslot => False.elim hslot
  | some tr, htr =>
    match hnext : tr.next with
    | none => False.elim (by
        dsimp [SlotWellFormedTotal, RawTrans.WellFormedTotal] at htr
        rw [hnext] at htr
        exact htr)
    | some q =>
      have hq : q < n := by
        dsimp [SlotWellFormedTotal, RawTrans.WellFormedTotal] at htr
        rw [hnext] at htr
        exact htr
      ⟨tr.write, tr.dir.toMove, ⟨q, hq⟩, tr.beep⟩

theorem compileSlot_isTotalSlot {n : Nat} (slot : Option RawTrans)
    (h : SlotWellFormedTotal n slot) :
    Halting.IsTotalSlot (compileSlot n slot h.toWellFormed) := by
  cases slot with
  | none => cases h
  | some tr =>
    rcases tr with ⟨w, d, nxt, b⟩
    cases nxt with
    | none => cases h
    | some q =>
      dsimp [SlotWellFormedTotal, RawTrans.WellFormedTotal] at h
      exact ⟨⟨w, d, some ⟨q, h⟩, b⟩, ⟨q, h⟩, rfl, rfl⟩

theorem slotToRow_compileSlot_eq {n : Nat} (slot : Option RawTrans)
    (h : SlotWellFormedTotal n slot) :
    Halting.slotToRow (compileSlot n slot h.toWellFormed) (compileSlot_isTotalSlot slot h) =
      compileRowTotal n slot h := by
  cases slot with
  | none => cases h
  | some tr =>
    rcases tr with ⟨w, d, nxt, b⟩
    cases nxt with
    | none => cases h
    | some q => rfl

/-- Compile a well-formed `ParsedTM` into a `TMLib.Halting.Machine tm.numStates`. -/
def ParsedTM.toHaltingMachine (tm : ParsedTM) (h : tm.WellFormed) :
    Halting.Machine tm.numStates where
  rows := Vector.ofFn fun q =>
    let hk : q.1 < tm.rows.length := by rw [h.2.2.2.1]; exact q.2
    let hrow := indexedRowsWF_getElem h.2.2.2.2 q.1 hk
    (compileSlot tm.numStates tm.rows[q.1].onZero hrow.2.1,
     compileSlot tm.numStates tm.rows[q.1].onOne hrow.2.2)
  start := ⟨tm.entry, h.2.1⟩
  blank := tm.blank
  startHead := tm.startHead

/-- Compile a total well-formed `ParsedTM` into `Shared.Beeping.Machines.Machine tm.numStates`. -/
def ParsedTM.toSharedMachine (tm : ParsedTM) (h : tm.WellFormedTotal) :
    Shared.Beeping.Machines.Machine tm.numStates where
  table := ⟨Vector.ofFn fun q =>
    let hk : q.1 < tm.rows.length := by rw [h.2.2.2.1]; exact q.2
    let hrow := indexedRowsWFTotal_getElem h.2.2.2.2 q.1 hk
    (compileRowTotal tm.numStates tm.rows[q.1].onZero hrow.2.1,
     compileRowTotal tm.numStates tm.rows[q.1].onOne hrow.2.2)⟩
  start := ⟨tm.entry, h.2.1⟩
  blank := tm.blank
  startHead := tm.startHead

/-- A `WellFormedTotal` parsed machine compiles to a `Halting.IsTotalMachine`. -/
theorem ParsedTM.isTotal_toHaltingMachine (tm : ParsedTM) (h : tm.WellFormedTotal) :
    Halting.IsTotalMachine (tm.toHaltingMachine h.toWellFormed) := by
  intro q read
  have hk : q.1 < tm.rows.length := by rw [h.2.2.2.1]; exact q.2
  have htot := indexedRowsWFTotal_getElem h.2.2.2.2 q.1 hk
  cases read <;>
    simpa [ParsedTM.toHaltingMachine, Halting.Machine.trans] using
      compileSlot_isTotalSlot _ (by first | exact htot.2.1 | exact htot.2.2)

private theorem slotToRow_congr {n : Nat} {s₁ s₂ : Option (Halting.Trans n)}
    (heq : s₁ = s₂) (h₁ : Halting.IsTotalSlot s₁) (h₂ : Halting.IsTotalSlot s₂) :
    Halting.slotToRow s₁ h₁ = Halting.slotToRow s₂ h₂ := by
  subst heq
  rfl

/-- Compiling via `Halting.Machine` and bridging with `Halting.toShared` is definitionally
and propositionally identical to `ParsedTM.toSharedMachine`. -/
theorem ParsedTM.toShared_toHaltingMachine_eq (tm : ParsedTM) (h : tm.WellFormedTotal) :
    Halting.toShared (tm.toHaltingMachine h.toWellFormed) (tm.isTotal_toHaltingMachine h) =
      tm.toSharedMachine h := by
  dsimp [Halting.toShared, ParsedTM.toHaltingMachine, ParsedTM.toSharedMachine]
  congr 1
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  have hk : i < tm.rows.length := by rw [h.2.2.2.1]; exact hi
  have htot := indexedRowsWFTotal_getElem h.2.2.2.2 i hk
  apply Prod.ext
  · dsimp [Halting.Machine.trans]
    rw [← slotToRow_compileSlot_eq tm.rows[i].onZero htot.2.1]
    apply slotToRow_congr
    simp
  · dsimp [Halting.Machine.trans]
    rw [← slotToRow_compileSlot_eq tm.rows[i].onOne htot.2.2]
    apply slotToRow_congr
    simp

/-! ### `.tm` Parsers (Compact, Busy Beaver `BB`, and Explicit Row Format) -/

/-- Parse a compact transition token (`0L1`, `1R15`, `1RH`, `0LZ`, `---`, `halt`). -/
def parseCompactAction (tok : String) : Except String (Option RawTrans) :=
  let t := trimStr tok
  if t == "---" || t == "..." || t == "-" || t == "halt" || t == "HALT" || t == "H" then
    .ok none
  else
    match t.toList with
    | wChar :: dChar :: rest =>
      match parseBit (String.ofList [wChar]), parseDirChar dChar with
      | some w, some d =>
        let targetStr := String.ofList rest
        if targetStr == "H" || targetStr == "Z" || targetStr == "h" || targetStr == "z" ||
           targetStr == "halt" || targetStr == "HALT" then
          .ok (some ⟨w, d, none, false⟩)
        else
          match parseNat targetStr with
          | some q => .ok (some ⟨w, d, some q, false⟩)
          | none => .error s!"invalid target state in transition token '{t}'"
      | _, _ => .error s!"invalid write/move prefix in transition token '{t}'"
    | _ => .error s!"malformed transition token '{t}'"

private structure HeaderMeta where
  entry : Option Nat := none
  declaredStates : Option Nat := none
  blank : Bool := false
  startHead : Int := 0
  beepState : Option Nat := none

private def parseHeaderComment (metaAcc : HeaderMeta) (line : String) :
    Except String HeaderMeta := do
  let body := trimStr (String.ofList (line.toList.drop 2))
  match splitFields body with
  | ["start", v] =>
    match parseNat v with
    | some n => .ok { metaAcc with entry := some n }
    | none => .error s!"invalid #! start value '{v}'"
  | ["states", v] =>
    match parseNat v with
    | some n => .ok { metaAcc with declaredStates := some n }
    | none => .error s!"invalid #! states value '{v}'"
  | ["blank", v] =>
    match parseBit v with
    | some b => .ok { metaAcc with blank := b }
    | none => .error s!"invalid #! blank value '{v}'"
  | ["head", v] =>
    match parseInt v with
    | some h => .ok { metaAcc with startHead := h }
    | none => .error s!"invalid #! head value '{v}'"
  | ["beep", v] =>
    match parseNat v with
    | some b => .ok { metaAcc with beepState := some b }
    | none => .error s!"invalid #! beep value '{v}'"
  | _ => .ok metaAcc

/-- Assemble an unordered list of `RawStateRow`s into canonical order `0 ..< n`,
rejecting missing or duplicate states and checking target state bounds. -/
def finalizeRows (metaAcc : HeaderMeta) (rawRows : List RawStateRow) :
    Except String ParsedTM := do
  let n := match metaAcc.declaredStates with
    | some d => d
    | none => rawRows.length
  if n == 0 then
    .error "Turing machine must have at least one state"
  else if rawRows.length != n then
    .error s!"expected {n} state rows, found {rawRows.length}"
  else
    let entry := metaAcc.entry.getD 0
    if !(entry < n) then
      .error s!"entry state {entry} out of range for {n} states"
    else
      match metaAcc.beepState with
      | some b =>
        if !(b < n) then .error s!"beep state {b} out of range for {n} states" else .ok ()
      | none => .ok ()
      let ordered ← (List.range n).mapM fun q => do
        match rawRows.filter (fun r => r.state == q) with
        | [r] =>
          if decide (SlotWellFormed n r.onZero) && decide (SlotWellFormed n r.onOne) then
            .ok r
          else
            .error s!"state {q} has transition target >= {n}"
        | [] => .error s!"missing row for state {q}"
        | _ => .error s!"duplicate row for state {q}"
      .ok {
        numStates := n
        entry := entry
        blank := metaAcc.blank
        startHead := metaAcc.startHead
        beepState := metaAcc.beepState
        rows := ordered
      }

/-- Parse repository compact `.tm` format (`entry=<q>` + `q w0d0n0 w1d1n1`, with `H`/`halt`/`---`). -/
def parseCompactTM (input : String) : Except String ParsedTM := do
  let mut metaAcc : HeaderMeta := {}
  let mut rowsRev : List RawStateRow := []
  for rawLine in splitLines input do
    let line := trimStr rawLine
    if line.isEmpty then
      pure ()
    else if line.toList.take 2 == ['#', '!'] then
      metaAcc ← parseHeaderComment metaAcc line
    else if line.toList.head? == some '#' then
      pure ()
    else if line.toList.take 6 == ['e', 'n', 't', 'r', 'y', '='] then
      let valStr := String.ofList (line.toList.drop 6)
      match parseNat valStr with
      | some e => metaAcc := { metaAcc with entry := some e }
      | none => throw s!"invalid entry= header '{line}'"
    else
      match splitFields line with
      | [qStr, tok0, tok1] =>
        let q ← match parseNat qStr with
          | some q => .ok q
          | none => .error s!"invalid state index '{qStr}'"
        let r0 ← parseCompactAction tok0
        let r1 ← parseCompactAction tok1
        rowsRev := ⟨q, r0, r1⟩ :: rowsRev
      | _ => throw s!"expected 'q w0d0n0 w1d1n1', got '{line}'"
  finalizeRows metaAcc rowsRev.reverse

private def parseBBCell (numStates : Nat) (cs : List Char) : Except String (Option RawTrans) :=
  if cs == ['-', '-', '-'] || cs == ['.', '.', '.'] then
    .ok none
  else
    match cs with
    | [wChar, dChar, sChar] =>
      match parseBit (String.ofList [wChar]), parseDirChar dChar with
      | some w, some d =>
        if 'A' ≤ sChar ∧ sChar ≤ 'Z' then
          let idx := sChar.toNat - 'A'.toNat
          if idx < numStates then
            .ok (some ⟨w, d, some idx, false⟩)
          else if sChar == 'H' || sChar == 'Z' then
            .ok (some ⟨w, d, none, false⟩)
          else
            .error s!"BB state letter '{sChar}' out of range for {numStates}-state machine"
        else if sChar == '-' then
          .ok none
        else
          .error s!"invalid BB target state character '{sChar}'"
      | _, _ => .error s!"invalid BB cell '{String.ofList cs}'"
    | _ => .error s!"BB cell must have 3 characters, got '{String.ofList cs}'"

/-- Parse standard Busy Beaver (`BB`) string format (`1RB0LA_1LC1RZ` / `1RB0LA_1LC---`). -/
def parseBB (input : String) : Except String ParsedTM := do
  let nonCommentLines := (splitLines input).filter fun l =>
    let t := trimStr l
    !t.isEmpty && t.toList.head? != some '#'
  let body ← match nonCommentLines with
    | [single] => .ok (trimStr single)
    | [] => .error "empty BB input"
    | _ => .error "BB format expects a single '_' separated string"
  let blocks := splitByChar '_' body.toList
  let n := blocks.length
  if n == 0 || n > 26 then
    .error s!"BB format requires 1..26 states, found {n}"
  else
    let mut rowsRev : List RawStateRow := []
    let mut q := 0
    for blk in blocks do
      if blk.length != 6 then
        throw s!"BB state block {q} ('{String.ofList blk}') must have length 6"
      let r0 ← parseBBCell n (blk.take 3)
      let r1 ← parseBBCell n (blk.drop 3)
      rowsRev := ⟨q, r0, r1⟩ :: rowsRev
      q := q + 1
    finalizeRows { declaredStates := some n, entry := some 0 } rowsRev.reverse

private def parseRowNext (tok : String) : Except String (Option Nat) :=
  let t := trimStr tok
  if t == "H" || t == "Z" || t == "halt" || t == "HALT" || t == "-" || t == "---" then
    .ok none
  else
    match parseNat t with
    | some q => .ok (some q)
    | none => .error s!"invalid next-state token '{t}'"

private def parseRowFlag (tok : String) : Except String Bool :=
  let t := trimStr tok
  if t == "0" || t == "-" || t == "false" || t == "silent" then
    .ok false
  else if t == "1" || t == "true" || t == "beep" then
    .ok true
  else
    .error s!"invalid row flag '{t}'"

/-- Parse explicit row-per-transition `.tm` files (`#! ...` + `q read write dir next [flag]`). -/
def parseRowTM (input : String) : Except String ParsedTM := do
  let mut metaAcc : HeaderMeta := {}
  let mut halfRows : List (Nat × Bool × Option RawTrans) := []
  for rawLine in splitLines input do
    let line := trimStr rawLine
    if line.isEmpty then
      pure ()
    else if line.toList.take 2 == ['#', '!'] then
      metaAcc ← parseHeaderComment metaAcc line
    else if line.toList.head? == some '#' then
      pure ()
    else
      match splitFields line with
      | qStr :: rStr :: rest =>
        let q ← match parseNat qStr with
          | some q => .ok q
          | none => .error s!"invalid state '{qStr}'"
        let read ← match parseBit rStr with
          | some b => .ok b
          | none => .error s!"invalid read bit '{rStr}'"
        match rest with
        | ["---"] | ["halt"] | ["HALT"] =>
          halfRows := (q, read, none) :: halfRows
        | [wStr, dStr, nStr] =>
          let w ← match parseBit wStr with
            | some b => .ok b
            | none => .error s!"invalid write bit '{wStr}'"
          let d ← match parseDir dStr with
            | some dir => .ok dir
            | none => .error s!"invalid direction '{dStr}'"
          let nxt ← parseRowNext nStr
          halfRows := (q, read, some ⟨w, d, nxt, false⟩) :: halfRows
        | [wStr, dStr, nStr, fStr] =>
          let w ← match parseBit wStr with
            | some b => .ok b
            | none => .error s!"invalid write bit '{wStr}'"
          let d ← match parseDir dStr with
            | some dir => .ok dir
            | none => .error s!"invalid direction '{dStr}'"
          let nxt ← parseRowNext nStr
          let flag ← parseRowFlag fStr
          halfRows := (q, read, some ⟨w, d, nxt, flag⟩) :: halfRows
        | _ => throw s!"malformed row line '{line}'"
      | _ => throw s!"malformed row line '{line}'"
  let maxState := halfRows.foldl (fun acc (q, _, _) => Nat.max acc (q + 1)) 0
  let n := metaAcc.declaredStates.getD maxState
  if n == 0 then
    throw "empty row-format machine"
  let mut combinedRev : List RawStateRow := []
  for q in List.range n do
    let zMatches := halfRows.filter fun (q', r, _) => q' == q && r == false
    let oMatches := halfRows.filter fun (q', r, _) => q' == q && r == true
    let onZero ← match zMatches with
      | [(_, _, slot)] => .ok slot
      | [] => .ok none
      | _ => .error s!"duplicate (state={q}, read=0) row"
    let onOne ← match oMatches with
      | [(_, _, slot)] => .ok slot
      | [] => .ok none
      | _ => .error s!"duplicate (state={q}, read=1) row"
    combinedRev := ⟨q, onZero, onOne⟩ :: combinedRev
  finalizeRows { metaAcc with declaredStates := some n } combinedRev.reverse

/-- Unified `.tm` parser auto-detecting compact (`entry=...` / `q w0d0n0 w1d1n1`),
Busy Beaver (`1RB0LA_...`), and 5/6-column row `.tm` formats. -/
def parseTM (input : String) : Except String ParsedTM :=
  let dataLines := (splitLines input).filter fun l =>
    let t := trimStr l
    !t.isEmpty && t.toList.head? != some '#' && t.toList.take 6 != ['e', 'n', 't', 'r', 'y', '=']
  match dataLines with
  | [] => .error "no transition data found in .tm input"
  | firstLine :: _ =>
    let fields := splitFields firstLine
    if fields.length == 1 then
      parseBB input
    else if fields.length == 3 then
      parseCompactTM input
    else
      parseRowTM input

/-! ### `events.tsv` Parser and Decidable Well-Formedness -/

/-- One row of an `events.tsv` transition-observer file (`state\tread\tlabel`). -/
structure EventRow where
  state : Nat
  read : Bool
  label : String
  deriving DecidableEq, Repr

/-- Target state of an `EventRow` lies in `0 ..< numStates`. -/
def EventRow.WellFormed (numStates : Nat) (ev : EventRow) : Prop :=
  ev.state < numStates

instance (numStates : Nat) (ev : EventRow) : Decidable (ev.WellFormed numStates) :=
  inferInstanceAs (Decidable (ev.state < numStates))

/-- Pairwise distinctness of `(state, read)` keys in an `events.tsv` table. -/
def NoDuplicateEventKeys : List EventRow → Prop
  | [] => True
  | e :: es =>
    (∀ e' ∈ es, ¬ (e.state = e'.state ∧ e.read = e'.read)) ∧ NoDuplicateEventKeys es

private def decideAllMem {α : Type} (P : α → Prop) [∀ x, Decidable (P x)] :
    (xs : List α) → Decidable (∀ x ∈ xs, P x)
  | [] => isTrue (by intro _ h; cases h)
  | x :: xs =>
    match (inferInstance : Decidable (P x)), decideAllMem P xs with
    | isTrue hx, isTrue hxs =>
      isTrue (by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hmem
        · exact hx
        · exact hxs y hmem)
    | isFalse hx, _ =>
      isFalse (fun hall => hx (hall x (List.mem_cons_self ..)))
    | _, isFalse hxs =>
      isFalse (fun hall => hxs (fun y hy => hall y (List.mem_cons_of_mem x hy)))

instance : (evs : List EventRow) → Decidable (NoDuplicateEventKeys evs)
  | [] => isTrue trivial
  | e :: es =>
    haveI := instDecidableNoDuplicateEventKeys es
    haveI : Decidable (∀ e' ∈ es, ¬ (e.state = e'.state ∧ e.read = e'.read)) :=
      decideAllMem (fun e' => ¬ (e.state = e'.state ∧ e.read = e'.read)) es
    inferInstanceAs (Decidable (_ ∧ _))

/-- Complete decidable well-formedness predicate for `events.tsv` rows over `numStates`. -/
def EventsWellFormed (numStates : Nat) (evs : List EventRow) : Prop :=
  (∀ ev ∈ evs, ev.WellFormed numStates) ∧ NoDuplicateEventKeys evs

instance (numStates : Nat) (evs : List EventRow) : Decidable (EventsWellFormed numStates evs) :=
  haveI : Decidable (∀ ev ∈ evs, ev.WellFormed numStates) :=
    decideAllMem (fun ev => ev.WellFormed numStates) evs
  inferInstanceAs (Decidable (_ ∧ _))

/-- Parse an `events.tsv` file (`state\tread\tlabel`, skipping optional header and `#` comments). -/
def parseEventsTSV (input : String) : Except String (List EventRow) := do
  let mut rowsRev : List EventRow := []
  for rawLine in splitLines input do
    let trimmed := trimStr rawLine
    if trimmed.isEmpty || trimmed.toList.head? == some '#' then
      pure ()
    else
      let cols := (splitByChar '\t' rawLine.toList).map (String.ofList ∘ trimChars)
      let cols ← match cols with
        | [_, _, _] => .ok cols
        | _ =>
          match splitFields trimmed with
          | [a, b, c] => .ok [a, b, c]
          | _ => .error s!"expected 3 columns 'state\\tread\\tlabel', got '{trimmed}'"
      match cols with
      | ["state", "read", "label"] => pure ()
      | [sStr, rStr, lbl] =>
        let q ← match parseNat sStr with
          | some q => .ok q
          | none => .error s!"invalid state '{sStr}' in events.tsv"
        let r ← match parseBit rStr with
          | some b => .ok b
          | none => .error s!"invalid read bit '{rStr}' in events.tsv"
        if lbl.isEmpty then
          throw "empty event label in events.tsv"
        rowsRev := ⟨q, r, lbl⟩ :: rowsRev
      | _ => throw s!"malformed events.tsv row '{trimmed}'"
  .ok rowsRev.reverse

/-- Convert `events.tsv` rows into scalar `Shared.Beeping.Machines.Flags n`
(marking rows labeled `"beep"`, `"1"`, or `"true"`). -/
def eventsToFlags (n : Nat) (evs : List EventRow) : Flags n :=
  Flags.ofFn fun q read =>
    evs.any fun ev =>
      ev.state == q.1 && ev.read == read &&
        (ev.label == "beep" || ev.label == "1" || ev.label == "true")

/-- Convert `events.tsv` rows into binary stream `BitLabels n`
(`"0"`/`"bit0"`/`"BIT0"` ↦ `some false`, `"1"`/`"bit1"`/`"BIT1"` ↦ `some true`, else `none`). -/
def eventsToBitLabels (n : Nat) (evs : List EventRow) : BitLabels n :=
  TransitionLabels.ofFn fun q read =>
    match evs.find? (fun ev => ev.state == q.1 && ev.read == read) with
    | none => none
    | some ev =>
      if ev.label == "0" || ev.label == "bit0" || ev.label == "BIT0" then
        some false
      else if ev.label == "1" || ev.label == "bit1" || ev.label == "BIT1" then
        some true
      else
        none

/-! ### Kernel-Verified Parser Smoke Theorems -/

section Examples

/-- Compact total 2-state machine (`entry=1`). -/
private def sampleCompactTotal : String :=
  "entry=1\n0 1R1 0L0\n1 0L0 1R1\n"

/-- Compact halting 2-state machine (`1RH` and `---`). -/
private def sampleCompactHalting : String :=
  "entry=0\n0 1R1 1RH\n1 0L0 ---\n"

/-- Standard 3-state Busy Beaver string (`BB(3)` champion `1RB1RZ_0RC1RB_1LC1LA`). -/
private def sampleBB3 : String :=
  "1RB1RZ_0RC1RB_1LC1LA"

/-- Sample `events.tsv` marking `(1, 0)` with `"beep"`. -/
private def sampleEventsTSV : String :=
  "state\tread\tlabel\n1\t0\tbeep\n"

theorem parseCompactTotal_wf :
    ∃ tm, parseCompactTM sampleCompactTotal = .ok tm ∧ tm.WellFormedTotal := by
  refine ⟨{
    numStates := 2
    entry := 1
    rows := [
      ⟨0, some ⟨true, .right, some 1, false⟩, some ⟨false, .left, some 0, false⟩⟩,
      ⟨1, some ⟨false, .left, some 0, false⟩, some ⟨true, .right, some 1, false⟩⟩
    ]
  }, ?_, ?_⟩
  · rfl
  · decide

theorem parseCompactHalting_wf :
    ∃ tm, parseCompactTM sampleCompactHalting = .ok tm ∧ tm.WellFormed ∧ ¬ tm.WellFormedTotal := by
  refine ⟨{
    numStates := 2
    entry := 0
    rows := [
      ⟨0, some ⟨true, .right, some 1, false⟩, some ⟨true, .right, none, false⟩⟩,
      ⟨1, some ⟨false, .left, some 0, false⟩, none⟩
    ]
  }, ?_, ?_, ?_⟩
  · rfl
  · decide
  · decide

theorem parseBB3_wf :
    ∃ tm, parseBB sampleBB3 = .ok tm ∧ tm.WellFormed := by
  refine ⟨{
    numStates := 3
    entry := 0
    rows := [
      ⟨0, some ⟨true, .right, some 1, false⟩, some ⟨true, .right, none, false⟩⟩,
      ⟨1, some ⟨false, .right, some 2, false⟩, some ⟨true, .right, some 1, false⟩⟩,
      ⟨2, some ⟨true, .left, some 2, false⟩, some ⟨true, .left, some 0, false⟩⟩
    ]
  }, ?_, ?_⟩
  · rfl
  · decide

theorem parseEventsTSV_wf :
    parseEventsTSV sampleEventsTSV = .ok [⟨1, false, "beep"⟩] ∧
      EventsWellFormed 2 [⟨1, false, "beep"⟩] := by
  exact ⟨rfl, by decide⟩

private def sampleRowTM : String :=
  "0 0 1 R 1 0\n0 1 0 L 0 1\n1 0 0 L 0 0\n1 1 1 R 1 0\n"

theorem parseRowTM_wf :
    ∃ tm, parseRowTM sampleRowTM = .ok tm ∧ tm.WellFormedTotal := by
  refine ⟨{
    numStates := 2
    entry := 0
    rows := [
      ⟨0, some ⟨true, .right, some 1, false⟩, some ⟨false, .left, some 0, true⟩⟩,
      ⟨1, some ⟨false, .left, some 0, false⟩, some ⟨true, .right, some 1, false⟩⟩
    ]
  }, rfl, by decide⟩

theorem parseTM_autoDispatch :
    parseTM sampleCompactTotal = parseCompactTM sampleCompactTotal ∧
    parseTM sampleBB3 = parseBB sampleBB3 ∧
    parseTM sampleRowTM = parseRowTM sampleRowTM := by
  exact ⟨rfl, rfl, rfl⟩

end Examples

end TMLib.Parse

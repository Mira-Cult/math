import BeeperPA.Spec

/-!
# Literal 28-State & 27-State Machines (`M28`, `M27`), Shared Positive Table, and Ones Bound

Binds:
- `M28` (`kapila-derived-beeper-28/machine.tm`): 28 working states, `entry = 13`,
  settled dispatch `14`, designated beep state `qBeep28 = 27`.
- `M27` (`kapila-derived-transition-beeper-27/machine.tm`, `events.tsv`): 27 working states,
  `entry = 13`, settled dispatch `14`, marked transition `(qMark27 = 16, symMark27 = false)`.
- `posDelta` and `PosCompatible M`: the shared 27-state positive subtable (all rows `0..15`,
  `17..26`, plus `(16, true)`), proved compatible with both `M28` and `M27`, with every arm
  having `q < 27`, `(q, x) ≠ (16, false)`, and `next = some q'` (`q' < 27`).
- Generic `runFrom` iteration lemmas and physical written-ones bound `filter_run_tape_le`.
-/

set_option autoImplicit false

namespace BeeperPA.Machine28_27

open BeeperPA

/-! ## 1. Literal `.tm` & `.tsv` Texts and Concrete Machine Definitions -/

/-- Exact `.tm` text of `kapila-derived-beeper-28/machine.tm` (344 bytes). -/
def machine28Tm : String :=
  "entry=13\n" ++
  "0 0L1 1L15\n" ++
  "1 1L0 1L20\n" ++
  "2 1L3 1L3\n" ++
  "3 0L2 0L4\n" ++
  "4 1R14 1R13\n" ++
  "5 1L14 0L11\n" ++
  "6 0R7 1R7\n" ++
  "7 1L8 1R6\n" ++
  "8 0L24 1L5\n" ++
  "9 0L10 1L10\n" ++
  "10 1L13 1L9\n" ++
  "11 0L12 1L26\n" ++
  "12 0R24 1L11\n" ++
  "13 1R7 0R7\n" ++
  "14 0R14 1R15\n" ++
  "15 1R16 0L3\n" ++
  "16 1L27 0R17\n" ++
  "17 0R16 1L21\n" ++
  "18 0R18 0R19\n" ++
  "19 0L19 1L1\n" ++
  "20 0L21 1R25\n" ++
  "21 1R22 1L20\n" ++
  "22 0R23 1R18\n" ++
  "23 0R22 1R22\n" ++
  "24 1L10 0L9\n" ++
  "25 0R20 1R25\n" ++
  "26 0R6 1L11\n" ++
  "27 1R6 1L27\n"

/-- Exact `.tm` text of `kapila-derived-transition-beeper-27/machine.tm` (332 bytes). -/
def machine27Tm : String :=
  "entry=13\n" ++
  "0 0L1 1L15\n" ++
  "1 1L0 1L20\n" ++
  "2 1L3 1L3\n" ++
  "3 0L2 0L4\n" ++
  "4 1R14 1R13\n" ++
  "5 1L14 0L11\n" ++
  "6 0R7 1R7\n" ++
  "7 1L8 1R6\n" ++
  "8 0L24 1L5\n" ++
  "9 0L10 1L10\n" ++
  "10 1L13 1L9\n" ++
  "11 0L12 1L26\n" ++
  "12 0R24 1L11\n" ++
  "13 1R7 0R7\n" ++
  "14 0R14 1R15\n" ++
  "15 1R16 0L3\n" ++
  "16 1L10 0R17\n" ++
  "17 0R16 1L21\n" ++
  "18 0R18 0R19\n" ++
  "19 0L19 1L1\n" ++
  "20 0L21 1R25\n" ++
  "21 1R22 1L20\n" ++
  "22 0R23 1R18\n" ++
  "23 0R22 1R22\n" ++
  "24 1L10 0L9\n" ++
  "25 0R20 1R25\n" ++
  "26 0R6 1L11\n"

/-- Exact `.tsv` text of `kapila-derived-transition-beeper-27/events.tsv`. -/
def events27Tsv : String :=
  "state\tread\tlabel\n16\t0\tbeep\n"

private abbrev trL0 (q : Nat) : Spec.Trans := { write := false, dir := .L, next := some q }
private abbrev trL1 (q : Nat) : Spec.Trans := { write := true,  dir := .L, next := some q }
private abbrev trR0 (q : Nat) : Spec.Trans := { write := false, dir := .R, next := some q }
private abbrev trR1 (q : Nat) : Spec.Trans := { write := true,  dir := .R, next := some q }

private def sharedRows0_15 : Spec.Table :=
  [ (trL0 1,  trL1 15) -- 0
  , (trL1 0,  trL1 20) -- 1
  , (trL1 3,  trL1 3)  -- 2
  , (trL0 2,  trL0 4)  -- 3
  , (trR1 14, trR1 13) -- 4
  , (trL1 14, trL0 11) -- 5
  , (trR0 7,  trR1 7)  -- 6
  , (trL1 8,  trR1 6)  -- 7
  , (trL0 24, trL1 5)  -- 8
  , (trL0 10, trL1 10) -- 9
  , (trL1 13, trL1 9)  -- 10
  , (trL0 12, trL1 26) -- 11
  , (trR0 24, trL1 11) -- 12
  , (trR1 7,  trR0 7)  -- 13
  , (trR0 14, trR1 15) -- 14
  , (trR1 16, trL0 3)  -- 15
  ]

private def sharedRows17_26 : Spec.Table :=
  [ (trR0 16, trL1 21) -- 17
  , (trR0 18, trR0 19) -- 18
  , (trL0 19, trL1 1)  -- 19
  , (trL0 21, trR1 25) -- 20
  , (trR1 22, trL1 20) -- 21
  , (trR0 23, trR1 18) -- 22
  , (trR0 22, trR1 22) -- 23
  , (trL1 10, trL0 9)  -- 24
  , (trR0 20, trR1 25) -- 25
  , (trR0 6,  trL1 11) -- 26
  ]

/-- Concrete 28-state designated-beep machine (`entry = 13`, settled dispatch `14`, beep `27`). -/
def M28 : Spec.Machine :=
  { entry := 13
  , table := sharedRows0_15 ++ [(trL1 27, trR0 17)] ++ sharedRows17_26 ++ [(trR1 6, trL1 27)] }

/-- Concrete 27-state marked-transition machine (`entry = 13`, settled dispatch `14`, mark `(16, false)`). -/
def M27 : Spec.Machine :=
  { entry := 13
  , table := sharedRows0_15 ++ [(trL1 10, trR0 17)] ++ sharedRows17_26 }

def qBeep28 : Nat := 27
def qMark27 : Nat := 16
def symMark27 : Bool := false

theorem m28_entry : M28.entry = 13 := rfl
theorem m28_numStates : M28.table.length = 28 := rfl
theorem m27_entry : M27.entry = 13 := rfl
theorem m27_numStates : M27.table.length = 27 := rfl

/-! ## 2. Exact Parser Proofs (`parse_machine28`, `parse_machine27`) -/

private theorem splitBy_ne_nil (delim : Char) : (cs : List Char) → Spec.splitBy delim cs ≠ []
  | []      => by simp [Spec.splitBy]
  | c :: cs => by
    simp only [Spec.splitBy]
    cases Spec.splitBy delim cs with
    | nil       => simp
    | cons w ws => by_cases hcd : c = delim <;> simp [hcd]

private theorem splitBy_line (l rest : List Char) (hno : ∀ c ∈ l, c ≠ '\n') :
    Spec.splitBy '\n' (l ++ ('\n' :: rest)) = l :: Spec.splitBy '\n' rest := by
  induction l with
  | nil =>
    simp only [List.nil_append, Spec.splitBy]
    cases h : Spec.splitBy '\n' rest with
    | nil       => exact absurd h (splitBy_ne_nil '\n' rest)
    | cons w ws => simp
  | cons c cs ih =>
    have hc : c ≠ '\n' := hno c (.head cs)
    have hcs := ih (fun x hx => hno x (.tail c hx))
    simp only [List.cons_append, Spec.splitBy, hcs, hc, ↓reduceIte]

private def joinLines : List String → List Char
  | []      => []
  | s :: ss => s.toList ++ ('\n' :: joinLines ss)

private theorem splitBy_joinLines : (ls : List String) →
    (∀ s ∈ ls, ∀ c ∈ s.toList, c ≠ '\n') →
    Spec.splitBy '\n' (joinLines ls) = ls.map String.toList ++ [[]]
  | [], _ => rfl
  | s :: ss, h => by
    simp only [joinLines]
    rw [splitBy_line s.toList (joinLines ss) (h s (.head ss))]
    rw [splitBy_joinLines ss (fun x hx => h x (.tail s hx))]
    rfl

private theorem parseTableRows_step (idx : Nat) (s : String) (ss : List (List Char))
    (tr0 tr1 : Spec.Trans) (rest : Spec.Table)
    (hrow : (match (Spec.splitBy ' ' s.toList).filter (fun w => !w.isEmpty) with
            | [qStr, a0Str, a1Str] =>
              match Spec.parseNat qStr, Spec.parseTrans a0Str, Spec.parseTrans a1Str with
              | some q, some t0, some t1 => q == idx && t0 == tr0 && t1 == tr1
              | _, _, _ => false
            | _ => false) = true)
    (hrest : Spec.parseTableRows (idx + 1) ss = some rest) :
    Spec.parseTableRows idx (s.toList :: ss) = some ((tr0, tr1) :: rest) := by
  simp only [Spec.parseTableRows, hrest]
  cases hw : (Spec.splitBy ' ' s.toList).filter (fun w => !w.isEmpty) with
  | nil => simp [hw] at hrow
  | cons qStr ws1 =>
    cases ws1 with
    | nil => simp [hw] at hrow
    | cons a0Str ws2 =>
      cases ws2 with
      | nil => simp [hw] at hrow
      | cons a1Str ws3 =>
        cases ws3 with
        | cons _ _ => simp [hw] at hrow
        | nil =>
          rw [hw] at hrow
          cases hq : Spec.parseNat qStr <;>
          cases h0 : Spec.parseTrans a0Str <;>
          cases h1 : Spec.parseTrans a1Str <;>
          simp [hq, h0, h1] at hrow ⊢
          rcases hrow with ⟨⟨rfl, rfl⟩, rfl⟩
          simp

private theorem clean_step (s : String) (ss : List String) (rest : List Char)
    (hs : (s ++ "\n").toList.filter (· != '\r') = s.toList ++ ['\n'])
    (hrest : rest.filter (· != '\r') = joinLines ss) :
    ((s ++ "\n").toList ++ rest).filter (· != '\r') = joinLines (s :: ss) := by
  rw [List.filter_append, hs, hrest, joinLines, List.append_assoc]; rfl

private def m28Lines : List String :=
  [ "entry=13"
  , "0 0L1 1L15", "1 1L0 1L20", "2 1L3 1L3", "3 0L2 0L4", "4 1R14 1R13"
  , "5 1L14 0L11", "6 0R7 1R7", "7 1L8 1R6", "8 0L24 1L5", "9 0L10 1L10"
  , "10 1L13 1L9", "11 0L12 1L26", "12 0R24 1L11", "13 1R7 0R7", "14 0R14 1R15"
  , "15 1R16 0L3", "16 1L27 0R17", "17 0R16 1L21", "18 0R18 0R19", "19 0L19 1L1"
  , "20 0L21 1R25", "21 1R22 1L20", "22 0R23 1R18", "23 0R22 1R22", "24 1L10 0L9"
  , "25 0R20 1R25", "26 0R6 1L11", "27 1R6 1L27" ]

private theorem m28_clean_eq :
    machine28Tm.toList.filter (fun c => c != '\r') = joinLines m28Lines := by
  unfold machine28Tm
  simp only [String.toList_append, List.append_assoc]
  dsimp only [m28Lines]
  refine clean_step "entry=13" _ _ (by decide) ?_
  refine clean_step "0 0L1 1L15" _ _ (by decide) ?_
  refine clean_step "1 1L0 1L20" _ _ (by decide) ?_
  refine clean_step "2 1L3 1L3" _ _ (by decide) ?_
  refine clean_step "3 0L2 0L4" _ _ (by decide) ?_
  refine clean_step "4 1R14 1R13" _ _ (by decide) ?_
  refine clean_step "5 1L14 0L11" _ _ (by decide) ?_
  refine clean_step "6 0R7 1R7" _ _ (by decide) ?_
  refine clean_step "7 1L8 1R6" _ _ (by decide) ?_
  refine clean_step "8 0L24 1L5" _ _ (by decide) ?_
  refine clean_step "9 0L10 1L10" _ _ (by decide) ?_
  refine clean_step "10 1L13 1L9" _ _ (by decide) ?_
  refine clean_step "11 0L12 1L26" _ _ (by decide) ?_
  refine clean_step "12 0R24 1L11" _ _ (by decide) ?_
  refine clean_step "13 1R7 0R7" _ _ (by decide) ?_
  refine clean_step "14 0R14 1R15" _ _ (by decide) ?_
  refine clean_step "15 1R16 0L3" _ _ (by decide) ?_
  refine clean_step "16 1L27 0R17" _ _ (by decide) ?_
  refine clean_step "17 0R16 1L21" _ _ (by decide) ?_
  refine clean_step "18 0R18 0R19" _ _ (by decide) ?_
  refine clean_step "19 0L19 1L1" _ _ (by decide) ?_
  refine clean_step "20 0L21 1R25" _ _ (by decide) ?_
  refine clean_step "21 1R22 1L20" _ _ (by decide) ?_
  refine clean_step "22 0R23 1R18" _ _ (by decide) ?_
  refine clean_step "23 0R22 1R22" _ _ (by decide) ?_
  refine clean_step "24 1L10 0L9" _ _ (by decide) ?_
  refine clean_step "25 0R20 1R25" _ _ (by decide) ?_
  refine clean_step "26 0R6 1L11" _ _ (by decide) ?_
  simp only [joinLines]
  exact (by decide : ("27 1R6 1L27\n".toList.filter (· != '\r')) = "27 1R6 1L27".toList ++ ['\n'])

theorem parse_machine28 : Spec.parseMachine machine28Tm = some M28 := by
  unfold Spec.parseMachine
  dsimp only
  rw [m28_clean_eq, splitBy_joinLines m28Lines (by decide)]
  have hfilt : ((m28Lines.map String.toList ++ [[]]).filter (fun l => !l.isEmpty)) =
      m28Lines.map String.toList := by decide
  rw [hfilt]
  have hsplit_hdr : Spec.splitBy '=' "entry=13".toList = [['e','n','t','r','y'], ['1','3']] := by decide
  have hp13 : Spec.parseNat ['1','3'] = some 13 := by decide
  have htbl : Spec.parseTableRows 0 ((m28Lines.tail).map String.toList) = some M28.table := by
    dsimp only [m28Lines, List.tail, List.map, M28, sharedRows0_15, sharedRows17_26, List.cons_append, List.nil_append]
    refine parseTableRows_step 0 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 1 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 2 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 3 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 4 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 5 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 6 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 7 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 8 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 9 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 10 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 11 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 12 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 13 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 14 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 15 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 16 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 17 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 18 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 19 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 20 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 21 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 22 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 23 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 24 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 25 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 26 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 27 _ _ _ _ _ (by decide) rfl
  have hcons : m28Lines.map String.toList = "entry=13".toList :: (m28Lines.tail).map String.toList := rfl
  rw [hcons]
  dsimp only
  rw [hsplit_hdr]
  simp only [hp13, htbl]
  rfl

private def m27Lines : List String :=
  [ "entry=13"
  , "0 0L1 1L15", "1 1L0 1L20", "2 1L3 1L3", "3 0L2 0L4", "4 1R14 1R13"
  , "5 1L14 0L11", "6 0R7 1R7", "7 1L8 1R6", "8 0L24 1L5", "9 0L10 1L10"
  , "10 1L13 1L9", "11 0L12 1L26", "12 0R24 1L11", "13 1R7 0R7", "14 0R14 1R15"
  , "15 1R16 0L3", "16 1L10 0R17", "17 0R16 1L21", "18 0R18 0R19", "19 0L19 1L1"
  , "20 0L21 1R25", "21 1R22 1L20", "22 0R23 1R18", "23 0R22 1R22", "24 1L10 0L9"
  , "25 0R20 1R25", "26 0R6 1L11" ]

private theorem m27_clean_eq :
    machine27Tm.toList.filter (fun c => c != '\r') = joinLines m27Lines := by
  unfold machine27Tm
  simp only [String.toList_append, List.append_assoc]
  dsimp only [m27Lines]
  refine clean_step "entry=13" _ _ (by decide) ?_
  refine clean_step "0 0L1 1L15" _ _ (by decide) ?_
  refine clean_step "1 1L0 1L20" _ _ (by decide) ?_
  refine clean_step "2 1L3 1L3" _ _ (by decide) ?_
  refine clean_step "3 0L2 0L4" _ _ (by decide) ?_
  refine clean_step "4 1R14 1R13" _ _ (by decide) ?_
  refine clean_step "5 1L14 0L11" _ _ (by decide) ?_
  refine clean_step "6 0R7 1R7" _ _ (by decide) ?_
  refine clean_step "7 1L8 1R6" _ _ (by decide) ?_
  refine clean_step "8 0L24 1L5" _ _ (by decide) ?_
  refine clean_step "9 0L10 1L10" _ _ (by decide) ?_
  refine clean_step "10 1L13 1L9" _ _ (by decide) ?_
  refine clean_step "11 0L12 1L26" _ _ (by decide) ?_
  refine clean_step "12 0R24 1L11" _ _ (by decide) ?_
  refine clean_step "13 1R7 0R7" _ _ (by decide) ?_
  refine clean_step "14 0R14 1R15" _ _ (by decide) ?_
  refine clean_step "15 1R16 0L3" _ _ (by decide) ?_
  refine clean_step "16 1L10 0R17" _ _ (by decide) ?_
  refine clean_step "17 0R16 1L21" _ _ (by decide) ?_
  refine clean_step "18 0R18 0R19" _ _ (by decide) ?_
  refine clean_step "19 0L19 1L1" _ _ (by decide) ?_
  refine clean_step "20 0L21 1R25" _ _ (by decide) ?_
  refine clean_step "21 1R22 1L20" _ _ (by decide) ?_
  refine clean_step "22 0R23 1R18" _ _ (by decide) ?_
  refine clean_step "23 0R22 1R22" _ _ (by decide) ?_
  refine clean_step "24 1L10 0L9" _ _ (by decide) ?_
  refine clean_step "25 0R20 1R25" _ _ (by decide) ?_
  simp only [joinLines]
  exact (by decide : ("26 0R6 1L11\n".toList.filter (· != '\r')) = "26 0R6 1L11".toList ++ ['\n'])

theorem parse_machine27 : Spec.parseMachine machine27Tm = some M27 := by
  unfold Spec.parseMachine
  dsimp only
  rw [m27_clean_eq, splitBy_joinLines m27Lines (by decide)]
  have hfilt : ((m27Lines.map String.toList ++ [[]]).filter (fun l => !l.isEmpty)) =
      m27Lines.map String.toList := by decide
  rw [hfilt]
  have hsplit_hdr : Spec.splitBy '=' "entry=13".toList = [['e','n','t','r','y'], ['1','3']] := by decide
  have hp13 : Spec.parseNat ['1','3'] = some 13 := by decide
  have htbl : Spec.parseTableRows 0 ((m27Lines.tail).map String.toList) = some M27.table := by
    dsimp only [m27Lines, List.tail, List.map, M27, sharedRows0_15, sharedRows17_26, List.cons_append, List.nil_append]
    refine parseTableRows_step 0 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 1 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 2 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 3 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 4 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 5 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 6 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 7 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 8 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 9 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 10 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 11 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 12 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 13 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 14 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 15 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 16 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 17 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 18 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 19 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 20 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 21 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 22 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 23 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 24 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 25 _ _ _ _ _ (by decide) ?_
    refine parseTableRows_step 26 _ _ _ _ _ (by decide) rfl
  have hcons : m27Lines.map String.toList = "entry=13".toList :: (m27Lines.tail).map String.toList := rfl
  rw [hcons]
  dsimp only
  rw [hsplit_hdr]
  simp only [hp13, htbl]
  rfl

/-! ## 3. Multi-step Iteration `runFrom` & Shared Positive Subtable `posDelta` -/

def runFrom (M : Spec.Machine) : Nat → Spec.Config → Spec.Config
  | 0, c     => c
  | n + 1, c => runFrom M n (Spec.step M c)

@[simp] theorem runFrom_zero (M : Spec.Machine) (c : Spec.Config) :
    runFrom M 0 c = c := rfl

@[simp] theorem runFrom_succ (M : Spec.Machine) (n : Nat) (c : Spec.Config) :
    runFrom M (n + 1) c = runFrom M n (Spec.step M c) := rfl

theorem runFrom_step_comm (M : Spec.Machine) : (n : Nat) → (c : Spec.Config) →
    runFrom M n (Spec.step M c) = Spec.step M (runFrom M n c)
  | 0, _     => rfl
  | n + 1, c => runFrom_step_comm M n (Spec.step M c)

theorem runFrom_add (M : Spec.Machine) : (m n : Nat) → (c : Spec.Config) →
    runFrom M (m + n) c = runFrom M n (runFrom M m c)
  | 0, _, _     => by simp
  | m + 1, n, c => by
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this, runFrom_succ, runFrom_succ, runFrom_add M m n (Spec.step M c)]

theorem run_eq_runFrom (M : Spec.Machine) : (t : Nat) →
    Spec.run M t = runFrom M t (Spec.initConfig M)
  | 0     => rfl
  | t + 1 => by
    simp only [Spec.run, run_eq_runFrom M t, ← runFrom_step_comm]
    rfl

theorem run_add (M : Spec.Machine) (t dt : Nat) :
    Spec.run M (t + dt) = runFrom M dt (Spec.run M t) := by
  rw [run_eq_runFrom M (t + dt), run_eq_runFrom M t, runFrom_add]

def delta (M : Spec.Machine) (q : Nat) (x : Bool) : Option Spec.Trans :=
  match Spec.lookupRow M.table q with
  | none            => none
  | some (tr0, tr1) => some (if x then tr1 else tr0)

/-- Shared positive-dispatch transition function: agrees with both `M28` and `M27`
    on rows `0..15`, `17..26`, and `(16, true)`, while forbidding `(16, false)` and `q ≥ 27`. -/
def posDelta (q : Nat) (x : Bool) : Option Spec.Trans :=
  if q = 16 ∧ x = false then none
  else delta M27 q x

def PosCompatible (M : Spec.Machine) : Prop :=
  ∀ q : Nat, ∀ x : Bool, ∀ tr : Spec.Trans,
    posDelta q x = some tr → delta M q x = some tr

private theorem lookupRow_none_of_ge : (T : Spec.Table) → (q : Nat) → T.length ≤ q →
    Spec.lookupRow T q = none
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: rs, q + 1, hle => lookupRow_none_of_ge rs q (by simp at hle; omega)

private def checkPosArm (M : Spec.Machine) (q : Nat) (x : Bool) : Bool :=
  match posDelta q x with
  | none => true
  | some tr => delta M q x == some tr

private def checkPosTable (M : Spec.Machine) : Bool :=
  (List.range 27).all (fun q => checkPosArm M q false && checkPosArm M q true)

private theorem all_range_true {p : Nat → Bool} : (n : Nat) →
    (List.range n).all p = true → ∀ q, q < n → p q = true
  | 0, _, _, hq => nomatch hq
  | n + 1, hall, q, hq => by
    rw [List.range_succ, List.all_append] at hall
    simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hall
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
    · exact all_range_true n hall.1 q hlt
    · exact hall.2

private theorem posCompatible_of_check (M : Spec.Machine) (hchk : checkPosTable M = true) :
    PosCompatible M := by
  intro q x tr hpos
  have hlt : q < 27 := by
    rcases Nat.lt_or_ge q 27 with hlt | hge
    · exact hlt
    · have hnone : Spec.lookupRow M27.table q = none :=
        lookupRow_none_of_ge M27.table q (by rw [m27_numStates]; exact hge)
      unfold posDelta delta at hpos
      split at hpos
      · nomatch hpos
      · rw [hnone] at hpos; nomatch hpos
  have harm := all_range_true 27 hchk q hlt
  simp only [Bool.and_eq_true] at harm
  have hx : checkPosArm M q x = true := by
    cases x
    · exact harm.1
    · exact harm.2
  unfold checkPosArm at hx
  rw [hpos] at hx
  exact beq_iff_eq.mp hx

theorem posCompatible_m28 : PosCompatible M28 :=
  posCompatible_of_check M28 (by decide)

theorem posCompatible_m27 : PosCompatible M27 :=
  posCompatible_of_check M27 (by decide)

private def checkPosArmSafe (q : Nat) (x : Bool) : Bool :=
  match posDelta q x with
  | none => true
  | some tr =>
    decide (q < 27) && !(decide (q = 16) && !x) &&
      match tr.next with
      | some q' => decide (q' < 27)
      | none => false

private def checkAllPosSafe : Bool :=
  (List.range 27).all (fun q => checkPosArmSafe q false && checkPosArmSafe q true)

theorem posDelta_safe (q : Nat) (x : Bool) (tr : Spec.Trans)
    (h : posDelta q x = some tr) :
    q < 27 ∧ ¬ (q = 16 ∧ x = false) ∧ ∃ q', tr.next = some q' ∧ q' < 27 := by
  have hlt : q < 27 := by
    rcases Nat.lt_or_ge q 27 with hlt | hge
    · exact hlt
    · have hnone : Spec.lookupRow M27.table q = none :=
        lookupRow_none_of_ge M27.table q (by rw [m27_numStates]; exact hge)
      unfold posDelta delta at h
      split at h
      · nomatch h
      · rw [hnone] at h; nomatch h
  have hchk : checkAllPosSafe = true := by decide
  have harm := all_range_true 27 hchk q hlt
  simp only [Bool.and_eq_true] at harm
  have hx : checkPosArmSafe q x = true := by
    cases x
    · exact harm.1
    · exact harm.2
  unfold checkPosArmSafe at hx
  rw [h] at hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false'] at hx
  rcases hx with ⟨⟨_, hne⟩, hnext⟩
  refine ⟨hlt, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    cases hne with
    | inl h16 => exact h16 rfl
    | inr hx1 => cases hx1
  · cases hnxt : tr.next with
    | none => rw [hnxt] at hnext; nomatch hnext
    | some q' =>
      rw [hnxt, decide_eq_true_eq] at hnext
      exact ⟨q', rfl, hnext⟩

/-! ## 4. Physical Written-Ones Bound on Blank-Tape Runs -/

theorem filter_blank_nil : (L : List Int) →
    L.filter (fun (_ : Int) => false) = []
  | []      => rfl
  | _ :: xs => filter_blank_nil xs

theorem filter_update_length_le : (L : List Int) → L.Nodup →
    (f : Int → Bool) → (h : Int) → (v : Bool) →
    (L.filter (fun p => if p = h then v else f p)).length ≤ (L.filter f).length + 1
  | [], _, _, _, _ => by simp
  | x :: xs, hnd, f, h, v => by
    have ⟨hx_not_mem, hnd_xs⟩ := List.nodup_cons.mp hnd
    by_cases hxh : x = h
    · subst hxh
      have heq_xs : xs.filter (fun p => if p = x then v else f p) = xs.filter f := by
        apply List.filter_congr
        intro p hp
        have hne : p ≠ x := fun heq => hx_not_mem (heq ▸ hp)
        simp [hne]
      simp only [List.filter_cons, ↓reduceIte, heq_xs]
      cases v <;> cases f x <;> simp <;> omega
    · have ih := filter_update_length_le xs hnd_xs f h v
      simp only [List.filter_cons, hxh, ↓reduceIte]
      cases f x <;> simp <;> omega

theorem filter_step_tape_le (M : Spec.Machine) {L : List Int} (hnd : L.Nodup) (c : Spec.Config) :
    (L.filter (Spec.step M c).tape).length ≤ (L.filter c.tape).length + 1 := by
  rcases c with ⟨none | q, hd, tp⟩
  · simp [Spec.step]
  · simp only [Spec.step]
    cases hrow : Spec.lookupRow M.table q with
    | none => simp
    | some row =>
      rcases row with ⟨tr0, tr1⟩
      dsimp only
      exact filter_update_length_le L hnd tp hd _

theorem filter_run_tape_le (M : Spec.Machine) {L : List Int} (hnd : L.Nodup) :
    (t : Nat) → (L.filter (Spec.run M t).tape).length ≤ t
  | 0 => by
    change (L.filter (fun _ => false)).length ≤ 0
    rw [filter_blank_nil]
    simp
  | t + 1 => by
    simp only [Spec.run]
    have ih := filter_run_tape_le M hnd t
    have hstep := filter_step_tape_le M hnd (Spec.run M t)
    omega

def intRange (start : Int) : Nat → List Int
  | 0     => []
  | k + 1 => start :: intRange (start + 1) k

theorem mem_intRange {start p : Int} : {k : Nat} →
    p ∈ intRange start k → start ≤ p ∧ p < start + ↑k
  | 0, h => nomatch h
  | k + 1, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · omega
    · have ⟨h1, h2⟩ := mem_intRange hmem
      omega

theorem intRange_nodup : (start : Int) → (k : Nat) → (intRange start k).Nodup
  | _, 0 => List.Pairwise.nil
  | start, k + 1 => by
    rw [intRange, List.nodup_cons]
    refine ⟨?_, intRange_nodup (start + 1) k⟩
    intro hmem
    have ⟨h1, _⟩ := mem_intRange hmem
    omega

@[simp] theorem intRange_length (start : Int) : (k : Nat) → (intRange start k).length = k
  | 0     => rfl
  | k + 1 => by simp [intRange, intRange_length (start + 1) k]

theorem getD_replicate_true_append {k : Nat} (rest : List Bool) {i : Nat} (hi : i < k) :
    (List.replicate k true ++ rest).getD i false = true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.replicate_succ, List.cons_append, List.getD_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hi)

theorem filter_all_true : {L : List Int} → {f : Int → Bool} →
    (∀ p ∈ L, f p = true) → L.filter f = L
  | [], _, _ => rfl
  | x :: xs, f, h => by
    simp [h x (.head xs), filter_all_true (fun y hy => h y (.tail x hy))]

end BeeperPA.Machine28_27

import BuchholzBeeper.Prelude

/-!
# Literal Tables (`M59` & `M60`), Exact `.tm` Parser Proofs, & 94-Role Closed Cover

1. Exact literal strings `pairedDetour59Tm` and `pairedContext60Tm` matching
   `evidence/buchholz-beeper/paired-detour59.tm` and `paired-context60.tm`.
2. Concrete `Spec.Machine` definitions `M59` (59 states) and `M60` (60 states) with
   kernel-checked (`decide` / `rfl`, zero `native_decide`) parser theorems
   `parse_pairedDetour59` and `parse_pairedContext60` and totality proofs
   `m59_total` and `m60_total`.
3. The 94-constructor `Role` inductive type, `namedStep` from
   `paired-context60-named.json`, `inBlock` from `paired-context60-cover.json`,
   and the 144-projection closed-cover step simulation & mark reflection lemmas.
-/

set_option autoImplicit false

namespace BuchholzBeeper.Machine59

open PALogic.Spec

/-! ## 1. Literal `.tm` Strings and Concrete Machines `M59` and `M60` -/

/-- Exact literal text of `evidence/buchholz-beeper/paired-detour59.tm` (`936` bytes). -/
def pairedDetour59Tm : String :=
  "entry q0\n" ++
  "mark q3 0\n" ++
  "\n" ++
  "q0 0Lq1 0Lq2\n" ++
  "q1 1Lq3 1Rq4\n" ++
  "q2 0Lq5 0Lq6\n" ++
  "q3 1Lq7 1Lq1\n" ++
  "q4 0Lq24 1Rq8\n" ++
  "q5 0Lq9 0Lq10\n" ++
  "q6 0Lq11 0Lq9\n" ++
  "q7 0Lq12 1Lq11\n" ++
  "q8 0Rq2 1Rq15\n" ++
  "q9 0Lq0 1Lq16\n" ++
  "q10 0Rq17 0Lq18\n" ++
  "q11 0Lq19 1Lq20\n" ++
  "q12 1Lq21 0Lq22\n" ++
  "q13 1Rq23 1Lq22\n" ++
  "q14 1Lq24 0Lq25\n" ++
  "q15 0Rq8 1Rq8\n" ++
  "q16 1Rq26 1Lq27\n" ++
  "q17 0Rq28 0Rq29\n" ++
  "q18 1Lq25 0Lq11\n" ++
  "q19 0Rq15 1Lq30\n" ++
  "q20 1Lq27 0Rq31\n" ++
  "q21 0Lq26 1Lq32\n" ++
  "q22 0Lq13 1Lq13\n" ++
  "q23 0Rq33 1Lq34\n" ++
  "q24 1Rq15 1Lq14\n" ++
  "q25 0Lq35 1Lq17\n" ++
  "q26 1Lq14 1Lq7\n" ++
  "q27 0Lq16 1Lq16\n" ++
  "q28 1Lq34 0Rq1\n" ++
  "q29 0Rq36 1Rq37\n" ++
  "q30 0Lq38 1Lq18\n" ++
  "q31 0Rq39 1Rq39\n" ++
  "q32 0Lq40 1Lq40\n" ++
  "q33 0Rq46 1Rq41\n" ++
  "q34 0Lq42 0Lq43\n" ++
  "q35 1Lq29 1Lq25\n" ++
  "q36 0Rq44 1Rq45\n" ++
  "q37 0Rq46 1Rq47\n" ++
  "q38 0Lq21 1Lq11\n" ++
  "q39 0Rq48 1Rq31\n" ++
  "q40 0Lq49 1Lq49\n" ++
  "q41 0Rq17 1Lq50\n" ++
  "q42 0Lq51 1Lq7\n" ++
  "q43 0Lq52 1Lq52\n" ++
  "q44 0Rq42 1Rq53\n" ++
  "q45 0Rq36 1Rq36\n" ++
  "q46 1Rq54 1Rq55\n" ++
  "q47 0Rq37 1Rq37\n" ++
  "q48 1Rq13 1Rq38\n" ++
  "q49 1Rq56 1Lq40\n" ++
  "q50 1Lq22 1Lq57\n" ++
  "q51 0Lq50 1Lq42\n" ++
  "q52 1Rq58 1Lq43\n" ++
  "q53 0Lq57 1Rq45\n" ++
  "q54 0Lq41 1Lq10\n" ++
  "q55 0Lq41 1Rq47\n" ++
  "q56 0Lq51 1Rq33\n" ++
  "q57 0Rq17 1Lq38\n" ++
  "q58 0Rq17 1Rq17\n"

/-- Exact literal text of `evidence/buchholz-beeper/paired-context60.tm` (`952` bytes). -/
def pairedContext60Tm : String :=
  "entry q0\n" ++
  "mark q3 0\n" ++
  "\n" ++
  "q0 0Lq1 0Lq2\n" ++
  "q1 1Lq3 1Rq4\n" ++
  "q2 0Lq5 0Lq6\n" ++
  "q3 1Lq7 1Lq1\n" ++
  "q4 0Lq8 1Rq9\n" ++
  "q5 0Lq10 0Lq11\n" ++
  "q6 0Lq12 0Lq10\n" ++
  "q7 0Lq13 1Lq12\n" ++
  "q8 1Lq14 1Lq15\n" ++
  "q9 0Rq2 1Rq16\n" ++
  "q10 0Lq0 1Lq17\n" ++
  "q11 0Rq18 0Lq19\n" ++
  "q12 0Lq20 1Lq21\n" ++
  "q13 1Lq22 0Lq23\n" ++
  "q14 1Rq24 1Lq23\n" ++
  "q15 1Lq25 0Lq26\n" ++
  "q16 0Rq9 1Rq9\n" ++
  "q17 1Rq27 1Lq28\n" ++
  "q18 0Rq29 0Rq30\n" ++
  "q19 1Lq26 0Lq12\n" ++
  "q20 0Rq16 1Lq31\n" ++
  "q21 1Lq28 0Rq32\n" ++
  "q22 0Lq27 1Lq33\n" ++
  "q23 0Lq14 1Lq14\n" ++
  "q24 0Rq34 1Lq35\n" ++
  "q25 1Rq16 0Rq30\n" ++
  "q26 0Lq36 1Lq25\n" ++
  "q27 1Lq15 1Lq7\n" ++
  "q28 0Lq17 1Lq17\n" ++
  "q29 1Lq35 0Rq1\n" ++
  "q30 0Rq37 1Rq38\n" ++
  "q31 0Lq39 1Lq19\n" ++
  "q32 0Rq40 1Rq40\n" ++
  "q33 0Lq41 1Lq41\n" ++
  "q34 1Rq8 1Rq42\n" ++
  "q35 0Lq43 0Lq44\n" ++
  "q36 1Lq30 1Lq26\n" ++
  "q37 0Rq45 1Rq46\n" ++
  "q38 0Rq47 1Rq48\n" ++
  "q39 0Lq22 1Lq12\n" ++
  "q40 0Rq49 1Rq32\n" ++
  "q41 0Lq50 1Lq50\n" ++
  "q42 0Rq18 1Lq51\n" ++
  "q43 0Lq52 1Lq7\n" ++
  "q44 0Lq53 1Lq53\n" ++
  "q45 0Rq43 1Rq54\n" ++
  "q46 0Rq37 1Rq37\n" ++
  "q47 1Rq55 1Rq56\n" ++
  "q48 0Rq38 1Rq38\n" ++
  "q49 1Rq14 1Rq39\n" ++
  "q50 1Rq57 1Lq41\n" ++
  "q51 1Lq23 1Lq58\n" ++
  "q52 0Lq51 1Lq43\n" ++
  "q53 1Rq59 1Lq44\n" ++
  "q54 0Lq58 1Rq46\n" ++
  "q55 0Lq42 1Lq11\n" ++
  "q56 0Lq42 1Rq48\n" ++
  "q57 0Lq52 1Rq34\n" ++
  "q58 0Rq18 1Lq39\n" ++
  "q59 0Rq18 1Rq18\n"

abbrev trL0 (q : Nat) : Trans := { write := false, dir := .L, next := some q }
abbrev trL1 (q : Nat) : Trans := { write := true,  dir := .L, next := some q }
abbrev trR0 (q : Nat) : Trans := { write := false, dir := .R, next := some q }
abbrev trR1 (q : Nat) : Trans := { write := true,  dir := .R, next := some q }

/-- Concrete 59-state machine `paired-detour59.tm` (`entry = 0`, mark `(3, false)`). -/
def M59 : Machine :=
  { entry := 0
  , table :=
      [ (trL0 1, trL0 2) -- q0
      , (trL1 3, trR1 4) -- q1
      , (trL0 5, trL0 6) -- q2
      , (trL1 7, trL1 1) -- q3
      , (trL0 24, trR1 8) -- q4
      , (trL0 9, trL0 10) -- q5
      , (trL0 11, trL0 9) -- q6
      , (trL0 12, trL1 11) -- q7
      , (trR0 2, trR1 15) -- q8
      , (trL0 0, trL1 16) -- q9
      , (trR0 17, trL0 18) -- q10
      , (trL0 19, trL1 20) -- q11
      , (trL1 21, trL0 22) -- q12
      , (trR1 23, trL1 22) -- q13
      , (trL1 24, trL0 25) -- q14
      , (trR0 8, trR1 8) -- q15
      , (trR1 26, trL1 27) -- q16
      , (trR0 28, trR0 29) -- q17
      , (trL1 25, trL0 11) -- q18
      , (trR0 15, trL1 30) -- q19
      , (trL1 27, trR0 31) -- q20
      , (trL0 26, trL1 32) -- q21
      , (trL0 13, trL1 13) -- q22
      , (trR0 33, trL1 34) -- q23
      , (trR1 15, trL1 14) -- q24
      , (trL0 35, trL1 17) -- q25
      , (trL1 14, trL1 7) -- q26
      , (trL0 16, trL1 16) -- q27
      , (trL1 34, trR0 1) -- q28
      , (trR0 36, trR1 37) -- q29
      , (trL0 38, trL1 18) -- q30
      , (trR0 39, trR1 39) -- q31
      , (trL0 40, trL1 40) -- q32
      , (trR0 46, trR1 41) -- q33
      , (trL0 42, trL0 43) -- q34
      , (trL1 29, trL1 25) -- q35
      , (trR0 44, trR1 45) -- q36
      , (trR0 46, trR1 47) -- q37
      , (trL0 21, trL1 11) -- q38
      , (trR0 48, trR1 31) -- q39
      , (trL0 49, trL1 49) -- q40
      , (trR0 17, trL1 50) -- q41
      , (trL0 51, trL1 7) -- q42
      , (trL0 52, trL1 52) -- q43
      , (trR0 42, trR1 53) -- q44
      , (trR0 36, trR1 36) -- q45
      , (trR1 54, trR1 55) -- q46
      , (trR0 37, trR1 37) -- q47
      , (trR1 13, trR1 38) -- q48
      , (trR1 56, trL1 40) -- q49
      , (trL1 22, trL1 57) -- q50
      , (trL0 50, trL1 42) -- q51
      , (trR1 58, trL1 43) -- q52
      , (trL0 57, trR1 45) -- q53
      , (trL0 41, trL1 10) -- q54
      , (trL0 41, trR1 47) -- q55
      , (trL0 51, trR1 33) -- q56
      , (trR0 17, trL1 38) -- q57
      , (trR0 17, trR1 17) -- q58
      ] }

/-- Concrete 60-state reference machine `paired-context60.tm` (`entry = 0`, mark `(3, false)`). -/
def M60 : Machine :=
  { entry := 0
  , table :=
      [ (trL0 1, trL0 2) -- q0
      , (trL1 3, trR1 4) -- q1
      , (trL0 5, trL0 6) -- q2
      , (trL1 7, trL1 1) -- q3
      , (trL0 8, trR1 9) -- q4
      , (trL0 10, trL0 11) -- q5
      , (trL0 12, trL0 10) -- q6
      , (trL0 13, trL1 12) -- q7
      , (trL1 14, trL1 15) -- q8
      , (trR0 2, trR1 16) -- q9
      , (trL0 0, trL1 17) -- q10
      , (trR0 18, trL0 19) -- q11
      , (trL0 20, trL1 21) -- q12
      , (trL1 22, trL0 23) -- q13
      , (trR1 24, trL1 23) -- q14
      , (trL1 25, trL0 26) -- q15
      , (trR0 9, trR1 9) -- q16
      , (trR1 27, trL1 28) -- q17
      , (trR0 29, trR0 30) -- q18
      , (trL1 26, trL0 12) -- q19
      , (trR0 16, trL1 31) -- q20
      , (trL1 28, trR0 32) -- q21
      , (trL0 27, trL1 33) -- q22
      , (trL0 14, trL1 14) -- q23
      , (trR0 34, trL1 35) -- q24
      , (trR1 16, trR0 30) -- q25
      , (trL0 36, trL1 25) -- q26
      , (trL1 15, trL1 7) -- q27
      , (trL0 17, trL1 17) -- q28
      , (trL1 35, trR0 1) -- q29
      , (trR0 37, trR1 38) -- q30
      , (trL0 39, trL1 19) -- q31
      , (trR0 40, trR1 40) -- q32
      , (trL0 41, trL1 41) -- q33
      , (trR1 8, trR1 42) -- q34
      , (trL0 43, trL0 44) -- q35
      , (trL1 30, trL1 26) -- q36
      , (trR0 45, trR1 46) -- q37
      , (trR0 47, trR1 48) -- q38
      , (trL0 22, trL1 12) -- q39
      , (trR0 49, trR1 32) -- q40
      , (trL0 50, trL1 50) -- q41
      , (trR0 18, trL1 51) -- q42
      , (trL0 52, trL1 7) -- q43
      , (trL0 53, trL1 53) -- q44
      , (trR0 43, trR1 54) -- q45
      , (trR0 37, trR1 37) -- q46
      , (trR1 55, trR1 56) -- q47
      , (trR0 38, trR1 38) -- q48
      , (trR1 14, trR1 39) -- q49
      , (trR1 57, trL1 41) -- q50
      , (trL1 23, trL1 58) -- q51
      , (trL0 51, trL1 43) -- q52
      , (trR1 59, trL1 44) -- q53
      , (trL0 58, trR1 46) -- q54
      , (trL0 42, trL1 11) -- q55
      , (trL0 42, trR1 48) -- q56
      , (trL0 52, trR1 34) -- q57
      , (trR0 18, trL1 39) -- q58
      , (trR0 18, trR1 18) -- q59
      ] }

theorem m59_entry : M59.entry = 0 := rfl
theorem m59_numStates : M59.table.length = 59 := rfl
theorem m60_entry : M60.entry = 0 := rfl
theorem m60_numStates : M60.table.length = 60 := rfl

/-! ## 2. Kernel-Checked Exact Parser Proofs (`parse_pairedDetour59`, `parse_pairedContext60`) -/

private theorem splitBy_ne_nil (delim : Char) : (cs : List Char) → splitBy delim cs ≠ []
  | []      => by simp [splitBy]
  | c :: cs => by
    simp only [splitBy]
    cases splitBy delim cs with
    | nil       => simp
    | cons w ws => by_cases hcd : c = delim <;> simp [hcd]

private theorem splitBy_line (l rest : List Char) (hno : ∀ c ∈ l, c ≠ '\n') :
    splitBy '\n' (l ++ ('\n' :: rest)) = l :: splitBy '\n' rest := by
  induction l with
  | nil =>
    simp only [List.nil_append, splitBy]
    cases h : splitBy '\n' rest with
    | nil       => exact absurd h (splitBy_ne_nil '\n' rest)
    | cons w ws => simp
  | cons c cs ih =>
    have hc : c ≠ '\n' := hno c (.head cs)
    have hcs := ih (fun x hx => hno x (.tail c hx))
    simp only [List.cons_append, splitBy, hcs, hc, ↓reduceIte]

private def joinLines : List String → List Char
  | []      => []
  | s :: ss => s.toList ++ ('\n' :: joinLines ss)

private theorem splitBy_joinLines : (ls : List String) →
    (ls.all (fun s => s.toList.all (· != '\n')) = true) →
    splitBy '\n' (joinLines ls) = ls.map String.toList ++ [[]]
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hs : ∀ c ∈ s.toList, c ≠ '\n' := by
      intro c hc
      exact bne_iff_ne.mp (List.all_eq_true.mp h.1 c hc)
    simp only [joinLines]
    rw [splitBy_line s.toList (joinLines ss) hs]
    rw [splitBy_joinLines ss h.2]
    rfl

private theorem clean_acc (initStr l s : String) (ss : List String) (target : List Char)
    (hl : (l.toList.filter (· != '\r') == s.toList ++ ['\n']) = true)
    (hinit : initStr.toList.filter (· != '\r') ++ joinLines (s :: ss) = target) :
    (initStr ++ l).toList.filter (· != '\r') ++ joinLines ss = target := by
  have hl' : l.toList.filter (· != '\r') = s.toList ++ ['\n'] := beq_iff_eq.mp hl
  rw [String.toList_append, List.filter_append, hl', List.append_assoc, List.append_assoc]
  exact hinit

private theorem clean_acc_base (l s : String) (ss : List String)
    (hl : (l.toList.filter (· != '\r') == s.toList ++ ['\n']) = true) :
    l.toList.filter (· != '\r') ++ joinLines ss = joinLines (s :: ss) := by
  have hl' : l.toList.filter (· != '\r') = s.toList ++ ['\n'] := beq_iff_eq.mp hl
  rw [hl', List.append_assoc]
  rfl

private theorem filter_nonempty_lines : (ls : List String) →
    (ls.all (fun s => !s.isEmpty) = true) →
    ((ls.map String.toList ++ [[]]).filter (fun l => !l.isEmpty)) = ls.map String.toList
  | [], _ => rfl
  | s :: ss, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    have hs : (!s.toList.isEmpty) = true := by
      cases htl : s.toList with
      | nil =>
        have : s = "" := String.ext htl
        subst this; simp at h
      | cons _ _ => rfl
    simp only [List.map_cons, List.cons_append, List.filter_cons, hs, ↓reduceIte]
    exact congrArg (s.toList :: ·) (filter_nonempty_lines ss h.2)

private theorem parseQTableRows_step (idx : Nat) (s : String) (ss : List (List Char))
    (tr0 tr1 : Trans) (rest : Table)
    (hrow : (match (splitBy ' ' s.toList).filter (fun w => !w.isEmpty) with
            | [qStr, a0Str, a1Str] =>
              match parseQState qStr, parseQTrans a0Str, parseQTrans a1Str with
              | some q, some t0, some t1 => q == idx && t0 == tr0 && t1 == tr1
              | _, _, _ => false
            | _ => false) = true)
    (hrest : parseQTableRows (idx + 1) ss = some rest) :
    parseQTableRows idx (s.toList :: ss) = some ((tr0, tr1) :: rest) := by
  simp only [parseQTableRows, hrest]
  cases hw : (splitBy ' ' s.toList).filter (fun w => !w.isEmpty) with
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
          cases hq : parseQState qStr <;>
          cases h0 : parseQTrans a0Str <;>
          cases h1 : parseQTrans a1Str <;>
          simp [hq, h0, h1] at hrow ⊢
          rcases hrow with ⟨⟨rfl, rfl⟩, rfl⟩
          simp

private theorem parseMarkedMachine_of_parts (text : String) (qRows : List String) (tbl : Table)
    (hclean : text.toList.filter (fun c => c != '\r') = joinLines ("entry q0" :: "mark q3 0" :: "" :: qRows))
    (hno_nl : (("entry q0" :: "mark q3 0" :: "" :: qRows).all (fun s => s.toList.all (· != '\n'))) = true)
    (hno_emp : (qRows.all (fun s => !s.isEmpty)) = true)
    (htbl : parseQTableRows 0 (qRows.map String.toList) = some tbl) :
    parseMarkedMachine text = some ({ entry := 0, table := tbl }, 3, false) := by
  unfold parseMarkedMachine
  dsimp only
  rw [hclean, splitBy_joinLines _ hno_nl]
  dsimp only [List.map, List.cons_append]
  have h1 : (!"entry q0".toList.isEmpty) = true := rfl
  have h2 : (!"mark q3 0".toList.isEmpty) = true := rfl
  have h3 : (!"".toList.isEmpty) = false := rfl
  simp only [List.filter_cons, h1, h2, h3, Bool.false_eq_true, ↓reduceIte]
  rw [filter_nonempty_lines qRows hno_emp]
  have hw1 : (splitBy ' ' "entry q0".toList).filter (fun w => !w.isEmpty) =
      [['e','n','t','r','y'], ['q','0']] := by decide
  have hw2 : (splitBy ' ' "mark q3 0".toList).filter (fun w => !w.isEmpty) =
      [['m','a','r','k'], ['q','3'], ['0']] := by decide
  have hp0 : parseQState ['q','0'] = some 0 := rfl
  have hp3 : parseQState ['q','3'] = some 3 := rfl
  have hpb : parseBit ['0'] = some false := rfl
  rw [hw1, hw2]
  simp only [hp0, hp3, hpb, htbl]

private def m59QRowStrings : List String :=
  [ "q0 0Lq1 0Lq2", "q1 1Lq3 1Rq4", "q2 0Lq5 0Lq6", "q3 1Lq7 1Lq1", "q4 0Lq24 1Rq8", "q5 0Lq9 0Lq10", "q6 0Lq11 0Lq9", "q7 0Lq12 1Lq11", "q8 0Rq2 1Rq15", "q9 0Lq0 1Lq16", "q10 0Rq17 0Lq18", "q11 0Lq19 1Lq20", "q12 1Lq21 0Lq22", "q13 1Rq23 1Lq22", "q14 1Lq24 0Lq25", "q15 0Rq8 1Rq8", "q16 1Rq26 1Lq27", "q17 0Rq28 0Rq29", "q18 1Lq25 0Lq11", "q19 0Rq15 1Lq30", "q20 1Lq27 0Rq31", "q21 0Lq26 1Lq32", "q22 0Lq13 1Lq13", "q23 0Rq33 1Lq34", "q24 1Rq15 1Lq14", "q25 0Lq35 1Lq17", "q26 1Lq14 1Lq7", "q27 0Lq16 1Lq16", "q28 1Lq34 0Rq1", "q29 0Rq36 1Rq37", "q30 0Lq38 1Lq18", "q31 0Rq39 1Rq39", "q32 0Lq40 1Lq40", "q33 0Rq46 1Rq41", "q34 0Lq42 0Lq43", "q35 1Lq29 1Lq25", "q36 0Rq44 1Rq45", "q37 0Rq46 1Rq47", "q38 0Lq21 1Lq11", "q39 0Rq48 1Rq31", "q40 0Lq49 1Lq49", "q41 0Rq17 1Lq50", "q42 0Lq51 1Lq7", "q43 0Lq52 1Lq52", "q44 0Rq42 1Rq53", "q45 0Rq36 1Rq36", "q46 1Rq54 1Rq55", "q47 0Rq37 1Rq37", "q48 1Rq13 1Rq38", "q49 1Rq56 1Lq40", "q50 1Lq22 1Lq57", "q51 0Lq50 1Lq42", "q52 1Rq58 1Lq43", "q53 0Lq57 1Rq45", "q54 0Lq41 1Lq10", "q55 0Lq41 1Rq47", "q56 0Lq51 1Rq33", "q57 0Rq17 1Lq38", "q58 0Rq17 1Rq17" ]

private def m59Lines : List String :=
  "entry q0" :: "mark q3 0" :: "" :: m59QRowStrings

private theorem pairedDetour59Tm_clean_eq :
    pairedDetour59Tm.toList.filter (fun c => c != '\r') = joinLines m59Lines := by
  rw [← List.append_nil (pairedDetour59Tm.toList.filter (fun c => c != '\r'))]
  change (pairedDetour59Tm.toList.filter (fun c => c != '\r')) ++ joinLines [] = joinLines m59Lines
  unfold pairedDetour59Tm
  dsimp only [m59Lines, m59QRowStrings]
  refine clean_acc _ "q58 0Rq17 1Rq17\n" "q58 0Rq17 1Rq17" _ _ rfl ?_
  refine clean_acc _ "q57 0Rq17 1Lq38\n" "q57 0Rq17 1Lq38" _ _ rfl ?_
  refine clean_acc _ "q56 0Lq51 1Rq33\n" "q56 0Lq51 1Rq33" _ _ rfl ?_
  refine clean_acc _ "q55 0Lq41 1Rq47\n" "q55 0Lq41 1Rq47" _ _ rfl ?_
  refine clean_acc _ "q54 0Lq41 1Lq10\n" "q54 0Lq41 1Lq10" _ _ rfl ?_
  refine clean_acc _ "q53 0Lq57 1Rq45\n" "q53 0Lq57 1Rq45" _ _ rfl ?_
  refine clean_acc _ "q52 1Rq58 1Lq43\n" "q52 1Rq58 1Lq43" _ _ rfl ?_
  refine clean_acc _ "q51 0Lq50 1Lq42\n" "q51 0Lq50 1Lq42" _ _ rfl ?_
  refine clean_acc _ "q50 1Lq22 1Lq57\n" "q50 1Lq22 1Lq57" _ _ rfl ?_
  refine clean_acc _ "q49 1Rq56 1Lq40\n" "q49 1Rq56 1Lq40" _ _ rfl ?_
  refine clean_acc _ "q48 1Rq13 1Rq38\n" "q48 1Rq13 1Rq38" _ _ rfl ?_
  refine clean_acc _ "q47 0Rq37 1Rq37\n" "q47 0Rq37 1Rq37" _ _ rfl ?_
  refine clean_acc _ "q46 1Rq54 1Rq55\n" "q46 1Rq54 1Rq55" _ _ rfl ?_
  refine clean_acc _ "q45 0Rq36 1Rq36\n" "q45 0Rq36 1Rq36" _ _ rfl ?_
  refine clean_acc _ "q44 0Rq42 1Rq53\n" "q44 0Rq42 1Rq53" _ _ rfl ?_
  refine clean_acc _ "q43 0Lq52 1Lq52\n" "q43 0Lq52 1Lq52" _ _ rfl ?_
  refine clean_acc _ "q42 0Lq51 1Lq7\n" "q42 0Lq51 1Lq7" _ _ rfl ?_
  refine clean_acc _ "q41 0Rq17 1Lq50\n" "q41 0Rq17 1Lq50" _ _ rfl ?_
  refine clean_acc _ "q40 0Lq49 1Lq49\n" "q40 0Lq49 1Lq49" _ _ rfl ?_
  refine clean_acc _ "q39 0Rq48 1Rq31\n" "q39 0Rq48 1Rq31" _ _ rfl ?_
  refine clean_acc _ "q38 0Lq21 1Lq11\n" "q38 0Lq21 1Lq11" _ _ rfl ?_
  refine clean_acc _ "q37 0Rq46 1Rq47\n" "q37 0Rq46 1Rq47" _ _ rfl ?_
  refine clean_acc _ "q36 0Rq44 1Rq45\n" "q36 0Rq44 1Rq45" _ _ rfl ?_
  refine clean_acc _ "q35 1Lq29 1Lq25\n" "q35 1Lq29 1Lq25" _ _ rfl ?_
  refine clean_acc _ "q34 0Lq42 0Lq43\n" "q34 0Lq42 0Lq43" _ _ rfl ?_
  refine clean_acc _ "q33 0Rq46 1Rq41\n" "q33 0Rq46 1Rq41" _ _ rfl ?_
  refine clean_acc _ "q32 0Lq40 1Lq40\n" "q32 0Lq40 1Lq40" _ _ rfl ?_
  refine clean_acc _ "q31 0Rq39 1Rq39\n" "q31 0Rq39 1Rq39" _ _ rfl ?_
  refine clean_acc _ "q30 0Lq38 1Lq18\n" "q30 0Lq38 1Lq18" _ _ rfl ?_
  refine clean_acc _ "q29 0Rq36 1Rq37\n" "q29 0Rq36 1Rq37" _ _ rfl ?_
  refine clean_acc _ "q28 1Lq34 0Rq1\n" "q28 1Lq34 0Rq1" _ _ rfl ?_
  refine clean_acc _ "q27 0Lq16 1Lq16\n" "q27 0Lq16 1Lq16" _ _ rfl ?_
  refine clean_acc _ "q26 1Lq14 1Lq7\n" "q26 1Lq14 1Lq7" _ _ rfl ?_
  refine clean_acc _ "q25 0Lq35 1Lq17\n" "q25 0Lq35 1Lq17" _ _ rfl ?_
  refine clean_acc _ "q24 1Rq15 1Lq14\n" "q24 1Rq15 1Lq14" _ _ rfl ?_
  refine clean_acc _ "q23 0Rq33 1Lq34\n" "q23 0Rq33 1Lq34" _ _ rfl ?_
  refine clean_acc _ "q22 0Lq13 1Lq13\n" "q22 0Lq13 1Lq13" _ _ rfl ?_
  refine clean_acc _ "q21 0Lq26 1Lq32\n" "q21 0Lq26 1Lq32" _ _ rfl ?_
  refine clean_acc _ "q20 1Lq27 0Rq31\n" "q20 1Lq27 0Rq31" _ _ rfl ?_
  refine clean_acc _ "q19 0Rq15 1Lq30\n" "q19 0Rq15 1Lq30" _ _ rfl ?_
  refine clean_acc _ "q18 1Lq25 0Lq11\n" "q18 1Lq25 0Lq11" _ _ rfl ?_
  refine clean_acc _ "q17 0Rq28 0Rq29\n" "q17 0Rq28 0Rq29" _ _ rfl ?_
  refine clean_acc _ "q16 1Rq26 1Lq27\n" "q16 1Rq26 1Lq27" _ _ rfl ?_
  refine clean_acc _ "q15 0Rq8 1Rq8\n" "q15 0Rq8 1Rq8" _ _ rfl ?_
  refine clean_acc _ "q14 1Lq24 0Lq25\n" "q14 1Lq24 0Lq25" _ _ rfl ?_
  refine clean_acc _ "q13 1Rq23 1Lq22\n" "q13 1Rq23 1Lq22" _ _ rfl ?_
  refine clean_acc _ "q12 1Lq21 0Lq22\n" "q12 1Lq21 0Lq22" _ _ rfl ?_
  refine clean_acc _ "q11 0Lq19 1Lq20\n" "q11 0Lq19 1Lq20" _ _ rfl ?_
  refine clean_acc _ "q10 0Rq17 0Lq18\n" "q10 0Rq17 0Lq18" _ _ rfl ?_
  refine clean_acc _ "q9 0Lq0 1Lq16\n" "q9 0Lq0 1Lq16" _ _ rfl ?_
  refine clean_acc _ "q8 0Rq2 1Rq15\n" "q8 0Rq2 1Rq15" _ _ rfl ?_
  refine clean_acc _ "q7 0Lq12 1Lq11\n" "q7 0Lq12 1Lq11" _ _ rfl ?_
  refine clean_acc _ "q6 0Lq11 0Lq9\n" "q6 0Lq11 0Lq9" _ _ rfl ?_
  refine clean_acc _ "q5 0Lq9 0Lq10\n" "q5 0Lq9 0Lq10" _ _ rfl ?_
  refine clean_acc _ "q4 0Lq24 1Rq8\n" "q4 0Lq24 1Rq8" _ _ rfl ?_
  refine clean_acc _ "q3 1Lq7 1Lq1\n" "q3 1Lq7 1Lq1" _ _ rfl ?_
  refine clean_acc _ "q2 0Lq5 0Lq6\n" "q2 0Lq5 0Lq6" _ _ rfl ?_
  refine clean_acc _ "q1 1Lq3 1Rq4\n" "q1 1Lq3 1Rq4" _ _ rfl ?_
  refine clean_acc _ "q0 0Lq1 0Lq2\n" "q0 0Lq1 0Lq2" _ _ rfl ?_
  refine clean_acc _ "\n" "" _ _ rfl ?_
  refine clean_acc _ "mark q3 0\n" "mark q3 0" _ _ rfl ?_
  exact clean_acc_base "entry q0\n" "entry q0" _ rfl

theorem parse_pairedDetour59 : parseMarkedMachine pairedDetour59Tm = some (M59, 3, false) := by
  have htbl : parseQTableRows 0 (m59QRowStrings.map String.toList) = some M59.table := by
    dsimp only [m59QRowStrings, List.map, M59]
    refine parseQTableRows_step 0 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 1 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 2 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 3 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 4 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 5 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 6 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 7 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 8 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 9 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 10 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 11 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 12 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 13 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 14 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 15 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 16 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 17 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 18 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 19 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 20 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 21 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 22 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 23 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 24 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 25 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 26 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 27 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 28 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 29 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 30 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 31 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 32 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 33 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 34 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 35 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 36 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 37 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 38 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 39 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 40 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 41 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 42 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 43 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 44 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 45 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 46 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 47 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 48 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 49 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 50 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 51 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 52 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 53 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 54 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 55 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 56 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 57 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 58 _ _ _ _ _ rfl rfl
  exact parseMarkedMachine_of_parts pairedDetour59Tm m59QRowStrings M59.table
    pairedDetour59Tm_clean_eq rfl rfl htbl

private def m60QRowStrings : List String :=
  [ "q0 0Lq1 0Lq2", "q1 1Lq3 1Rq4", "q2 0Lq5 0Lq6", "q3 1Lq7 1Lq1", "q4 0Lq8 1Rq9", "q5 0Lq10 0Lq11", "q6 0Lq12 0Lq10", "q7 0Lq13 1Lq12", "q8 1Lq14 1Lq15", "q9 0Rq2 1Rq16", "q10 0Lq0 1Lq17", "q11 0Rq18 0Lq19", "q12 0Lq20 1Lq21", "q13 1Lq22 0Lq23", "q14 1Rq24 1Lq23", "q15 1Lq25 0Lq26", "q16 0Rq9 1Rq9", "q17 1Rq27 1Lq28", "q18 0Rq29 0Rq30", "q19 1Lq26 0Lq12", "q20 0Rq16 1Lq31", "q21 1Lq28 0Rq32", "q22 0Lq27 1Lq33", "q23 0Lq14 1Lq14", "q24 0Rq34 1Lq35", "q25 1Rq16 0Rq30", "q26 0Lq36 1Lq25", "q27 1Lq15 1Lq7", "q28 0Lq17 1Lq17", "q29 1Lq35 0Rq1", "q30 0Rq37 1Rq38", "q31 0Lq39 1Lq19", "q32 0Rq40 1Rq40", "q33 0Lq41 1Lq41", "q34 1Rq8 1Rq42", "q35 0Lq43 0Lq44", "q36 1Lq30 1Lq26", "q37 0Rq45 1Rq46", "q38 0Rq47 1Rq48", "q39 0Lq22 1Lq12", "q40 0Rq49 1Rq32", "q41 0Lq50 1Lq50", "q42 0Rq18 1Lq51", "q43 0Lq52 1Lq7", "q44 0Lq53 1Lq53", "q45 0Rq43 1Rq54", "q46 0Rq37 1Rq37", "q47 1Rq55 1Rq56", "q48 0Rq38 1Rq38", "q49 1Rq14 1Rq39", "q50 1Rq57 1Lq41", "q51 1Lq23 1Lq58", "q52 0Lq51 1Lq43", "q53 1Rq59 1Lq44", "q54 0Lq58 1Rq46", "q55 0Lq42 1Lq11", "q56 0Lq42 1Rq48", "q57 0Lq52 1Rq34", "q58 0Rq18 1Lq39", "q59 0Rq18 1Rq18" ]

private def m60Lines : List String :=
  "entry q0" :: "mark q3 0" :: "" :: m60QRowStrings

private theorem pairedContext60Tm_clean_eq :
    pairedContext60Tm.toList.filter (fun c => c != '\r') = joinLines m60Lines := by
  rw [← List.append_nil (pairedContext60Tm.toList.filter (fun c => c != '\r'))]
  change (pairedContext60Tm.toList.filter (fun c => c != '\r')) ++ joinLines [] = joinLines m60Lines
  unfold pairedContext60Tm
  dsimp only [m60Lines, m60QRowStrings]
  refine clean_acc _ "q59 0Rq18 1Rq18\n" "q59 0Rq18 1Rq18" _ _ rfl ?_
  refine clean_acc _ "q58 0Rq18 1Lq39\n" "q58 0Rq18 1Lq39" _ _ rfl ?_
  refine clean_acc _ "q57 0Lq52 1Rq34\n" "q57 0Lq52 1Rq34" _ _ rfl ?_
  refine clean_acc _ "q56 0Lq42 1Rq48\n" "q56 0Lq42 1Rq48" _ _ rfl ?_
  refine clean_acc _ "q55 0Lq42 1Lq11\n" "q55 0Lq42 1Lq11" _ _ rfl ?_
  refine clean_acc _ "q54 0Lq58 1Rq46\n" "q54 0Lq58 1Rq46" _ _ rfl ?_
  refine clean_acc _ "q53 1Rq59 1Lq44\n" "q53 1Rq59 1Lq44" _ _ rfl ?_
  refine clean_acc _ "q52 0Lq51 1Lq43\n" "q52 0Lq51 1Lq43" _ _ rfl ?_
  refine clean_acc _ "q51 1Lq23 1Lq58\n" "q51 1Lq23 1Lq58" _ _ rfl ?_
  refine clean_acc _ "q50 1Rq57 1Lq41\n" "q50 1Rq57 1Lq41" _ _ rfl ?_
  refine clean_acc _ "q49 1Rq14 1Rq39\n" "q49 1Rq14 1Rq39" _ _ rfl ?_
  refine clean_acc _ "q48 0Rq38 1Rq38\n" "q48 0Rq38 1Rq38" _ _ rfl ?_
  refine clean_acc _ "q47 1Rq55 1Rq56\n" "q47 1Rq55 1Rq56" _ _ rfl ?_
  refine clean_acc _ "q46 0Rq37 1Rq37\n" "q46 0Rq37 1Rq37" _ _ rfl ?_
  refine clean_acc _ "q45 0Rq43 1Rq54\n" "q45 0Rq43 1Rq54" _ _ rfl ?_
  refine clean_acc _ "q44 0Lq53 1Lq53\n" "q44 0Lq53 1Lq53" _ _ rfl ?_
  refine clean_acc _ "q43 0Lq52 1Lq7\n" "q43 0Lq52 1Lq7" _ _ rfl ?_
  refine clean_acc _ "q42 0Rq18 1Lq51\n" "q42 0Rq18 1Lq51" _ _ rfl ?_
  refine clean_acc _ "q41 0Lq50 1Lq50\n" "q41 0Lq50 1Lq50" _ _ rfl ?_
  refine clean_acc _ "q40 0Rq49 1Rq32\n" "q40 0Rq49 1Rq32" _ _ rfl ?_
  refine clean_acc _ "q39 0Lq22 1Lq12\n" "q39 0Lq22 1Lq12" _ _ rfl ?_
  refine clean_acc _ "q38 0Rq47 1Rq48\n" "q38 0Rq47 1Rq48" _ _ rfl ?_
  refine clean_acc _ "q37 0Rq45 1Rq46\n" "q37 0Rq45 1Rq46" _ _ rfl ?_
  refine clean_acc _ "q36 1Lq30 1Lq26\n" "q36 1Lq30 1Lq26" _ _ rfl ?_
  refine clean_acc _ "q35 0Lq43 0Lq44\n" "q35 0Lq43 0Lq44" _ _ rfl ?_
  refine clean_acc _ "q34 1Rq8 1Rq42\n" "q34 1Rq8 1Rq42" _ _ rfl ?_
  refine clean_acc _ "q33 0Lq41 1Lq41\n" "q33 0Lq41 1Lq41" _ _ rfl ?_
  refine clean_acc _ "q32 0Rq40 1Rq40\n" "q32 0Rq40 1Rq40" _ _ rfl ?_
  refine clean_acc _ "q31 0Lq39 1Lq19\n" "q31 0Lq39 1Lq19" _ _ rfl ?_
  refine clean_acc _ "q30 0Rq37 1Rq38\n" "q30 0Rq37 1Rq38" _ _ rfl ?_
  refine clean_acc _ "q29 1Lq35 0Rq1\n" "q29 1Lq35 0Rq1" _ _ rfl ?_
  refine clean_acc _ "q28 0Lq17 1Lq17\n" "q28 0Lq17 1Lq17" _ _ rfl ?_
  refine clean_acc _ "q27 1Lq15 1Lq7\n" "q27 1Lq15 1Lq7" _ _ rfl ?_
  refine clean_acc _ "q26 0Lq36 1Lq25\n" "q26 0Lq36 1Lq25" _ _ rfl ?_
  refine clean_acc _ "q25 1Rq16 0Rq30\n" "q25 1Rq16 0Rq30" _ _ rfl ?_
  refine clean_acc _ "q24 0Rq34 1Lq35\n" "q24 0Rq34 1Lq35" _ _ rfl ?_
  refine clean_acc _ "q23 0Lq14 1Lq14\n" "q23 0Lq14 1Lq14" _ _ rfl ?_
  refine clean_acc _ "q22 0Lq27 1Lq33\n" "q22 0Lq27 1Lq33" _ _ rfl ?_
  refine clean_acc _ "q21 1Lq28 0Rq32\n" "q21 1Lq28 0Rq32" _ _ rfl ?_
  refine clean_acc _ "q20 0Rq16 1Lq31\n" "q20 0Rq16 1Lq31" _ _ rfl ?_
  refine clean_acc _ "q19 1Lq26 0Lq12\n" "q19 1Lq26 0Lq12" _ _ rfl ?_
  refine clean_acc _ "q18 0Rq29 0Rq30\n" "q18 0Rq29 0Rq30" _ _ rfl ?_
  refine clean_acc _ "q17 1Rq27 1Lq28\n" "q17 1Rq27 1Lq28" _ _ rfl ?_
  refine clean_acc _ "q16 0Rq9 1Rq9\n" "q16 0Rq9 1Rq9" _ _ rfl ?_
  refine clean_acc _ "q15 1Lq25 0Lq26\n" "q15 1Lq25 0Lq26" _ _ rfl ?_
  refine clean_acc _ "q14 1Rq24 1Lq23\n" "q14 1Rq24 1Lq23" _ _ rfl ?_
  refine clean_acc _ "q13 1Lq22 0Lq23\n" "q13 1Lq22 0Lq23" _ _ rfl ?_
  refine clean_acc _ "q12 0Lq20 1Lq21\n" "q12 0Lq20 1Lq21" _ _ rfl ?_
  refine clean_acc _ "q11 0Rq18 0Lq19\n" "q11 0Rq18 0Lq19" _ _ rfl ?_
  refine clean_acc _ "q10 0Lq0 1Lq17\n" "q10 0Lq0 1Lq17" _ _ rfl ?_
  refine clean_acc _ "q9 0Rq2 1Rq16\n" "q9 0Rq2 1Rq16" _ _ rfl ?_
  refine clean_acc _ "q8 1Lq14 1Lq15\n" "q8 1Lq14 1Lq15" _ _ rfl ?_
  refine clean_acc _ "q7 0Lq13 1Lq12\n" "q7 0Lq13 1Lq12" _ _ rfl ?_
  refine clean_acc _ "q6 0Lq12 0Lq10\n" "q6 0Lq12 0Lq10" _ _ rfl ?_
  refine clean_acc _ "q5 0Lq10 0Lq11\n" "q5 0Lq10 0Lq11" _ _ rfl ?_
  refine clean_acc _ "q4 0Lq8 1Rq9\n" "q4 0Lq8 1Rq9" _ _ rfl ?_
  refine clean_acc _ "q3 1Lq7 1Lq1\n" "q3 1Lq7 1Lq1" _ _ rfl ?_
  refine clean_acc _ "q2 0Lq5 0Lq6\n" "q2 0Lq5 0Lq6" _ _ rfl ?_
  refine clean_acc _ "q1 1Lq3 1Rq4\n" "q1 1Lq3 1Rq4" _ _ rfl ?_
  refine clean_acc _ "q0 0Lq1 0Lq2\n" "q0 0Lq1 0Lq2" _ _ rfl ?_
  refine clean_acc _ "\n" "" _ _ rfl ?_
  refine clean_acc _ "mark q3 0\n" "mark q3 0" _ _ rfl ?_
  exact clean_acc_base "entry q0\n" "entry q0" _ rfl

theorem parse_pairedContext60 : parseMarkedMachine pairedContext60Tm = some (M60, 3, false) := by
  have htbl : parseQTableRows 0 (m60QRowStrings.map String.toList) = some M60.table := by
    dsimp only [m60QRowStrings, List.map, M60]
    refine parseQTableRows_step 0 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 1 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 2 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 3 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 4 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 5 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 6 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 7 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 8 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 9 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 10 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 11 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 12 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 13 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 14 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 15 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 16 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 17 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 18 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 19 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 20 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 21 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 22 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 23 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 24 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 25 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 26 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 27 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 28 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 29 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 30 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 31 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 32 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 33 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 34 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 35 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 36 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 37 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 38 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 39 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 40 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 41 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 42 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 43 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 44 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 45 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 46 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 47 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 48 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 49 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 50 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 51 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 52 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 53 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 54 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 55 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 56 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 57 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 58 _ _ _ _ _ rfl ?_
    refine parseQTableRows_step 59 _ _ _ _ _ rfl rfl
  exact parseMarkedMachine_of_parts pairedContext60Tm m60QRowStrings M60.table
    pairedContext60Tm_clean_eq rfl rfl htbl

/-! ## 3. Totality of `M59` and `M60` -/

private def rowTotalCheck (n : Nat) (row : Trans × Trans) : Bool :=
  match row.1.next, row.2.next with
  | some q0, some q1 => decide (q0 < n) && decide (q1 < n)
  | _, _ => false

private theorem rowTotalCheck_sound {n : Nat} {row : Trans × Trans}
    (h : rowTotalCheck n row = true) :
    (∃ q0 < n, row.1.next = some q0) ∧ (∃ q1 < n, row.2.next = some q1) := by
  unfold rowTotalCheck at h
  cases h0 : row.1.next <;> cases h1 : row.2.next <;> simp [h0, h1] at h
  exact ⟨⟨_, ⟨h.1, rfl⟩⟩, ⟨_, ⟨h.2, rfl⟩⟩⟩

private theorem m59_all_rows_total : M59.table.all (rowTotalCheck M59.table.length) = true := rfl
private theorem m60_all_rows_total : M60.table.all (rowTotalCheck M60.table.length) = true := rfl

theorem m59_total : ∀ i : Fin M59.table.length,
    (∃ q0 < M59.table.length, (M59.table[i]).1.next = some q0) ∧
    (∃ q1 < M59.table.length, (M59.table[i]).2.next = some q1) := by
  intro i
  exact rowTotalCheck_sound (List.all_eq_true.mp m59_all_rows_total _ (List.getElem_mem ..))

theorem m60_total : ∀ i : Fin M60.table.length,
    (∃ q0 < M60.table.length, (M60.table[i]).1.next = some q0) ∧
    (∃ q1 < M60.table.length, (M60.table[i]).2.next = some q1) := by
  intro i
  exact rowTotalCheck_sound (List.all_eq_true.mp m60_all_rows_total _ (List.getElem_mem ..))

/-! ## 4. Named 94-Constructor `Role`, `namedStep`, `inBlock`, & 144-Projection Cover -/

inductive Role where
  | BackModeV
  | BackToEnd
  | BackToLoan
  | BackToScopeE
  | BackToScopeEstep0
  | BankBackWallV
  | BankWestT
  | BankWestV
  | BeforeEOwner0
  | BeforeFailedLoanT
  | BeforeHScopeV
  | BeforeScopeRepayV
  | BeforeU2V
  | CommitZeroV
  | ENumericV
  | EastFromRealOpen0
  | EndCaseT
  | EndCaseV
  | EndPos0
  | EnterE
  | EnterSingleCandidateV
  | EraseHeadU1T
  | FillOutputT
  | FindDone
  | FindDonestep0
  | FirstGrantSentinelT
  | FirstGrantSentinelV
  | FollowingRepaid0
  | GrantPreviousV
  | HoldOpenT
  | LastUnitV
  | LeaseLeft
  | LeaseLeftstep0
  | LeaveHScopeT
  | LeaveInitialHT
  | MarkNewHT
  | Omega0
  | OmegaWallT
  | OmegaWallV
  | OneZeroNextT
  | Out0
  | Out0step0
  | Out1
  | Out1step0
  | OutGate0
  | OutOneNextT
  | PairSkipT
  | PairSkipV
  | PastHFrontier0
  | PayOldNumberT
  | PayOldNumberV
  | PayPreissuedV
  | PeekOneV
  | PhysicalModeT
  | PosSentinelT
  | PosSentinelV
  | ProbeH0
  | ProbeH1
  | RecoverHBack0
  | RecoverHFinalV
  | RenewPaintV
  | RenewTestT
  | RepayAcceptedHT
  | RestoreScopeClose
  | ReturnFromNewTile0
  | Root0
  | Root1
  | Root2
  | Root3
  | Root4
  | Root5
  | ScopeDebtV
  | ScopeHoldU
  | ScopeNextTag
  | ScopePairFirstV
  | ScopeUnitT
  | ScopeV
  | ScopeXFirstT
  | SeekScopeDebt
  | SeekScopeDebtstep0
  | SkipBareT
  | SkipFailedNumericV
  | Src
  | SrcEndV
  | SrcV
  | TailBeforeV
  | TailEraseJFirst
  | TailEraseX
  | TailFirstTag
  | TailV
  | WalkPastFixedE
  | ZeroTail1
  | ZeroTail2
  | ZeroTail3
  deriving Repr

def Role.idx : Role → Nat
  | .BackModeV => 0
  | .BackToEnd => 1
  | .BackToLoan => 2
  | .BackToScopeE => 3
  | .BackToScopeEstep0 => 4
  | .BankBackWallV => 5
  | .BankWestT => 6
  | .BankWestV => 7
  | .BeforeEOwner0 => 8
  | .BeforeFailedLoanT => 9
  | .BeforeHScopeV => 10
  | .BeforeScopeRepayV => 11
  | .BeforeU2V => 12
  | .CommitZeroV => 13
  | .ENumericV => 14
  | .EastFromRealOpen0 => 15
  | .EndCaseT => 16
  | .EndCaseV => 17
  | .EndPos0 => 18
  | .EnterE => 19
  | .EnterSingleCandidateV => 20
  | .EraseHeadU1T => 21
  | .FillOutputT => 22
  | .FindDone => 23
  | .FindDonestep0 => 24
  | .FirstGrantSentinelT => 25
  | .FirstGrantSentinelV => 26
  | .FollowingRepaid0 => 27
  | .GrantPreviousV => 28
  | .HoldOpenT => 29
  | .LastUnitV => 30
  | .LeaseLeft => 31
  | .LeaseLeftstep0 => 32
  | .LeaveHScopeT => 33
  | .LeaveInitialHT => 34
  | .MarkNewHT => 35
  | .Omega0 => 36
  | .OmegaWallT => 37
  | .OmegaWallV => 38
  | .OneZeroNextT => 39
  | .Out0 => 40
  | .Out0step0 => 41
  | .Out1 => 42
  | .Out1step0 => 43
  | .OutGate0 => 44
  | .OutOneNextT => 45
  | .PairSkipT => 46
  | .PairSkipV => 47
  | .PastHFrontier0 => 48
  | .PayOldNumberT => 49
  | .PayOldNumberV => 50
  | .PayPreissuedV => 51
  | .PeekOneV => 52
  | .PhysicalModeT => 53
  | .PosSentinelT => 54
  | .PosSentinelV => 55
  | .ProbeH0 => 56
  | .ProbeH1 => 57
  | .RecoverHBack0 => 58
  | .RecoverHFinalV => 59
  | .RenewPaintV => 60
  | .RenewTestT => 61
  | .RepayAcceptedHT => 62
  | .RestoreScopeClose => 63
  | .ReturnFromNewTile0 => 64
  | .Root0 => 65
  | .Root1 => 66
  | .Root2 => 67
  | .Root3 => 68
  | .Root4 => 69
  | .Root5 => 70
  | .ScopeDebtV => 71
  | .ScopeHoldU => 72
  | .ScopeNextTag => 73
  | .ScopePairFirstV => 74
  | .ScopeUnitT => 75
  | .ScopeV => 76
  | .ScopeXFirstT => 77
  | .SeekScopeDebt => 78
  | .SeekScopeDebtstep0 => 79
  | .SkipBareT => 80
  | .SkipFailedNumericV => 81
  | .Src => 82
  | .SrcEndV => 83
  | .SrcV => 84
  | .TailBeforeV => 85
  | .TailEraseJFirst => 86
  | .TailEraseX => 87
  | .TailFirstTag => 88
  | .TailV => 89
  | .WalkPastFixedE => 90
  | .ZeroTail1 => 91
  | .ZeroTail2 => 92
  | .ZeroTail3 => 93

def allRoles : List Role :=
  [ .BackModeV, .BackToEnd, .BackToLoan, .BackToScopeE, .BackToScopeEstep0, .BankBackWallV, .BankWestT, .BankWestV, .BeforeEOwner0, .BeforeFailedLoanT, .BeforeHScopeV, .BeforeScopeRepayV, .BeforeU2V, .CommitZeroV, .ENumericV, .EastFromRealOpen0, .EndCaseT, .EndCaseV, .EndPos0, .EnterE, .EnterSingleCandidateV, .EraseHeadU1T, .FillOutputT, .FindDone, .FindDonestep0, .FirstGrantSentinelT, .FirstGrantSentinelV, .FollowingRepaid0, .GrantPreviousV, .HoldOpenT, .LastUnitV, .LeaseLeft, .LeaseLeftstep0, .LeaveHScopeT, .LeaveInitialHT, .MarkNewHT, .Omega0, .OmegaWallT, .OmegaWallV, .OneZeroNextT, .Out0, .Out0step0, .Out1, .Out1step0, .OutGate0, .OutOneNextT, .PairSkipT, .PairSkipV, .PastHFrontier0, .PayOldNumberT, .PayOldNumberV, .PayPreissuedV, .PeekOneV, .PhysicalModeT, .PosSentinelT, .PosSentinelV, .ProbeH0, .ProbeH1, .RecoverHBack0, .RecoverHFinalV, .RenewPaintV, .RenewTestT, .RepayAcceptedHT, .RestoreScopeClose, .ReturnFromNewTile0, .Root0, .Root1, .Root2, .Root3, .Root4, .Root5, .ScopeDebtV, .ScopeHoldU, .ScopeNextTag, .ScopePairFirstV, .ScopeUnitT, .ScopeV, .ScopeXFirstT, .SeekScopeDebt, .SeekScopeDebtstep0, .SkipBareT, .SkipFailedNumericV, .Src, .SrcEndV, .SrcV, .TailBeforeV, .TailEraseJFirst, .TailEraseX, .TailFirstTag, .TailV, .WalkPastFixedE, .ZeroTail1, .ZeroTail2, .ZeroTail3 ]

def Role.ofIdx (i : Nat) : Role :=
  allRoles.getD i .BackModeV

theorem Role.ofIdx_idx (r : Role) : Role.ofIdx r.idx = r := by
  cases r <;> rfl

theorem Role.idx_inj {r1 r2 : Role} (h : r1.idx = r2.idx) : r1 = r2 := by
  have := congrArg Role.ofIdx h
  rwa [Role.ofIdx_idx, Role.ofIdx_idx] at this

instance : DecidableEq Role := fun r1 r2 =>
  if h : r1.idx = r2.idx then isTrue (Role.idx_inj h)
  else isFalse (fun heq => h (congrArg Role.idx heq))

/-- Exact named-role partial transition function from `paired-context60-named.json`. -/
def namedStep : Role → Bool → Option (Bool × Dir × Role)
  | r, false =>
    match r with
    | .BackModeV => some (false, .R, .EnterE)
    | .BackToEnd => some (true, .R, .BackModeV)
    | .BackToLoan => some (true, .R, .FollowingRepaid0)
    | .BackToScopeE => some (true, .R, .EnterSingleCandidateV)
    | .BackToScopeEstep0 => some (false, .L, .BackToScopeE)
    | .BankBackWallV => some (false, .R, .FindDone)
    | .BankWestT => some (true, .L, .SrcV)
    | .BankWestV => some (false, .L, .BankWestT)
    | .BeforeEOwner0 => some (false, .L, .BackToLoan)
    | .BeforeFailedLoanT => none
    | .BeforeHScopeV => none
    | .BeforeScopeRepayV => none
    | .BeforeU2V => some (false, .R, .Src)
    | .CommitZeroV => some (false, .L, .FillOutputT)
    | .ENumericV => some (false, .R, .Src)
    | .EastFromRealOpen0 => none
    | .EndCaseT => none
    | .EndCaseV => some (false, .L, .EndPos0)
    | .EndPos0 => none
    | .EnterE => none
    | .EnterSingleCandidateV => some (false, .L, .BeforeFailedLoanT)
    | .EraseHeadU1T => none
    | .FillOutputT => some (true, .L, .ReturnFromNewTile0)
    | .FindDone => some (false, .R, .TailBeforeV)
    | .FindDonestep0 => some (false, .R, .FindDone)
    | .FirstGrantSentinelT => some (false, .L, .PairSkipV)
    | .FirstGrantSentinelV => none
    | .FollowingRepaid0 => some (false, .R, .Src)
    | .GrantPreviousV => some (false, .L, .MarkNewHT)
    | .HoldOpenT => some (true, .R, .FindDonestep0)
    | .LastUnitV => some (false, .R, .PosSentinelT)
    | .LeaseLeft => some (true, .R, .OmegaWallV)
    | .LeaseLeftstep0 => some (false, .L, .LeaseLeft)
    | .LeaveHScopeT => some (false, .L, .BackToScopeEstep0)
    | .LeaveInitialHT => some (false, .L, .SkipFailedNumericV)
    | .MarkNewHT => none
    | .Omega0 => none
    | .OmegaWallT => none
    | .OmegaWallV => some (true, .L, .OmegaWallT)
    | .OneZeroNextT => some (false, .L, .PayPreissuedV)
    | .Out0 => some (false, .R, .OutGate0)
    | .Out0step0 => some (false, .R, .Out0)
    | .Out1 => some (false, .R, .PeekOneV)
    | .Out1step0 => some (false, .R, .Out1)
    | .OutGate0 => some (false, .R, .ProbeH0)
    | .OutOneNextT => some (false, .L, .PayPreissuedV)
    | .PairSkipT => none
    | .PairSkipV => some (false, .L, .PairSkipT)
    | .PastHFrontier0 => none
    | .PayOldNumberT => some (true, .L, .PairSkipV)
    | .PayOldNumberV => some (false, .L, .PayOldNumberT)
    | .PayPreissuedV => none
    | .PeekOneV => some (true, .R, .OneZeroNextT)
    | .PhysicalModeT => some (true, .R, .ZeroTail1)
    | .PosSentinelT => some (false, .R, .PosSentinelV)
    | .PosSentinelV => some (true, .L, .LeaveInitialHT)
    | .ProbeH0 => some (false, .L, .CommitZeroV)
    | .ProbeH1 => some (false, .L, .FirstGrantSentinelV)
    | .RecoverHBack0 => none
    | .RecoverHFinalV => some (false, .L, .RecoverHBack0)
    | .RenewPaintV => some (true, .L, .RenewTestT)
    | .RenewTestT => some (true, .L, .Root0)
    | .RepayAcceptedHT => some (true, .L, .RecoverHFinalV)
    | .RestoreScopeClose => some (true, .L, .LeaseLeftstep0)
    | .ReturnFromNewTile0 => some (false, .L, .BackToEnd)
    | .Root0 => some (false, .L, .Root1)
    | .Root1 => some (true, .L, .Root2)
    | .Root2 => some (false, .L, .Root3)
    | .Root3 => some (true, .L, .Root4)
    | .Root4 => some (true, .L, .Root5)
    | .Root5 => some (true, .R, .FindDonestep0)
    | .ScopeDebtV => some (true, .R, .PhysicalModeT)
    | .ScopeHoldU => none
    | .ScopeNextTag => some (false, .L, .BeforeHScopeV)
    | .ScopePairFirstV => some (false, .L, .ScopeXFirstT)
    | .ScopeUnitT => some (false, .R, .BankBackWallV)
    | .ScopeV => some (false, .L, .ScopeUnitT)
    | .ScopeXFirstT => none
    | .SeekScopeDebt => some (false, .R, .ScopeDebtV)
    | .SeekScopeDebtstep0 => some (false, .R, .SeekScopeDebt)
    | .SkipBareT => none
    | .SkipFailedNumericV => some (false, .L, .BeforeFailedLoanT)
    | .Src => some (false, .R, .SrcEndV)
    | .SrcEndV => none
    | .SrcV => some (false, .R, .Out0)
    | .TailBeforeV => some (false, .L, .TailEraseX)
    | .TailEraseJFirst => some (false, .L, .ScopeV)
    | .TailEraseX => some (false, .L, .TailV)
    | .TailFirstTag => some (false, .L, .RenewPaintV)
    | .TailV => some (false, .L, .TailFirstTag)
    | .WalkPastFixedE => none
    | .ZeroTail1 => some (false, .R, .ZeroTail2)
    | .ZeroTail2 => some (true, .R, .ZeroTail3)
    | .ZeroTail3 => some (true, .L, .BackToEnd)
  | r, true =>
    match r with
    | .BackModeV => some (true, .L, .WalkPastFixedE)
    | .BackToEnd => some (true, .L, .ReturnFromNewTile0)
    | .BackToLoan => some (true, .L, .BeforeEOwner0)
    | .BackToScopeE => some (true, .L, .BackToScopeEstep0)
    | .BackToScopeEstep0 => some (true, .L, .BackToScopeE)
    | .BankBackWallV => none
    | .BankWestT => some (true, .L, .BankWestV)
    | .BankWestV => none
    | .BeforeEOwner0 => some (true, .L, .BackToLoan)
    | .BeforeFailedLoanT => some (true, .L, .SkipFailedNumericV)
    | .BeforeHScopeV => some (true, .L, .LeaveHScopeT)
    | .BeforeScopeRepayV => some (true, .L, .RestoreScopeClose)
    | .BeforeU2V => some (true, .L, .ScopeXFirstT)
    | .CommitZeroV => none
    | .ENumericV => some (true, .L, .SkipBareT)
    | .EastFromRealOpen0 => some (true, .R, .SeekScopeDebt)
    | .EndCaseT => some (true, .R, .EndCaseV)
    | .EndCaseV => some (true, .R, .FindDone)
    | .EndPos0 => some (true, .L, .Root4)
    | .EnterE => some (true, .R, .ENumericV)
    | .EnterSingleCandidateV => some (true, .R, .EnterE)
    | .EraseHeadU1T => some (false, .L, .ScopeV)
    | .FillOutputT => none
    | .FindDone => some (true, .R, .FindDonestep0)
    | .FindDonestep0 => some (true, .R, .FindDone)
    | .FirstGrantSentinelT => none
    | .FirstGrantSentinelV => some (true, .L, .FirstGrantSentinelT)
    | .FollowingRepaid0 => some (true, .R, .Src)
    | .GrantPreviousV => none
    | .HoldOpenT => some (false, .R, .SrcV)
    | .LastUnitV => some (false, .L, .EraseHeadU1T)
    | .LeaseLeft => some (true, .L, .LeaseLeftstep0)
    | .LeaseLeftstep0 => some (true, .L, .LeaseLeft)
    | .LeaveHScopeT => some (true, .L, .BackToScopeEstep0)
    | .LeaveInitialHT => none
    | .MarkNewHT => some (false, .L, .ReturnFromNewTile0)
    | .Omega0 => some (true, .L, .LeaseLeftstep0)
    | .OmegaWallT => some (false, .L, .BankWestV)
    | .OmegaWallV => some (true, .L, .ScopeXFirstT)
    | .OneZeroNextT => some (true, .L, .PastHFrontier0)
    | .Out0 => some (true, .R, .Out0step0)
    | .Out0step0 => some (true, .R, .Out0)
    | .Out1 => some (true, .R, .Out1step0)
    | .Out1step0 => some (true, .R, .Out1)
    | .OutGate0 => some (true, .R, .ProbeH1)
    | .OutOneNextT => some (true, .R, .Out1step0)
    | .PairSkipT => some (true, .L, .GrantPreviousV)
    | .PairSkipV => some (true, .L, .LeaveHScopeT)
    | .PastHFrontier0 => some (false, .L, .RepayAcceptedHT)
    | .PayOldNumberT => none
    | .PayOldNumberV => none
    | .PayPreissuedV => some (true, .L, .FillOutputT)
    | .PeekOneV => some (true, .R, .OutOneNextT)
    | .PhysicalModeT => none
    | .PosSentinelT => none
    | .PosSentinelV => none
    | .ProbeH0 => some (true, .L, .PayOldNumberV)
    | .ProbeH1 => some (true, .R, .Out0step0)
    | .RecoverHBack0 => some (true, .L, .RecoverHFinalV)
    | .RecoverHFinalV => some (true, .L, .HoldOpenT)
    | .RenewPaintV => none
    | .RenewTestT => some (true, .L, .RenewPaintV)
    | .RepayAcceptedHT => none
    | .RestoreScopeClose => none
    | .ReturnFromNewTile0 => some (true, .L, .BackToEnd)
    | .Root0 => none
    | .Root1 => none
    | .Root2 => none
    | .Root3 => none
    | .Root4 => none
    | .Root5 => none
    | .ScopeDebtV => some (true, .R, .ScopeNextTag)
    | .ScopeHoldU => some (false, .R, .EastFromRealOpen0)
    | .ScopeNextTag => some (true, .L, .BeforeScopeRepayV)
    | .ScopePairFirstV => some (true, .L, .EraseHeadU1T)
    | .ScopeUnitT => some (true, .L, .ScopePairFirstV)
    | .ScopeV => some (true, .L, .ScopeHoldU)
    | .ScopeXFirstT => some (true, .L, .ScopeV)
    | .SeekScopeDebt => some (true, .R, .SeekScopeDebtstep0)
    | .SeekScopeDebtstep0 => some (true, .R, .SeekScopeDebt)
    | .SkipBareT => some (true, .L, .BeforeU2V)
    | .SkipFailedNumericV => some (true, .L, .ScopeXFirstT)
    | .Src => some (false, .R, .SrcV)
    | .SrcEndV => some (false, .R, .EndCaseT)
    | .SrcV => some (true, .R, .Out1)
    | .TailBeforeV => some (false, .L, .TailEraseJFirst)
    | .TailEraseJFirst => some (false, .L, .TailV)
    | .TailEraseX => some (false, .L, .LastUnitV)
    | .TailFirstTag => some (false, .L, .TailBeforeV)
    | .TailV => some (true, .L, .Omega0)
    | .WalkPastFixedE => some (false, .L, .BeforeEOwner0)
    | .ZeroTail1 => none
    | .ZeroTail2 => none
    | .ZeroTail3 => none

/-- Cover blocks list from `paired-context60-cover.json`. -/
def coverBlocksList : List (List Role) :=
  [ [.TailFirstTag]
  , [.EndCaseT, .RenewPaintV]
  , [.TailBeforeV]
  , [.RenewTestT]
  , [.EndCaseV]
  , [.TailEraseX]
  , [.TailEraseJFirst]
  , [.GrantPreviousV, .PayOldNumberV, .Root0, .ScopeXFirstT]
  , [.EndPos0, .ZeroTail3]
  , [.FindDone]
  , [.TailV]
  , [.LastUnitV, .PastHFrontier0]
  , [.BeforeScopeRepayV, .ScopeV]
  , [.MarkNewHT, .PayOldNumberT, .Root1]
  , [.BackToEnd, .PhysicalModeT]
  , [.OmegaWallT, .Root4]
  , [.BankBackWallV, .FindDonestep0]
  , [.LeaseLeft, .Omega0]
  , [.PosSentinelT, .Src]
  , [.EraseHeadU1T, .RepayAcceptedHT]
  , [.ScopeUnitT]
  , [.RestoreScopeClose, .ScopeHoldU]
  , [.BeforeHScopeV, .PairSkipV, .Root2]
  , [.ReturnFromNewTile0]
  , [.BackModeV, .ZeroTail1]
  , [.HoldOpenT, .Root5]
  , [.BankWestV, .RecoverHFinalV]
  , [.OmegaWallV, .PairSkipT, .Root3]
  , [.LeaseLeftstep0]
  , [.PosSentinelV, .SrcEndV]
  , [.SrcV]
  , [.ScopePairFirstV]
  , [.EastFromRealOpen0, .SeekScopeDebtstep0]
  , [.LeaveHScopeT]
  , [.EnterE, .ZeroTail2]
  , [.LeaveInitialHT, .WalkPastFixedE]
  , [.BankWestT, .RecoverHBack0]
  , [.Out0]
  , [.Out1]
  , [.FirstGrantSentinelT, .ScopeNextTag, .ScopeXFirstT]
  , [.SeekScopeDebt]
  , [.BackToScopeEstep0]
  , [.ENumericV, .PayPreissuedV]
  , [.ProbeH0, .SkipFailedNumericV]
  , [.BeforeEOwner0]
  , [.OutGate0]
  , [.Out0step0]
  , [.PeekOneV]
  , [.Out1step0]
  , [.ScopeDebtV]
  , [.BackToScopeE]
  , [.FillOutputT, .SkipBareT]
  , [.BeforeFailedLoanT, .CommitZeroV]
  , [.BackToLoan]
  , [.ProbeH1]
  , [.OneZeroNextT]
  , [.OutOneNextT]
  , [.EnterSingleCandidateV]
  , [.BeforeU2V, .FirstGrantSentinelV]
  , [.FollowingRepaid0] ]

/-- Cover blocks from `paired-context60-cover.json`: `blockRoles q` lists the roles packed into `q`. -/
def blockRoles (q : Fin 60) : List Role :=
  coverBlocksList.getD q.val []

/-- Relation `inBlock q r`: role `r` belongs to block `q` in `paired-context60-cover.json`. -/
def inBlock (q : Fin 60) (r : Role) : Bool :=
  (blockRoles q).contains r

def delta (M : Machine) (q : Nat) (x : Bool) : Option Trans :=
  match lookupRow M.table q with
  | none            => none
  | some (tr0, tr1) => some (if x then tr1 else tr0)

private def checkCoverArm (q : Fin 60) (r : Role) (b : Bool) : Bool :=
  match namedStep r b with
  | none => true
  | some (w, d, r') =>
    match delta M60 q.val b with
    | some { write := w0, dir := d0, next := some q' } =>
      if hq' : q' < 60 then
        (w0 == w) && (d0 == d) && inBlock ⟨q', hq'⟩ r' &&
        (decide (q.val = 3 ∧ b = false) == decide (r = .RenewTestT ∧ b = false))
      else false
    | _ => false

def allFin60 : List (Fin 60) := List.finRange 60

private theorem closed_cover_check :
    allFin60.all (fun q => (blockRoles q).all (fun r =>
      checkCoverArm q r false && checkCoverArm q r true)) = true := rfl

/-- The 144-projection closed-cover step lemma: any licensed `namedStep` from a role `r`
    in block `q` projects to the exact `M60` transition from `q`, lands in a block `q'`
    containing `r'`, and preserves & reflects the sole marked arm `(3, false) ↔ (.RenewTestT, false)`. -/
theorem inBlock_namedStep_projects {q : Fin 60} {r r' : Role} {b w : Bool} {d : Dir}
    (hin : inBlock q r = true)
    (hstep : namedStep r b = some (w, d, r')) :
    ∃ q' : Fin 60,
      delta M60 q.val b = some { write := w, dir := d, next := some q'.val } ∧
      inBlock q' r' = true ∧
      ((q.val = 3 ∧ b = false) ↔ (r = .RenewTestT ∧ b = false)) := by
  have h1 := List.all_eq_true.mp closed_cover_check q (List.mem_finRange q)
  have hrmem : r ∈ blockRoles q := List.contains_iff_mem.mp hin
  have h2 := List.all_eq_true.mp h1 r hrmem
  simp only [Bool.and_eq_true] at h2
  have hb : checkCoverArm q r b = true := by
    cases b
    · exact h2.1
    · exact h2.2
  unfold checkCoverArm at hb
  rw [hstep] at hb
  cases hd : delta M60 q.val b with
  | none => rw [hd] at hb; nomatch hb
  | some tr =>
    rcases tr with ⟨w0, d0, nxt⟩
    cases nxt with
    | none => rw [hd] at hb; nomatch hb
    | some q' =>
      rw [hd] at hb
      dsimp only at hb
      split at hb
      · next hlt =>
        simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_decide] at hb
        rcases hb with ⟨⟨⟨hw, hd0⟩, hin'⟩, hmark⟩
        subst hw; subst hd0
        exact ⟨⟨q', hlt⟩, rfl, hin', hmark⟩
      · nomatch hb

theorem inBlock_TailFirstTag_unique (q : Fin 60) :
    inBlock q .TailFirstTag = true ↔ q = ⟨0, by decide⟩ := by
  have hcheck : allFin60.all (fun x => inBlock x .TailFirstTag == decide (x = ⟨0, by decide⟩)) = true := rfl
  have h := beq_iff_eq.mp (List.all_eq_true.mp hcheck q (List.mem_finRange q))
  rw [h, decide_eq_true_eq]

theorem inBlock_RenewTestT_unique (q : Fin 60) :
    inBlock q .RenewTestT = true ↔ q = ⟨3, by decide⟩ := by
  have hcheck : allFin60.all (fun x => inBlock x .RenewTestT == decide (x = ⟨3, by decide⟩)) = true := rfl
  have h := beq_iff_eq.mp (List.all_eq_true.mp hcheck q (List.mem_finRange q))
  rw [h, decide_eq_true_eq]

theorem inBlock_three_iff (r : Role) :
    inBlock ⟨3, by decide⟩ r = true ↔ r = .RenewTestT := by
  change ([Role.RenewTestT] : List Role).contains r = true ↔ r = .RenewTestT
  rw [List.contains_iff_mem]
  simp

theorem inBlock_Omega0_unique (q : Fin 60) :
    inBlock q .Omega0 = true ↔ q = ⟨17, by decide⟩ := by
  have hcheck : allFin60.all (fun x => inBlock x .Omega0 == decide (x = ⟨17, by decide⟩)) = true := rfl
  have h := beq_iff_eq.mp (List.all_eq_true.mp hcheck q (List.mem_finRange q))
  rw [h, decide_eq_true_eq]

theorem inBlock_ScopeV_unique (q : Fin 60) :
    inBlock q .ScopeV = true ↔ q = ⟨12, by decide⟩ := by
  have hcheck : allFin60.all (fun x => inBlock x .ScopeV == decide (x = ⟨12, by decide⟩)) = true := rfl
  have h := beq_iff_eq.mp (List.all_eq_true.mp hcheck q (List.mem_finRange q))
  rw [h, decide_eq_true_eq]

theorem inBlock_Root0_unique (q : Fin 60) :
    inBlock q .Root0 = true ↔ q = ⟨7, by decide⟩ := by
  have hcheck : allFin60.all (fun x => inBlock x .Root0 == decide (x = ⟨7, by decide⟩)) = true := rfl
  have h := beq_iff_eq.mp (List.all_eq_true.mp hcheck q (List.mem_finRange q))
  rw [h, decide_eq_true_eq]

/-! ## 5. Generic Multi-Step `runFrom` Lemmas -/

def runFrom (M : Machine) : Nat → Config → Config
  | 0, c     => c
  | n + 1, c => runFrom M n (step M c)

@[simp] theorem runFrom_zero (M : Machine) (c : Config) :
    runFrom M 0 c = c := rfl

@[simp] theorem runFrom_succ (M : Machine) (n : Nat) (c : Config) :
    runFrom M (n + 1) c = runFrom M n (step M c) := rfl

theorem runFrom_step_comm (M : Machine) : (n : Nat) → (c : Config) →
    runFrom M n (step M c) = step M (runFrom M n c)
  | 0, _     => rfl
  | n + 1, c => runFrom_step_comm M n (step M c)

theorem runFrom_add (M : Machine) : (m n : Nat) → (c : Config) →
    runFrom M (m + n) c = runFrom M n (runFrom M m c)
  | 0, _, _     => by simp
  | m + 1, n, c => by
    have : m + 1 + n = (m + n) + 1 := by omega
    rw [this, runFrom_succ, runFrom_succ, runFrom_add M m n (step M c)]

theorem run_eq_runFrom (M : Machine) : (t : Nat) →
    run M t = runFrom M t (initConfig M)
  | 0     => rfl
  | t + 1 => by
    simp only [run, run_eq_runFrom M t, ← runFrom_step_comm]
    rfl

theorem run_add (M : Machine) (t dt : Nat) :
    run M (t + dt) = runFrom M dt (run M t) := by
  rw [run_eq_runFrom M (t + dt), run_eq_runFrom M t, runFrom_add]

theorem step_of_delta {M : Machine} {q : Nat} {c : Config} {tr : Trans}
    (hst : c.state = some q)
    (hd : delta M q (c.tape c.head) = some tr) :
    step M c =
      { state := tr.next
      , head  := tr.dir.stepHead c.head
      , tape  := fun p => if p = c.head then tr.write else c.tape p } := by
  unfold delta at hd
  cases c with
  | mk st hd0 tp0 =>
    dsimp only at hst hd ⊢
    subst hst
    unfold step
    dsimp only
    cases hrow : lookupRow M.table q with
    | none => rw [hrow] at hd; nomatch hd
    | some row =>
      rcases row with ⟨tr0, tr1⟩
      rw [hrow] at hd
      dsimp only at hd ⊢
      injection hd with htr
      rw [htr]

end BuchholzBeeper.Machine59

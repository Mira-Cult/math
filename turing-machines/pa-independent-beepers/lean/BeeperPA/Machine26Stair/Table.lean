import BeeperPA.Spec

/-!
# Literal 26-State Staircase Transition Beeper (`M26`) and No-Mark Subtable

Binds the exact 26-state binary Turing machine from
`kapila-stair-transition-beeper-26/machine26.tm` (`315` bytes) to `BeeperPA.Spec.Machine`,
proves `Spec.parseMachine machine26Tm = some M26`, defines `noMarkDelta` forbidding only the
marked arm `(qMark26 = 11, symMark26 = false)`, and provides generic `runFrom` lemmas and
the physical written-ones bound `filter_run_tape_le`.
-/

set_option autoImplicit false

namespace BeeperPA.Machine26Stair

open BeeperPA

/-! ## 1. Literal `.tm` Text and Concrete Machine `M26` -/

/-- Exact `.tm` text of `kapila-stair-transition-beeper-26/machine26.tm` (`315` bytes). -/
def machine26Tm : String :=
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
  "11 1L2 0R12\n" ++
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
  "25 0R3 0R3\n"

private abbrev trL0 (q : Nat) : Spec.Trans := { write := false, dir := .L, next := some q }
private abbrev trL1 (q : Nat) : Spec.Trans := { write := true,  dir := .L, next := some q }
private abbrev trR0 (q : Nat) : Spec.Trans := { write := false, dir := .R, next := some q }
private abbrev trR1 (q : Nat) : Spec.Trans := { write := true,  dir := .R, next := some q }

/-- Concrete 26-state staircase transition machine (`entry = 19`, mark `(11, false)`). -/
def M26 : Spec.Machine :=
  { entry := 19
  , table :=
      [ (trL0 1,  trL1 2)  -- 0  (Q0)
      , (trL1 0,  trL1 15) -- 1  (Q1)
      , (trR0 22, trL0 8)  -- 2  (Q10)
      , (trR0 4,  trR1 4)  -- 3  (Q12)
      , (trL1 5,  trR1 3)  -- 4  (Q13)
      , (trL0 19, trL1 2)  -- 5  (Q14)
      , (trL0 7,  trL0 23) -- 6  (Q15)
      , (trL0 24, trL1 6)  -- 7  (Q16)
      , (trL0 9,  trL1 21) -- 8  (Q17)
      , (trL1 24, trL1 8)  -- 9  (Q18)
      , (trR1 11, trR1 22) -- 10 (Q22)
      , (trL1 2,  trR0 12) -- 11 (Q26)  -- (11, false) is the sole marked transition
      , (trR0 11, trL1 16) -- 12 (Q27)
      , (trR0 13, trR0 14) -- 13 (Q28)
      , (trL0 14, trL1 1)  -- 14 (Q30)
      , (trL0 16, trR1 20) -- 15 (Q33)
      , (trR1 17, trL1 15) -- 16 (Q35)
      , (trR0 18, trR1 13) -- 17 (Q36)
      , (trR0 17, trR1 17) -- 18 (Q37)
      , (trL1 7,  trL0 6)  -- 19 (Q38)
      , (trR0 15, trR1 20) -- 20 (Q39)
      , (trR1 3,  trL1 8)  -- 21 (Q46)
      , (trR0 11, trR0 10) -- 22 (Q48)
      , (trR1 3,  trR1 19) -- 23 (Q49)
      , (trR0 25, trR0 23) -- 24 (Q78)
      , (trR0 3,  trR0 3)  -- 25 (Q79)
      ] }

def qMark26 : Nat := 11
def symMark26 : Bool := false

theorem m26_entry : M26.entry = 19 := rfl
theorem m26_numStates : M26.table.length = 26 := rfl

/-! ## 2. Exact Parser Proof (`parse_machine26`) -/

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

private def m26Lines : List String :=
  [ "entry=19"
  , "0 0L1 1L2", "1 1L0 1L15", "2 0R22 0L8", "3 0R4 1R4", "4 1L5 1R3"
  , "5 0L19 1L2", "6 0L7 0L23", "7 0L24 1L6", "8 0L9 1L21", "9 1L24 1L8"
  , "10 1R11 1R22", "11 1L2 0R12", "12 0R11 1L16", "13 0R13 0R14", "14 0L14 1L1"
  , "15 0L16 1R20", "16 1R17 1L15", "17 0R18 1R13", "18 0R17 1R17", "19 1L7 0L6"
  , "20 0R15 1R20", "21 1R3 1L8", "22 0R11 0R10", "23 1R3 1R19", "24 0R25 0R23"
  , "25 0R3 0R3" ]

private theorem m26_clean_eq :
    machine26Tm.toList.filter (fun c => c != '\r') = joinLines m26Lines := by
  unfold machine26Tm
  simp only [String.toList_append, List.append_assoc]
  dsimp only [m26Lines]
  refine clean_step "entry=19" _ _ (by decide) ?_
  refine clean_step "0 0L1 1L2" _ _ (by decide) ?_
  refine clean_step "1 1L0 1L15" _ _ (by decide) ?_
  refine clean_step "2 0R22 0L8" _ _ (by decide) ?_
  refine clean_step "3 0R4 1R4" _ _ (by decide) ?_
  refine clean_step "4 1L5 1R3" _ _ (by decide) ?_
  refine clean_step "5 0L19 1L2" _ _ (by decide) ?_
  refine clean_step "6 0L7 0L23" _ _ (by decide) ?_
  refine clean_step "7 0L24 1L6" _ _ (by decide) ?_
  refine clean_step "8 0L9 1L21" _ _ (by decide) ?_
  refine clean_step "9 1L24 1L8" _ _ (by decide) ?_
  refine clean_step "10 1R11 1R22" _ _ (by decide) ?_
  refine clean_step "11 1L2 0R12" _ _ (by decide) ?_
  refine clean_step "12 0R11 1L16" _ _ (by decide) ?_
  refine clean_step "13 0R13 0R14" _ _ (by decide) ?_
  refine clean_step "14 0L14 1L1" _ _ (by decide) ?_
  refine clean_step "15 0L16 1R20" _ _ (by decide) ?_
  refine clean_step "16 1R17 1L15" _ _ (by decide) ?_
  refine clean_step "17 0R18 1R13" _ _ (by decide) ?_
  refine clean_step "18 0R17 1R17" _ _ (by decide) ?_
  refine clean_step "19 1L7 0L6" _ _ (by decide) ?_
  refine clean_step "20 0R15 1R20" _ _ (by decide) ?_
  refine clean_step "21 1R3 1L8" _ _ (by decide) ?_
  refine clean_step "22 0R11 0R10" _ _ (by decide) ?_
  refine clean_step "23 1R3 1R19" _ _ (by decide) ?_
  refine clean_step "24 0R25 0R23" _ _ (by decide) ?_
  simp only [joinLines]
  exact (by decide : ("25 0R3 0R3\n".toList.filter (· != '\r')) = "25 0R3 0R3".toList ++ ['\n'])

theorem parse_machine26 : Spec.parseMachine machine26Tm = some M26 := by
  unfold Spec.parseMachine
  dsimp only
  rw [m26_clean_eq, splitBy_joinLines m26Lines (by decide)]
  have hfilt : ((m26Lines.map String.toList ++ [[]]).filter (fun l => !l.isEmpty)) =
      m26Lines.map String.toList := by decide
  rw [hfilt]
  have hsplit_hdr : Spec.splitBy '=' "entry=19".toList = [['e','n','t','r','y'], ['1','9']] := by decide
  have hp19 : Spec.parseNat ['1','9'] = some 19 := by decide
  have htbl : Spec.parseTableRows 0 ((m26Lines.tail).map String.toList) = some M26.table := by
    dsimp only [m26Lines, List.tail, List.map, M26]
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
    refine parseTableRows_step 25 _ _ _ _ _ (by decide) rfl
  have hcons : m26Lines.map String.toList = "entry=19".toList :: (m26Lines.tail).map String.toList := rfl
  rw [hcons]
  dsimp only
  rw [hsplit_hdr]
  simp only [hp19, htbl]
  rfl

/-! ## 3. Multi-step Iteration `runFrom` & No-Mark Subtable `noMarkDelta` -/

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

/-- Transition function for `M26` with the sole marked arm `(11, false)` removed. -/
def noMarkDelta (q : Nat) (x : Bool) : Option Spec.Trans :=
  if q = 11 ∧ x = false then none
  else delta M26 q x

theorem noMarkDelta_sound (q : Nat) (x : Bool) (tr : Spec.Trans)
    (h : noMarkDelta q x = some tr) : delta M26 q x = some tr := by
  unfold noMarkDelta at h
  split at h
  · nomatch h
  · exact h

private theorem lookupRow_none_of_ge : (T : Spec.Table) → (q : Nat) → T.length ≤ q →
    Spec.lookupRow T q = none
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: rs, q + 1, hle => lookupRow_none_of_ge rs q (by simp at hle; omega)

private theorem all_range_true {p : Nat → Bool} : (n : Nat) →
    (List.range n).all p = true → ∀ q, q < n → p q = true
  | 0, _, _, hq => nomatch hq
  | n + 1, hall, q, hq => by
    rw [List.range_succ, List.all_append] at hall
    simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true] at hall
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hlt | rfl
    · exact all_range_true n hall.1 q hlt
    · exact hall.2

private def checkArmSafe (q : Nat) (x : Bool) : Bool :=
  match noMarkDelta q x with
  | none => true
  | some tr =>
    decide (q < 26) && !(decide (q = 11) && !x) &&
      match tr.next with
      | some q' => decide (q' < 26)
      | none => false

private def checkAllSafe : Bool :=
  (List.range 26).all (fun q => checkArmSafe q false && checkArmSafe q true)

theorem noMarkDelta_safe (q : Nat) (x : Bool) (tr : Spec.Trans)
    (h : noMarkDelta q x = some tr) :
    q < 26 ∧ ¬ (q = 11 ∧ x = false) ∧ ∃ q', tr.next = some q' ∧ q' < 26 := by
  have hlt : q < 26 := by
    rcases Nat.lt_or_ge q 26 with hlt | hge
    · exact hlt
    · have hnone : Spec.lookupRow M26.table q = none :=
        lookupRow_none_of_ge M26.table q (by rw [m26_numStates]; exact hge)
      unfold noMarkDelta delta at h
      split at h
      · nomatch h
      · rw [hnone] at h; nomatch h
  have hchk : checkAllSafe = true := by decide
  have harm := all_range_true 26 hchk q hlt
  simp only [Bool.and_eq_true] at harm
  have hx : checkArmSafe q x = true := by
    cases x
    · exact harm.1
    · exact harm.2
  unfold checkArmSafe at hx
  rw [h] at hx
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
             decide_eq_true_eq, decide_eq_false_iff_not, Bool.not_eq_false'] at hx
  rcases hx with ⟨⟨_, hne⟩, hnext⟩
  refine ⟨hlt, ?_, ?_⟩
  · rintro ⟨rfl, rfl⟩
    cases hne with
    | inl h11 => exact h11 rfl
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

end BeeperPA.Machine26Stair

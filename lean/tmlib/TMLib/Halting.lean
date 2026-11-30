import TMLib.Beeping

/-!
# `TMLib.Halting`

Standard partial / halting two-way binary Turing machines with:
- Both undefined-slot halting (`M.trans q b = none`, i.e. `---` / `halt`) and
  Radó write-move-halt transitions (`next = none`, i.e. `1RH` / `1RZ`).
- Halting and non-halting predicates (`Halts`, `Nonhalting`) and persistence lemmas.
- State-exit (`BeepAt`), state-entry (`EnteringBeepAt`), marked-transition
  (`MarkedBeepAt`), and row-flag (`RowBeepAt`) observers and cumulative counters
  (`beepCount`, `enteringBeepCount`, `markedBeepCount`, `rowBeepCount`).
- Decidable totality (`IsTotalMachine`) and a lossless isomorphism
  `toShared` / `ofShared` with `Shared.Beeping.Machines.Machine`, preserving
  configurations, `exiting`, `entering`, `singleMarked`, and row-flag counts step-for-step.
-/

namespace TMLib.Halting

open Shared.Beeping Shared.Beeping.Machines

/-- Head step direction on a two-way integer tape. -/
inductive Dir where
  | left
  | right
  deriving DecidableEq, Repr, Inhabited

/-- Move the tape head by one cell in direction `d`. -/
def Dir.apply (d : Dir) (pos : Int) : Int :=
  match d with
  | .left => pos - 1
  | .right => pos + 1

/-- Convert `Halting.Dir` to `Shared.Beeping.Machines.Move`. -/
def Dir.toMove : Dir → Move
  | .left => .left
  | .right => .right

/-- Convert `Shared.Beeping.Machines.Move` to `Halting.Dir`. -/
def Dir.ofMove : Move → Dir
  | .left => .left
  | .right => .right

@[simp] theorem Dir.ofMove_toMove (d : Dir) : Dir.ofMove d.toMove = d := by
  cases d <;> rfl

@[simp] theorem Dir.toMove_ofMove (m : Move) : (Dir.ofMove m).toMove = m := by
  cases m <;> rfl

@[simp] theorem Dir.toMove_apply (d : Dir) (pos : Int) :
    d.toMove.apply pos = d.apply pos := by
  cases d <;> rfl

@[simp] theorem Dir.ofMove_apply (m : Move) (pos : Int) :
    (Dir.ofMove m).apply pos = m.apply pos := by
  cases m <;> rfl

/-- A single binary transition action. `next = none` writes `write`, moves `dir`,
and enters the halted configuration `state = none` (Radó / Busy Beaver convention). -/
structure Trans (n : Nat) where
  write : Bool
  dir : Dir
  next : Option (Fin n)
  beep : Bool := false
  deriving DecidableEq, Repr

/-- Partial / halting two-way binary Turing machine on `n` working states `Fin n`.
An absent entry (`none` in `rows`) halts immediately in place without writing or moving. -/
structure Machine (n : Nat) where
  rows : Vector (Option (Trans n) × Option (Trans n)) n
  start : Fin n
  blank : Bool := false
  startHead : Int := 0
  deriving DecidableEq, Repr

/-- Look up the transition slot for state `q` and scanned symbol `read`. -/
def Machine.trans {n : Nat} (M : Machine n) (q : Fin n) (read : Bool) : Option (Trans n) :=
  if read then M.rows[q].2 else M.rows[q].1

/-- Construct a `Machine n` from a transition function `Fin n → Bool → Option (Trans n)`. -/
def Machine.ofFn {n : Nat} (start : Fin n) (f : Fin n → Bool → Option (Trans n))
    (blank : Bool := false) (startHead : Int := 0) : Machine n where
  rows := Vector.ofFn fun q => (f q false, f q true)
  start := start
  blank := blank
  startHead := startHead

@[simp] theorem Machine.trans_ofFn {n : Nat} (start : Fin n)
    (f : Fin n → Bool → Option (Trans n)) (blank : Bool) (startHead : Int)
    (q : Fin n) (read : Bool) :
    (Machine.ofFn start f blank startHead).trans q read = f q read := by
  cases read <;> simp [Machine.ofFn, Machine.trans]

/-- Instantaneous configuration of a halting machine. `state = none` is halted. -/
structure Config (n : Nat) where
  state : Option (Fin n)
  head : Int
  tape : Int → Bool

/-- Update the cell currently under the tape head. -/
def Config.write {n : Nat} (c : Config n) (symbol : Bool) : Int → Bool :=
  fun pos => if pos = c.head then symbol else c.tape pos

@[simp] theorem Config.write_head {n : Nat} (c : Config n) (b : Bool) :
    c.write b c.head = b := by simp [Config.write]

theorem Config.write_other {n : Nat} (c : Config n) (b : Bool) (p : Int)
    (hp : p ≠ c.head) : c.write b p = c.tape p := by simp [Config.write, hp]

/-- Blank-tape initial configuration at `start` and `startHead`. -/
def initConfig {n : Nat} (M : Machine n) : Config n :=
  ⟨some M.start, M.startHead, fun _ => M.blank⟩

/-- Single transition step. Halted configurations (`state = none`) are fixed points;
an undefined transition (`M.trans q sym = none`) transitions `state` to `none` in place. -/
def step {n : Nat} (M : Machine n) (c : Config n) : Config n :=
  match c.state with
  | none => c
  | some q =>
    match M.trans q (c.tape c.head) with
    | none => { c with state := none }
    | some tr => ⟨tr.next, tr.dir.apply c.head, c.write tr.write⟩

/-- Execute `k` steps starting from an arbitrary configuration `c`. -/
def advance {n : Nat} (M : Machine n) (c : Config n) : Nat → Config n
  | 0 => c
  | k + 1 => step M (advance M c k)

/-- Configuration after `t` transitions from `initConfig M`. -/
def run {n : Nat} (M : Machine n) : Nat → Config n
  | 0 => initConfig M
  | t + 1 => step M (run M t)

abbrev Machine.initConfig {n : Nat} (M : Machine n) : Config n := Halting.initConfig M
abbrev Machine.step {n : Nat} (M : Machine n) (c : Config n) : Config n := Halting.step M c
abbrev Machine.run {n : Nat} (M : Machine n) (t : Nat) : Config n := Halting.run M t

@[simp] theorem run_zero {n : Nat} (M : Machine n) : run M 0 = initConfig M := rfl
@[simp] theorem run_succ {n : Nat} (M : Machine n) (t : Nat) :
    run M (t + 1) = step M (run M t) := rfl

theorem run_eq_advance {n : Nat} (M : Machine n) (t : Nat) :
    run M t = advance M (initConfig M) t := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, advance, ih]

theorem advance_add {n : Nat} (M : Machine n) (c : Config n) (t k : Nat) :
    advance M c (t + k) = advance M (advance M c t) k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [advance, ih]

theorem run_add {n : Nat} (M : Machine n) (t k : Nat) :
    run M (t + k) = advance M (run M t) k := by
  rw [run_eq_advance, run_eq_advance, advance_add]

/-- `M` halts from the blank tape if its state eventually becomes `none`. -/
def Halts {n : Nat} (M : Machine n) : Prop :=
  ∃ t, (run M t).state = none

/-- `M` runs forever without entering `state = none`. -/
def Nonhalting {n : Nat} (M : Machine n) : Prop :=
  ∀ t, (run M t).state ≠ none

abbrev Machine.Halts {n : Nat} (M : Machine n) : Prop := Halting.Halts M
abbrev Machine.Nonhalting {n : Nat} (M : Machine n) : Prop := Halting.Nonhalting M

@[simp] theorem step_of_state_none {n : Nat} (M : Machine n) (c : Config n)
    (h : c.state = none) : step M c = c := by
  rcases c with ⟨state, head, tape⟩
  cases h
  rfl

theorem run_eq_of_halted {n : Nat} (M : Machine n) {t u : Nat}
    (h : (run M t).state = none) (htu : t ≤ u) : run M u = run M t := by
  induction htu with
  | refl => rfl
  | @step k _ ih =>
    rw [run_succ, ih, step_of_state_none M _ h]

theorem halted_mono {n : Nat} (M : Machine n) {t u : Nat}
    (h : (run M t).state = none) (htu : t ≤ u) : (run M u).state = none := by
  rw [run_eq_of_halted M h htu, h]

theorem not_halts_iff_nonhalting {n : Nat} (M : Machine n) :
    ¬ Halts M ↔ Nonhalting M := by
  unfold Halts Nonhalting
  constructor
  · intro h t hs
    exact h ⟨t, hs⟩
  · rintro h ⟨t, hs⟩
    exact h t hs

theorem halts_iff_not_nonhalting {n : Nat} (M : Machine n) :
    Halts M ↔ ¬ Nonhalting M := by
  constructor
  · rintro ⟨t, ht⟩ hnh
    exact hnh t ht
  · intro h
    apply Classical.byContradiction
    intro hnh
    exact h ((not_halts_iff_nonhalting M).1 hnh)

/-- Finite tape support invariant on the blank-start run of any halting machine. -/
theorem run_finite_support {n : Nat} (M : Machine n) (t : Nat) :
    ∃ touched : List Int, ∀ pos, pos ∉ touched → (run M t).tape pos = M.blank := by
  induction t with
  | zero => exact ⟨[], fun _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨touched, ht⟩ := ih
    refine ⟨(run M t).head :: touched, ?_⟩
    intro pos hn
    have hne : pos ≠ (run M t).head := fun heq => hn (by simp [heq])
    have hnot : pos ∉ touched := fun hm => hn (by simp [hm])
    rw [run_succ]
    rcases hc : run M t with ⟨state, head, tape⟩
    have hne' : pos ≠ head := by simpa [hc] using hne
    have ht' : tape pos = M.blank := by simpa [hc] using ht pos hnot
    cases state with
    | none => exact ht'
    | some q =>
      dsimp [step]
      cases M.trans q (tape head) with
      | none => exact ht'
      | some tr => simp [Config.write, hne', ht']

/-! ### Beeping Observers and Cumulative Counts -/

/-- State-exit beep at step `t`: configuration `t` occupies active state `B`. -/
def BeepAt {n : Nat} (M : Machine n) (B : Fin n) (t : Nat) : Prop :=
  (run M t).state = some B

abbrev ExitingBeepAt {n : Nat} (M : Machine n) (B : Fin n) (t : Nat) : Prop :=
  BeepAt M B t

/-- State-entry beep at step `t`: transition `t` lands in active state `B`. -/
def EnteringBeepAt {n : Nat} (M : Machine n) (B : Fin n) (t : Nat) : Prop :=
  (run M (t + 1)).state = some B

/-- Single-marked transition beep at step `t`: configuration `t` is in state `B`
scanning `symbol`. -/
def MarkedBeepAt {n : Nat} (M : Machine n) (B : Fin n) (symbol : Bool) (t : Nat) : Prop :=
  (run M t).state = some B ∧ (run M t).tape (run M t).head = symbol

/-- Computable boolean flag of the transition taken out of configuration `c`. -/
def rowBeepBool {n : Nat} (M : Machine n) (c : Config n) : Bool :=
  match c.state with
  | none => false
  | some q =>
    match M.trans q (c.tape c.head) with
    | none => false
    | some tr => tr.beep

/-- Transition-flag beep at step `t`: the active transition slot taken at step `t`
carries `beep = true`. -/
def RowBeepAt {n : Nat} (M : Machine n) (t : Nat) : Prop :=
  rowBeepBool M (run M t) = true

instance {n : Nat} (M : Machine n) (B : Fin n) (t : Nat) : Decidable (BeepAt M B t) :=
  inferInstanceAs (Decidable ((run M t).state = some B))

instance {n : Nat} (M : Machine n) (B : Fin n) (t : Nat) : Decidable (EnteringBeepAt M B t) :=
  inferInstanceAs (Decidable ((run M (t + 1)).state = some B))

instance {n : Nat} (M : Machine n) (B : Fin n) (symbol : Bool) (t : Nat) :
    Decidable (MarkedBeepAt M B symbol t) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance {n : Nat} (M : Machine n) (t : Nat) : Decidable (RowBeepAt M t) :=
  inferInstanceAs (Decidable (rowBeepBool M (run M t) = true))

/-- Cumulative number of state-exit beeps in `[0, t)`. -/
def beepCount {n : Nat} (M : Machine n) (B : Fin n) : Nat → Nat
  | 0 => 0
  | t + 1 => beepCount M B t + if decide (BeepAt M B t) then 1 else 0

/-- Cumulative number of state-entry beeps in `[0, t)`. -/
def enteringBeepCount {n : Nat} (M : Machine n) (B : Fin n) : Nat → Nat
  | 0 => 0
  | t + 1 => enteringBeepCount M B t + if decide (EnteringBeepAt M B t) then 1 else 0

/-- Cumulative number of single-marked `(B, symbol)` beeps in `[0, t)`. -/
def markedBeepCount {n : Nat} (M : Machine n) (B : Fin n) (symbol : Bool) : Nat → Nat
  | 0 => 0
  | t + 1 => markedBeepCount M B symbol t + if decide (MarkedBeepAt M B symbol t) then 1 else 0

/-- Cumulative number of row-flag beeps in `[0, t)`. -/
def rowBeepCount {n : Nat} (M : Machine n) : Nat → Nat
  | 0 => 0
  | t + 1 => rowBeepCount M t + if rowBeepBool M (run M t) then 1 else 0

abbrev Machine.BeepAt {n : Nat} (M : Machine n) := Halting.BeepAt M
abbrev Machine.EnteringBeepAt {n : Nat} (M : Machine n) := Halting.EnteringBeepAt M
abbrev Machine.MarkedBeepAt {n : Nat} (M : Machine n) := Halting.MarkedBeepAt M
abbrev Machine.RowBeepAt {n : Nat} (M : Machine n) := Halting.RowBeepAt M
abbrev Machine.beepCount {n : Nat} (M : Machine n) := Halting.beepCount M
abbrev Machine.enteringBeepCount {n : Nat} (M : Machine n) := Halting.enteringBeepCount M
abbrev Machine.markedBeepCount {n : Nat} (M : Machine n) := Halting.markedBeepCount M
abbrev Machine.rowBeepCount {n : Nat} (M : Machine n) := Halting.rowBeepCount M

/-- Any halting machine is eventually silent under `BeepAt` (hence cannot quasihalt /
beep infinitely often). -/
theorem silent_of_halted {n : Nat} {M : Machine n} (B : Fin n) {T t : Nat}
    (hT : (run M T).state = none) (ht : T ≤ t) : ¬ BeepAt M B t := by
  unfold BeepAt
  rw [halted_mono M hT ht]
  simp

theorem silent_entering_of_halted {n : Nat} {M : Machine n} (B : Fin n) {T t : Nat}
    (hT : (run M T).state = none) (ht : T ≤ t) : ¬ EnteringBeepAt M B t := by
  unfold EnteringBeepAt
  rw [halted_mono M hT (by omega)]
  simp

theorem silent_marked_of_halted {n : Nat} {M : Machine n} (B : Fin n) (sym : Bool) {T t : Nat}
    (hT : (run M T).state = none) (ht : T ≤ t) : ¬ MarkedBeepAt M B sym t := by
  rintro ⟨hb, _⟩
  exact silent_of_halted B hT ht hb

/-! ### Decidable Totality and Lossless Bridge to `Shared.Beeping.Machines.Machine` -/

/-- A transition slot is total when it is defined and targets a working state `some q'`. -/
def IsTotalSlot {n : Nat} (slot : Option (Trans n)) : Prop :=
  ∃ tr q', slot = some tr ∧ tr.next = some q'

instance {n : Nat} (slot : Option (Trans n)) : Decidable (IsTotalSlot slot) := by
  cases slot with
  | none =>
    exact isFalse (by rintro ⟨_, _, h, _⟩; cases h)
  | some tr =>
    cases hnext : tr.next with
    | none =>
      refine isFalse ?_
      rintro ⟨tr', q', h₁, h₂⟩
      cases h₁
      rw [hnext] at h₂
      cases h₂
    | some q' =>
      exact isTrue ⟨tr, q', rfl, hnext⟩

private def decideAllFin : (n : Nat) → (P : Fin n → Prop) → [∀ q, Decidable (P q)] →
    Decidable (∀ q : Fin n, P q)
  | 0, _, _ => isTrue (fun q => Fin.elim0 q)
  | n + 1, P, _ =>
    match (inferInstance : Decidable (P ⟨0, Nat.zero_lt_succ n⟩)) with
    | isFalse h0 =>
      isFalse (fun h => h0 (h ⟨0, Nat.zero_lt_succ n⟩))
    | isTrue h0 =>
      let P' : Fin n → Prop := fun q => P ⟨q.1 + 1, Nat.succ_lt_succ q.2⟩
      haveI : ∀ q, Decidable (P' q) := fun q => inferInstanceAs (Decidable (P _))
      match decideAllFin n P' with
      | isTrue hrest =>
        isTrue fun ⟨k, hk⟩ => by
          cases k with
          | zero => exact h0
          | succ k' => exact hrest ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      | isFalse hnot =>
        isFalse fun hall => hnot (fun q => hall ⟨q.1 + 1, Nat.succ_lt_succ q.2⟩)

/-- A halting machine is total when every `(q, read)` transition is present and targets
a working state `Fin n` (no `---` slots and no `H`/`Z` halting transitions). -/
def IsTotalMachine {n : Nat} (M : Machine n) : Prop :=
  ∀ (q : Fin n) (read : Bool), IsTotalSlot (M.trans q read)

instance {n : Nat} (M : Machine n) : Decidable (IsTotalMachine M) := by
  unfold IsTotalMachine
  haveI : ∀ q : Fin n, Decidable (∀ read : Bool, IsTotalSlot (M.trans q read)) := fun q =>
    match inferInstanceAs (Decidable (IsTotalSlot (M.trans q false))),
          inferInstanceAs (Decidable (IsTotalSlot (M.trans q true))) with
    | isTrue hf, isTrue ht => isTrue fun b => by cases b; exact hf; exact ht
    | isFalse hf, _ => isFalse fun h => hf (h false)
    | _, isFalse ht => isFalse fun h => ht (h true)
  exact decideAllFin n (fun q => ∀ read : Bool, IsTotalSlot (M.trans q read))

/-- Extract the total `Shared.Beeping.Machines.Row` from a verified total slot. -/
def slotToRow {n : Nat} (slot : Option (Trans n)) (h : IsTotalSlot slot) : Row n :=
  match slot, h with
  | some tr, hslot =>
    match hnext : tr.next with
    | some q' => ⟨tr.write, tr.dir.toMove, q', tr.beep⟩
    | none => False.elim (by
        rcases hslot with ⟨tr', q', h₁, h₂⟩
        cases h₁
        rw [hnext] at h₂
        cases h₂)
  | none, hslot => False.elim (by rcases hslot with ⟨_, _, h₁, _⟩; cases h₁)

/-- Convert a `Shared.Beeping.Machines.Row` into a total `Halting.Trans`. -/
def rowToSlot {n : Nat} (r : Row n) : Option (Trans n) :=
  some ⟨r.write, Dir.ofMove r.move, some r.next, r.beep⟩

@[simp] theorem slotToRow_some {n : Nat} {slot : Option (Trans n)} (h : IsTotalSlot slot)
    {w : Bool} {d : Dir} {q' : Fin n} {b : Bool}
    (heq : slot = some ⟨w, d, some q', b⟩) :
    slotToRow slot h = ⟨w, d.toMove, q', b⟩ := by
  subst heq
  rfl

@[simp] theorem slotToRow_rowToSlot {n : Nat} (r : Row n)
    (h : IsTotalSlot (rowToSlot r)) : slotToRow (rowToSlot r) h = r := by
  rcases r with ⟨w, m, q', b⟩
  simp [rowToSlot, slotToRow]

theorem rowToSlot_slotToRow {n : Nat} (slot : Option (Trans n)) (h : IsTotalSlot slot) :
    rowToSlot (slotToRow slot h) = slot := by
  rcases h with ⟨tr, q', rfl, hnext⟩
  rcases tr with ⟨w, d, nxt, b⟩
  dsimp at hnext
  subst hnext
  simp [slotToRow, rowToSlot]

/-- Convert a total `Halting.Machine` into a `Shared.Beeping.Machines.Machine`. -/
def toShared {n : Nat} (M : Machine n) (h : IsTotalMachine M) :
    Shared.Beeping.Machines.Machine n where
  table := ⟨Vector.ofFn fun q =>
    (slotToRow (M.trans q false) (h q false),
     slotToRow (M.trans q true) (h q true))⟩
  start := M.start
  blank := M.blank
  startHead := M.startHead

abbrev Machine.toShared {n : Nat} (M : Machine n) (h : IsTotalMachine M) :=
  Halting.toShared M h

/-- Embed any `Shared.Beeping.Machines.Machine` into `Halting.Machine`. -/
def ofShared {n : Nat} (S : Shared.Beeping.Machines.Machine n) : Machine n where
  rows := Vector.ofFn fun q =>
    (rowToSlot (S.table.row q false), rowToSlot (S.table.row q true))
  start := S.start
  blank := S.blank
  startHead := S.startHead

theorem isTotal_ofShared {n : Nat} (S : Shared.Beeping.Machines.Machine n) :
    IsTotalMachine (ofShared S) := by
  intro q read
  cases read <;> simp [ofShared, Machine.trans, rowToSlot, IsTotalSlot]

@[simp] theorem toShared_ofShared {n : Nat} (S : Shared.Beeping.Machines.Machine n) :
    toShared (ofShared S) (isTotal_ofShared S) = S := by
  rcases S with ⟨⟨rows⟩, start, blank, startHead⟩
  dsimp [toShared, ofShared]
  congr 1
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  apply Prod.ext
  · simp [Machine.trans, Table.row]
  · simp [Machine.trans, Table.row]

@[simp] theorem ofShared_toShared {n : Nat} (M : Machine n) (h : IsTotalMachine M) :
    ofShared (toShared M h) = M := by
  rcases M with ⟨rows, start, blank, startHead⟩
  dsimp [ofShared, toShared]
  congr 1
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  apply Prod.ext
  · simpa [Table.row, toShared, Machine.trans] using
      rowToSlot_slotToRow rows[i].1 (h ⟨i, hi⟩ false)
  · simpa [Table.row, toShared, Machine.trans] using
      rowToSlot_slotToRow rows[i].2 (h ⟨i, hi⟩ true)

theorem toShared_row_eq {n : Nat} (M : Machine n) (h : IsTotalMachine M)
    (q : Fin n) (read : Bool) :
    (toShared M h).table.row q read = slotToRow (M.trans q read) (h q read) := by
  cases read <;> simp [toShared, Table.row]

/-- Embed a `Shared.Beeping.Machines.Config` as a non-halted `Halting.Config`. -/
def Config.ofShared {n : Nat} (c : Shared.Beeping.Machines.Config n) : Config n :=
  ⟨some c.state, c.head, c.tape⟩

theorem step_eq_toShared {n : Nat} (M : Machine n) (h : IsTotalMachine M)
    (c : Shared.Beeping.Machines.Config n) :
    step M (Config.ofShared c) = Config.ofShared ((toShared M h).step c).1 := by
  have htot := h c.state (c.tape c.head)
  rcases htot with ⟨tr, q', htr, hnext⟩
  rcases tr with ⟨w, d, nxt, b⟩
  dsimp at hnext
  subst hnext
  have hrow : (toShared M h).table.row c.state (c.tape c.head) = ⟨w, d.toMove, q', b⟩ := by
    rw [toShared_row_eq]
    exact slotToRow_some _ htr
  simp only [step, Config.ofShared, htr, Shared.Beeping.Machines.Machine.step, hrow,
    Dir.toMove_apply]
  rfl

/-- Exact step-for-step configuration correspondence between `M` and `toShared M h`. -/
theorem run_eq_toShared {n : Nat} (M : Machine n) (h : IsTotalMachine M) (t : Nat) :
    run M t = Config.ofShared ((toShared M h).system.run t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_succ, ih, EventSystem.run_succ, step_eq_toShared M h]
    rfl

theorem IsTotalMachine.nonhalting {n : Nat} {M : Machine n} (h : IsTotalMachine M) :
    Nonhalting M := by
  intro t
  rw [run_eq_toShared M h t]
  simp [Config.ofShared]

/-! ### Exact Observer Bridges (`exiting`, `entering`, `singleMarked`, and `row`) -/

theorem beepAt_iff_toShared_exiting {n : Nat} (M : Machine n) (h : IsTotalMachine M)
    (B : Fin n) (t : Nat) :
    BeepAt M B t ↔ ((toShared M h).exiting B).system.BeepAt t := by
  rw [BeepAt, run_eq_toShared M h t, Shared.Beeping.Machines.Machine.exiting_beep_iff]
  simp [Config.ofShared]

theorem enteringBeepAt_iff_toShared_entering {n : Nat} (M : Machine n) (h : IsTotalMachine M)
    (B : Fin n) (t : Nat) :
    EnteringBeepAt M B t ↔ ((toShared M h).entering B).system.BeepAt t := by
  rw [EnteringBeepAt, run_eq_toShared M h (t + 1),
      Shared.Beeping.Machines.Machine.entering_beep_iff]
  simp [Config.ofShared]

theorem markedBeepAt_iff_toShared_singleMarked {n : Nat} (M : Machine n) (h : IsTotalMachine M)
    (B : Fin n) (symbol : Bool) (t : Nat) :
    MarkedBeepAt M B symbol t ↔ ((toShared M h).singleMarked B symbol).system.BeepAt t := by
  rw [MarkedBeepAt, run_eq_toShared M h t,
      Shared.Beeping.Machines.Machine.singleMarked_beep_iff]
  simp [Config.ofShared]

theorem rowBeepBool_eq_toShared {n : Nat} (M : Machine n) (h : IsTotalMachine M) (t : Nat) :
    rowBeepBool M (run M t) =
      ((toShared M h).system.step ((toShared M h).system.run t)).2 := by
  rw [run_eq_toShared M h t]
  let c := (toShared M h).system.run t
  change rowBeepBool M (Config.ofShared c) = ((toShared M h).step c).2
  dsimp [rowBeepBool, Config.ofShared, Shared.Beeping.Machines.Machine.step]
  have htot := h c.state (c.tape c.head)
  rcases htot with ⟨tr, q', htr, hnext⟩
  rcases tr with ⟨w, d, nxt, b⟩
  dsimp at hnext
  subst hnext
  rw [htr, toShared_row_eq, slotToRow_some _ htr]

theorem rowBeepAt_iff_toShared {n : Nat} (M : Machine n) (h : IsTotalMachine M) (t : Nat) :
    RowBeepAt M t ↔ (toShared M h).system.BeepAt t := by
  unfold RowBeepAt EventSystem.BeepAt
  rw [rowBeepBool_eq_toShared M h t]

private theorem decide_eq_bool_of_iff {P : Prop} [Decidable P] {b : Bool}
    (h : P ↔ b = true) : decide P = b := by
  cases b
  · simp only [Bool.false_eq_true, iff_false] at h
    exact decide_eq_false h
  · simp only [iff_true] at h
    exact decide_eq_true h

theorem beepCount_eq_toShared_exiting {n : Nat} (M : Machine n) (h : IsTotalMachine M)
    (B : Fin n) (t : Nat) :
    beepCount M B t = ((toShared M h).exiting B).system.beepCount t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [beepCount, EventSystem.beepCount_succ, ih]
    have hiff : BeepAt M B t ↔
        (((toShared M h).exiting B).system.step (((toShared M h).exiting B).system.run t)).2 = true :=
      beepAt_iff_toShared_exiting M h B t
    rw [decide_eq_bool_of_iff hiff]

theorem enteringBeepCount_eq_toShared_entering {n : Nat} (M : Machine n) (h : IsTotalMachine M)
    (B : Fin n) (t : Nat) :
    enteringBeepCount M B t = ((toShared M h).entering B).system.beepCount t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [enteringBeepCount, EventSystem.beepCount_succ, ih]
    have hiff : EnteringBeepAt M B t ↔
        (((toShared M h).entering B).system.step (((toShared M h).entering B).system.run t)).2 = true :=
      enteringBeepAt_iff_toShared_entering M h B t
    rw [decide_eq_bool_of_iff hiff]

theorem markedBeepCount_eq_toShared_singleMarked {n : Nat} (M : Machine n) (h : IsTotalMachine M)
    (B : Fin n) (symbol : Bool) (t : Nat) :
    markedBeepCount M B symbol t =
      ((toShared M h).singleMarked B symbol).system.beepCount t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [markedBeepCount, EventSystem.beepCount_succ, ih]
    have hiff : MarkedBeepAt M B symbol t ↔
        (((toShared M h).singleMarked B symbol).system.step
          (((toShared M h).singleMarked B symbol).system.run t)).2 = true :=
      markedBeepAt_iff_toShared_singleMarked M h B symbol t
    rw [decide_eq_bool_of_iff hiff]

theorem rowBeepCount_eq_toShared {n : Nat} (M : Machine n) (h : IsTotalMachine M) (t : Nat) :
    rowBeepCount M t = (toShared M h).system.beepCount t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [rowBeepCount, EventSystem.beepCount_succ, ih, rowBeepBool_eq_toShared M h t]

@[simp] theorem beepAt_ofShared_iff {n : Nat} (S : Shared.Beeping.Machines.Machine n)
    (B : Fin n) (t : Nat) :
    BeepAt (ofShared S) B t ↔ (S.exiting B).system.BeepAt t := by
  rw [beepAt_iff_toShared_exiting (ofShared S) (isTotal_ofShared S) B t, toShared_ofShared]

@[simp] theorem enteringBeepAt_ofShared_iff {n : Nat} (S : Shared.Beeping.Machines.Machine n)
    (B : Fin n) (t : Nat) :
    EnteringBeepAt (ofShared S) B t ↔ (S.entering B).system.BeepAt t := by
  rw [enteringBeepAt_iff_toShared_entering (ofShared S) (isTotal_ofShared S) B t, toShared_ofShared]

@[simp] theorem markedBeepAt_ofShared_iff {n : Nat} (S : Shared.Beeping.Machines.Machine n)
    (B : Fin n) (symbol : Bool) (t : Nat) :
    MarkedBeepAt (ofShared S) B symbol t ↔ (S.singleMarked B symbol).system.BeepAt t := by
  rw [markedBeepAt_iff_toShared_singleMarked (ofShared S) (isTotal_ofShared S) B symbol t,
      toShared_ofShared]

end TMLib.Halting

import Std

/-! Additive, finite-alphabet one-head machines. No legacy type is redefined. -/
namespace TMLib.Generic

structure Geometry (Cell Move : Type) where
  move : Move → Cell → Cell

namespace Geometry

inductive LR where
  | left | right
  deriving DecidableEq, Repr

def line : Geometry Int LR := ⟨fun d x =>
  match d with | .left => x - 1 | .right => x + 1⟩

/-- Product of two independent coordinate motions. Each instruction moves
along exactly one factor, even when a wrapped coordinate has size one. -/
def product (g : Geometry A M) (h : Geometry B N) :
    Geometry (A × B) (Sum M N) := ⟨fun
  | .inl d, (a,b) => (g.move d a,b)
  | .inr d, (a,b) => (a,h.move d b)⟩

abbrev plane : Geometry (Int × Int) (Sum LR LR) := product line line

private def wrapIndex (width : Nat) (positive : 0 < width) (i : Int) : Fin width := by
  have p : 0 < (width : Int) := by exact_mod_cast positive
  have h0 : 0 ≤ i % (width : Int) := Int.emod_nonneg _ (Int.ne_of_gt p)
  have h1 : i % (width : Int) < (width : Int) := Int.emod_lt_of_pos _ p
  exact ⟨(i % (width : Int)).toNat, (Int.toNat_lt h0).2 h1⟩

def wrappedAxis (width : Nat) (positive : 0 < width) : Geometry (Fin width) LR :=
  ⟨fun d x => wrapIndex width positive (line.move d (x.val : Int))⟩

/-- The supported cylindrical specialization retains the entire integer axis. -/
def cylinder (width : Nat) (positive : 0 < width) :
    Geometry (Int × Fin width) (Sum LR LR) :=
  product line (wrappedAxis width positive)

end Geometry

structure Arm (n inks : Nat) (Move : Type) where
  write : Fin inks
  move : Move
  next : Option (Fin n)
  marked : Bool := false
  deriving Repr

structure Machine (n inks : Nat) (Cell Move : Type) where
  geometry : Geometry Cell Move
  transition : Fin n → Fin inks → Option (Arm n inks Move)
  start : Fin n
  blank : Fin inks
  startHead : Cell

inductive StopReason where
  | undefinedArm
  | explicitHalt
  deriving DecidableEq, Repr

inductive Tick where
  | inactive
  | missing
  | executed (marked halting : Bool)
  deriving DecidableEq, Repr

def Tick.beep : Tick → Bool
  | .executed mark _ => mark
  | _ => false

def Tick.didMove : Tick → Bool
  | .executed .. => true
  | _ => false

def Tick.stop : Tick → Option StopReason
  | .missing => some .undefinedArm
  | .executed _ true => some .explicitHalt
  | _ => none

structure Config (n inks : Nat) (Cell : Type) where
  state : Option (Fin n)
  head : Cell
  tape : Cell → Fin inks

def Config.write [DecidableEq Cell] (c : Config n inks Cell) (a : Fin inks) :
    Cell → Fin inks :=
  fun x => if x = c.head then a else c.tape x

namespace Machine

variable (M : Machine n inks Cell Move)

def initial : Config n inks Cell :=
  ⟨some M.start, M.startHead, fun _ => M.blank⟩

/-- Totalized step for proofs: a hole stops in place, performing no action;
a defined halt writes and moves, and may still beep on that transition. -/
def step [DecidableEq Cell] (c : Config n inks Cell) : Config n inks Cell × Tick :=
  match c.state with
  | none => (c,.inactive)
  | some q =>
    match M.transition q (c.tape c.head) with
    | none => ({c with state := none},.missing)
    | some a => (⟨a.next, M.geometry.move a.move c.head, c.write a.write⟩,
                 .executed a.marked a.next.isNone)

def advance [DecidableEq Cell] (M : Machine n inks Cell Move) :
    Nat → Config n inks Cell → Config n inks Cell
  | 0, c => c
  | k+1, c => advance M k (M.step c).1

theorem advance_succ_end [DecidableEq Cell] (k : Nat) (c : Config n inks Cell) :
    M.advance (k+1) c = (M.step (M.advance k c)).1 := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih => exact ih (M.step c).1

def run [DecidableEq Cell] (k : Nat) : Config n inks Cell := M.advance k M.initial

theorem beeps_iff_defined_mark [DecidableEq Cell] (c : Config n inks Cell) :
    (M.step c).2.beep = true ↔
      ∃ q a, c.state = some q ∧ M.transition q (c.tape c.head) = some a ∧ a.marked = true := by
  cases hs : c.state with
  | none => simp [step, hs, Tick.beep]
  | some q =>
    cases ht : M.transition q (c.tape c.head) with
    | none => simp [step, hs, ht, Tick.beep]
    | some a => simp [step, hs, ht, Tick.beep]

end Machine

/-- Executable representation. Only nonblank writes are stored. -/
structure SparseConfig (n inks : Nat) (Cell : Type) [BEq Cell] [Hashable Cell] where
  state : Option (Fin n)
  head : Cell
  tape : Std.HashMap Cell (Fin inks)

namespace SparseConfig

variable [BEq Cell] [Hashable Cell]

def read (c : SparseConfig n inks Cell) (blank : Fin inks) (x : Cell) : Fin inks :=
  (c.tape[x]?).getD blank

def write (c : SparseConfig n inks Cell) (blank a : Fin inks) :
    Std.HashMap Cell (Fin inks) :=
  if a = blank then c.tape.erase c.head else c.tape.insert c.head a

def project (blank : Fin inks) (c : SparseConfig n inks Cell) : Config n inks Cell :=
  ⟨c.state,c.head,c.read blank⟩

@[simp] theorem read_write [LawfulBEq Cell] [LawfulHashable Cell] [DecidableEq Cell]
    (c : SparseConfig n inks Cell) (blank a : Fin inks) (x : Cell) :
    ((c.write blank a)[x]?).getD blank = (project blank c).write a x := by
  by_cases hb : a = blank
  · subst a
    by_cases hx : x = c.head
    · subst x
      simp [write, project, Config.write]
    · have hn : c.head ≠ x := Ne.symm hx
      simp [write, project, Config.write, read, hx, hn, Std.HashMap.getElem?_erase]
  · by_cases hx : x = c.head
    · subst x
      simp [write, project, Config.write, hb]
    · have hn : c.head ≠ x := Ne.symm hx
      simp [write, project, Config.write, read, hb, hx, hn, Std.HashMap.getElem?_insert]

end SparseConfig

namespace Machine

variable [BEq Cell] [Hashable Cell] (M : Machine n inks Cell Move)

def sparseInitial : SparseConfig n inks Cell := ⟨some M.start,M.startHead,∅⟩

def sparseStep (c : SparseConfig n inks Cell) : SparseConfig n inks Cell × Tick :=
  match c.state with
  | none => (c,.inactive)
  | some q =>
    match M.transition q (c.read M.blank c.head) with
    | none => ({c with state := none},.missing)
    | some a => (⟨a.next, M.geometry.move a.move c.head,c.write M.blank a.write⟩,
                 .executed a.marked a.next.isNone)

@[simp] theorem sparseInitial_project : M.sparseInitial.project M.blank = M.initial := by
  simp only [sparseInitial, initial, SparseConfig.project]
  congr
  funext x
  change ((∅ : Std.HashMap Cell (Fin inks))[x]?).getD M.blank = M.blank
  simp

theorem sparseStep_exact [LawfulBEq Cell] [LawfulHashable Cell] [DecidableEq Cell]
    (c : SparseConfig n inks Cell) :
    let r := M.sparseStep c
    (r.1.project M.blank,r.2) = M.step (c.project M.blank) := by
  cases hs : c.state with
  | none => simp [sparseStep, step, SparseConfig.project, hs]
  | some q =>
    cases ht : M.transition q (c.read M.blank c.head) with
    | none =>
      have ht' : M.transition q (c.tape[c.head]?.getD M.blank) = none := ht
      simp [sparseStep, step, SparseConfig.project, SparseConfig.read, hs, ht']
      rfl
    | some a =>
      have hw : (fun x => ((c.write M.blank a.write)[x]?).getD M.blank) =
          (c.project M.blank).write a.write := by
        funext x
        exact SparseConfig.read_write c M.blank a.write x
      have ht' : M.transition q (c.tape[c.head]?.getD M.blank) = some a := ht
      simp [sparseStep, step, SparseConfig.project, SparseConfig.read, hs, ht']
      exact hw

def sparseAdvance (M : Machine n inks Cell Move) :
    Nat → SparseConfig n inks Cell → SparseConfig n inks Cell
  | 0, c => c
  | k+1, c => sparseAdvance M k (M.sparseStep c).1

theorem sparseAdvance_exact [LawfulBEq Cell] [LawfulHashable Cell] [DecidableEq Cell]
    (k : Nat) (c : SparseConfig n inks Cell) :
    (M.sparseAdvance k c).project M.blank = M.advance k (c.project M.blank) := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    change (M.sparseAdvance k (M.sparseStep c).1).project M.blank =
      M.advance k (M.step (c.project M.blank)).1
    rw [ih]
    have he := congrArg Prod.fst (M.sparseStep_exact c)
    exact congrArg (M.advance k) he

structure Report (n inks : Nat) (Cell : Type) [BEq Cell] [Hashable Cell] where
  config : SparseConfig n inks Cell
  clock : Nat
  moved : Nat
  firstStop : Option (Nat × StopReason)
  eventsRev : List Nat

/-- Clock and event times are pre-transition; semantic ticks continue after
a stop, whereas `moved` counts only defined physical actions. -/
def observeStep (r : Report n inks Cell) : Report n inks Cell :=
  let (c,tick) := M.sparseStep r.config
  ⟨c, r.clock+1, r.moved + tick.didMove.toNat,
   r.firstStop.orElse (fun () => tick.stop.map fun s => (r.clock,s)),
   if tick.beep then r.clock :: r.eventsRev else r.eventsRev⟩

def observeAdvance (M : Machine n inks Cell Move) :
    Nat → Report n inks Cell → Report n inks Cell
  | 0, r => r
  | k+1, r => observeAdvance M k (M.observeStep r)

def execute (fuel : Nat) : Report n inks Cell :=
  M.observeAdvance fuel ⟨M.sparseInitial,0,0,none,[]⟩

theorem observeAdvance_config (k : Nat) (r : Report n inks Cell) :
    (M.observeAdvance k r).config = M.sparseAdvance k r.config := by
  induction k generalizing r with
  | zero => rfl
  | succ k ih => rw [observeAdvance, ih]; rfl

theorem execute_exact [LawfulBEq Cell] [LawfulHashable Cell] [DecidableEq Cell] (fuel : Nat) :
    (M.execute fuel).config.project M.blank = M.run fuel := by
  rw [execute, observeAdvance_config, sparseAdvance_exact, sparseInitial_project]
  rfl

theorem observeStep_events [LawfulBEq Cell] [LawfulHashable Cell] [DecidableEq Cell]
    (r : Report n inks Cell) :
    (M.observeStep r).eventsRev =
      if (M.step (r.config.project M.blank)).2.beep then r.clock :: r.eventsRev else r.eventsRev := by
  have h := congrArg Prod.snd (M.sparseStep_exact r.config)
  change (M.sparseStep r.config).2 = (M.step (r.config.project M.blank)).2 at h
  simp [observeStep, h]

end Machine
end TMLib.Generic

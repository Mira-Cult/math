import TMLib.Stream

/-! Minimal literal sparse multicolor semantics. Event IDs are Nat with
   Option for no event. Terminal moves and missing rows are different. -/
namespace TMLib.Sparse
open TMLib.Stream

inductive Direction where
  | left | right
  deriving DecidableEq, Repr

def Direction.move (d : Direction) (p : Int) : Int :=
  match d with | .left => p-1 | .right => p+1

inductive Destination where
  | work (state : Nat)
  | halt
  deriving DecidableEq, Repr

inductive Status where
  | running | halted | undefined
  deriving DecidableEq, Repr

structure Arm where
  write : Nat
  dir : Direction
  next : Destination
  pre : Option Nat
  deriving DecidableEq, Repr

structure Entry where
  state : Nat
  read : Nat
  arm : Arm
  deriving DecidableEq, Repr

abbrev Table := Nat → Nat → Option Arm

def ofEntries (rows : List Entry) : Table :=
  fun q a => (rows.find? (fun r => r.state == q && r.read == a)).map Entry.arm

/-- Raw source controls need not be dense. Distinct keys are mandatory
    when using `ofEntries` for a serialized chart. -/
def UniqueKeys (rows : List Entry) : Prop :=
  (rows.map (fun r => (r.state, r.read))).Nodup

structure Config where
  state : Nat
  head : Int
  tape : Int → Nat
  status : Status

def Config.blank (start : Nat) : Config :=
  ⟨start, 0, fun _ => 0, .running⟩

def applyArm (c : Config) (a : Arm) : Config × List Nat :=
  let (q,s) := match a.next with
    | .work q => (q, Status.running)
    | .halt => (c.state, Status.halted)
  (⟨q, a.dir.move c.head,
    fun i => if i = c.head then a.write else c.tape i, s⟩,
    a.pre.toList)

def step (table : Table) (c : Config) : Config × List Nat :=
  match c.status with
  | .running =>
    match table c.state (c.tape c.head) with
    | none => ({c with status := .undefined}, [])
    | some a => applyArm c a
  | .halted | .undefined => (c, [])

def system (table : Table) (start : Nat) : WordEventSystem Config Nat where
  initial := Config.blank start
  step := step table

def OnlyPRE0 (table : Table) : Prop :=
  ∀ q g a e, table q g = some a → a.pre = some e → e = 0

def LiveOnBlank (table : Table) (start : Nat) : Prop :=
  ∀ t, ((system table start).run t).status = .running

/-- An exactly charged sparse beeper step. Stopped stuttering belongs
    to the total observer only; it never satisfies this predicate. -/
def Paid (table : Table) (c : Config) : Prop :=
  c.status = .running ∧ (table c.state (c.tape c.head)).isSome = true

theorem step_missing (table : Table) {c : Config}
    (run : c.status = .running) (h : table c.state (c.tape c.head) = none) :
    step table c = ({c with status := .undefined}, []) := by
  simp [step, run, h]

theorem step_paid (table : Table) {c : Config} {a : Arm}
    (run : c.status = .running) (h : table c.state (c.tape c.head) = some a) :
    step table c = applyArm c a := by
  simp [step, run, h]

theorem step_stopped (table : Table) {c : Config}
    (h : c.status ≠ .running) : step table c = (c, []) := by
  cases e : c.status with
  | running => exact (h e).elim
  | halted => simp [step, e]
  | undefined => simp [step, e]

theorem finite_advance_of_stopped (table : Table) (start : Nat) {c : Config}
    (h : c.status ≠ .running) (n : Nat) : (system table start).advance c n = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (step table ((system table start).advance c n)).1 = c
    rw [ih, step_stopped table h]

theorem run_live_of_later (table : Table) (start : Nat) {m n : Nat}
    (hmn : m ≤ n) (hn : ((system table start).run n).status = .running) :
    ((system table start).run m).status = .running := by
  by_cases hm : ((system table start).run m).status = .running
  · exact hm
  · have heq : m + (n-m) = n := by omega
    rw [← heq, WordEventSystem.run_add, finite_advance_of_stopped table start hm] at hn
    exact (hm hn).elim

theorem liveOnBlank_of_cofinal (table : Table) (start : Nat)
    {b : Nat → Nat} (cover : ∀ t, ∃ i, t ≤ b i)
    (live : ∀ i, ((system table start).run (b i)).status = .running) :
    LiveOnBlank table start := by
  intro t
  obtain ⟨i, hi⟩ := cover t
  exact run_live_of_later table start hi (live i)

theorem paidOnBlank_of_liveOnBlank (table : Table) (start : Nat)
    (live : LiveOnBlank table start) :
    ∀ t, Paid table ((system table start).run t) := by
  intro t
  let c := (system table start).run t
  refine ⟨live t, ?_⟩
  cases row : table c.state (c.tape c.head) with
  | none =>
    have h := live (t+1)
    change (step table c).1.status = .running at h
    rw [step_missing table (live t) row] at h
    cases h
  | some a => rfl

theorem step_atMostOne (table : Table) (c : Config) : (step table c).2.length ≤ 1 := by
  cases e : c.status <;> simp [step,e]
  split
  next => simp
  next a he =>
    cases a.next <;> cases a.pre <;> simp [applyArm, *]

theorem step_only_pre (table : Table) (pin : OnlyPRE0 table) (c : Config) {e : Nat}
    (mem : e ∈ (step table c).2) : e = 0 := by
  cases status : c.status <;> simp [step,status] at mem
  split at mem
  next => simp at mem
  next a ha =>
    have hp : a.pre = some e := by
      cases d : a.next <;> cases p : a.pre <;>
        simp [applyArm,d,p] at mem ⊢ <;> omega
    exact pin c.state (c.tape c.head) a e ha hp

theorem prefix_only_pre (table : Table) (start : Nat) (pin : OnlyPRE0 table)
    (t : Nat) {e : Nat} (mem : e ∈ (system table start).emittedPrefix t) : e = 0 := by
  induction t with
  | zero => simp at mem
  | succ t ih =>
    rw [WordEventSystem.emittedPrefix_succ, List.mem_append] at mem
    exact mem.elim ih (step_only_pre table pin _)

def PRE0Recurs (target : WordEventSystem Config Nat) : Prop :=
  ∀ k, target.EmitsAtPosition k 0

theorem completeOutput_iff_PRE0 (table : Table) (start : Nat) (pin : OnlyPRE0 table) :
    (system table start).CompleteOutput ↔ PRE0Recurs (system table start) := by
  constructor
  · intro all k
    obtain ⟨e, pre, hp, t, suff, hs⟩ := all k
    have he : e = 0 := prefix_only_pre table start pin t (by rw [hs]; simp)
    subst e
    exact ⟨pre,hp,t,suff,hs⟩
  · intro h k
    exact ⟨0, h k⟩

structure MarkedPhysicalSimulation {S : Type} (source : WordEventSystem S Nat)
    (table : Table) (start : Nat) where
  sim : WordSegmentSimulation source (system table start)
  liveAtSeams : ∀ s c, sim.Rel s c → c.status = .running
  preOnly : OnlyPRE0 table

namespace MarkedPhysicalSimulation
variable {S : Type} {source : WordEventSystem S Nat} {table : Table} {start : Nat}

theorem exactRecurrence (p : MarkedPhysicalSimulation source table start) :
    source.CompleteOutput ↔ PRE0Recurs (system table start) :=
  p.sim.completeOutput_iff.trans (completeOutput_iff_PRE0 table start p.preOnly)

theorem sameOutput (p : MarkedPhysicalSimulation source table start) :
    SameOutput source (system table start) := p.sim.sameOutput

theorem liveOnBlank (p : MarkedPhysicalSimulation source table start) :
    LiveOnBlank table start := by
  apply liveOnBlank_of_cofinal table start (b := p.sim.boundary)
  · intro t
    obtain ⟨i, hi⟩ := p.sim.toRefinement.cofinal t
    exact ⟨i, Nat.le_of_lt hi⟩
  · intro i
    exact p.liveAtSeams _ _ (p.sim.related_boundary i)

theorem paidOnBlank (p : MarkedPhysicalSimulation source table start) :
    ∀ t, Paid table ((system table start).run t) :=
  paidOnBlank_of_liveOnBlank table start p.liveOnBlank

end MarkedPhysicalSimulation

private def canary : Table :=
  ofEntries [⟨4,0,⟨3,.left,.halt,some 0⟩⟩]

example : (system canary 4).emittedPrefix 2 = [0] := by decide
example : ((system canary 4).run 1).tape 0 = 3 := by decide
example : ((system canary 4).run 1).head = -1 := by decide
example : ((system canary 4).run 1).status = .halted := by decide
example : ((system canary 5).run 1).status = .undefined := by decide
example : (system canary 5).emittedPrefix 2 = [] := by decide

#print axioms MarkedPhysicalSimulation.exactRecurrence
#print axioms MarkedPhysicalSimulation.paidOnBlank
end TMLib.Sparse

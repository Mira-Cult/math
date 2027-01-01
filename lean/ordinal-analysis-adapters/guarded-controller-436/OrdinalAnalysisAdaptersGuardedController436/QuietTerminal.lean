import OrdinalAnalysis.Capability.Reduction
/-! The quiet, paid guarded cut-normalizer from its literal initial board
to its publication. No dialogue, residual editor or inverse translation
to the original source calculus is claimed in this scope. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.QuietTerminal
open OrdinalAnalysis Operational
/-- A quiet controller has an already-checked input and an actual
finite command state. Its publication audit is supplied separately. -/
structure QuietController where
  Job : Type
  Judgment : Type
  Certificate : Type
  Board : Job → Type
  Command : Job → Type
  goal : Job → Judgment
  audit : Judgment → Certificate → Bool
  contrary : Job → Prop
  first : (i : Job) → Board i
  head : {i : Job} → Board i → Option (Command i)
  turn : {i : Job} → (b : Board i) → (z : Command i) → head b = some z → Board i
  publish : {i : Job} → (b : Board i) → head b = none → Certificate
  publicationAudit : ∀ {i : Job} (b : Board i) (h : head b = none),
    audit (goal i) (publish b h) = true

inductive Source (C : QuietController) where
  | original (input : C.Job)
  | guarded (input : C.Job) (output : C.Certificate)

def Source.input {C : QuietController} : Source C → C.Job
  | .original i => i
  | .guarded i _ => i

inductive State (C : QuietController) where
  | active (i : C.Job) (b : C.Board i)
  | published (i : C.Job) (t : C.Certificate)

def State.input {C : QuietController} : State C → C.Job
  | .active i _ => i
  | .published i _ => i

abbrev Program (C : QuietController) := Σ i : C.Job, C.Board i

def signature (C : QuietController) : Signature :=
  ⟨Source C, C.Judgment, Program C, State C, State C, Unit, Empty, Empty⟩

variable {C : QuietController}

/-- A normal output is an independently audited cut-free certificate of
the same translated guarded sequent. The output grammar and audit are supplied by the concrete controller. -/
def normal : Source C → Source C → Prop
  | .original i, .guarded j t => C.goal i = C.goal j ∧ C.audit (C.goal j) t = true
  | _, _ => False

def inferred : Source C → Option C.Judgment
  | .original i => some (C.goal i)
  | .guarded i t => if C.audit (C.goal i) t then some (C.goal i) else none

def admitted : Source C → Prop
  | .original _ => True
  | .guarded .. => False

def contradictory : Source C → Prop
  | .original i => C.contrary i
  | .guarded .. => False

def compile (p : Source C) : Program C := ⟨p.input,C.first p.input⟩

def initial (p : Source C) : State C := .active p.input (compile p).2

/-- Exactly the next Live normalization command, or the actual
publication if the board no longer has a pending command. -/
def advance : State C → Option (State C)
  | .active i b =>
    match h : C.head b with
    | some z => some (.active i (C.turn b z h))
    | none => some (.published i (C.publish b h))
  | .published .. => none

/-- Independently described board steps with the same original selected
command and publication as Board.play. -/
inductive Step (C : QuietController) : State C → State C → Prop where
  | turn {i : C.Job} (b : C.Board i) (z : C.Command i) (h : C.head b = some z) :
      Step C (.active i b) (.active i (C.turn b z h))
  | publish {i : C.Job} (b : C.Board i) (h : C.head b = none) :
      Step C (.active i b) (.published i (C.publish b h))

theorem advanceExact {x y : State C} : advance x = some y ↔ Step C x y := by
  constructor
  · intro h
    cases x with
    | published => simp [advance] at h
    | active i b =>
      simp only [advance] at h
      split at h
      · rename_i z e
        cases Option.some.inj h
        exact .turn b z e
      · rename_i e
        cases Option.some.inj h
        exact .publish b e
  · intro h
    cases h with
    | turn b z e =>
      simp only [advance]
      split
      · rename_i z' e'
        cases Option.some.inj (e.symm.trans e')
        rfl
      · rename_i e'
        rw [e] at e'
        contradiction
    | publish b e =>
      simp only [advance]
      split
      · rename_i z e'
        rw [e] at e'
        contradiction
      · rfl

def finished : State C → Source C → Prop
  | .published i t,q => q = .guarded i t
  | .active ..,_ => False

def valid : State C → Prop
  | .active .. => True -- the Board already carries its actual prefix
  | .published i t => C.audit (C.goal i) t = true

/-- Running boards already carry literal prefix reachability as
data. Published states carry the exact final board and its print.
No normal-output proposition is assumed in the invariant. -/
def invariant (p : Source C) : State C → Prop
  | .active i _ => p = .original i
  | .published i t => p = .original i ∧
      ∃ (b : C.Board i) (h : C.head b = none), t = C.publish b h

theorem invariantValid {p : Source C} {x : State C} (h : invariant p x) : valid x := by
  cases x with
  | active => trivial
  | published i t =>
    obtain ⟨_, b, e, rfl⟩ := h
    exact C.publicationAudit b e

def target (ordinary : C.Job) : Target (signature C) where
  source := admitted
  contradiction := contradictory
  infer := inferred
  ordinaryWitness := ⟨.original ordinary,C.goal ordinary,trivial,rfl⟩
  typed p program := admitted p ∧ program = compile p
  enters program v := v = .active program.1 program.2
  step x l y := match l with
    | .quiet () => Step C x y
    | .answer port _ => nomatch port
  waiting _ port := nomatch port
  owns _ _ port := nomatch port
  legalReply _ port _ := nomatch port
  finished := finished
  belongs program v := v.input = program.1
  consumed _ port := nomatch port
  edit _ port _ := nomatch port
  owed _ port _ := nomatch port
  normal := normal
  observeEdit _ _ _ _ port _ _ := nomatch port

def machine : Machine (signature C) where
  compile := compile
  init := initial
  view := id
  update x l := match l with
    | .quiet () => advance x
    | .answer port _ => nomatch port
  valid := valid
  invariant := invariant

theorem preserved {p : Source C} {x y : State C} (h : invariant p x)
    (a : Step C x y) : invariant p y := by
  cases a with
  | turn b z e => exact h
  | publish b e => exact ⟨h,b,e,rfl⟩

theorem terminalNormalization (ordinary : C.Job) :
    Capability.Reduction.TerminalNormalization (target ordinary) machine := by
  intro p x q h done
  change invariant p x at h
  change finished x q at done
  change normal p q
  cases x with
  | active => contradiction
  | published i t =>
    change q = .guarded i t at done
    obtain ⟨hp,b,e,ht⟩ := h
    subst q
    subst p
    exact ⟨rfl,ht ▸ C.publicationAudit b e⟩

theorem certificate (ordinary : C.Job) : CertificateSpec (target ordinary) machine where
  initial := by
    intro p h
    cases p with
    | original i => exact ⟨rfl,trivial⟩
    | guarded => contradiction
  preserved := by
    intro p x l y h u
    cases l with
    | quiet a =>
      cases a
      have e : advance x = some y := u
      have inv := preserved h (advanceExact.mp e)
      exact ⟨inv,invariantValid inv⟩
    | answer port _ => exact nomatch port

theorem compilation (ordinary : C.Job) : CompilationSpec (target ordinary) machine where
  total := by intro p h; exact ⟨⟨h,rfl⟩,rfl⟩

theorem progress (ordinary : C.Job) {p : Source C} {x : State C}
    (_ : invariant p x) :
    (∃ a y, (target ordinary).step x (.quiet a) y) ∨
      (∃ q, (target ordinary).finished x q) := by
  cases x with
  | active i b =>
    cases e : C.head b with
    | none => exact .inl ⟨(),_,.publish b e⟩
    | some z => exact .inl ⟨(),_,.turn b z e⟩
  | published i t => exact .inr ⟨.guarded i t,rfl⟩

theorem correspondence (ordinary : C.Job) :
    CorrespondenceSpec (target ordinary) machine where
  actual := by
    intro p x h
    change invariant p x at h
    change x.input = p.input
    cases x with
    | active => cases h; rfl
    | published =>
      obtain ⟨hp,_,_,_⟩ := h
      cases hp
      rfl
  forward := by
    intro p x l y _ h
    cases l with
    | quiet a => cases a; exact advanceExact.mp h
    | answer port _ => exact nomatch port
  complete := by
    intro p x l y h e
    cases l with
    | quiet a =>
      cases a
      have s : Step C x y := e
      have inv := preserved h s
      exact ⟨y,advanceExact.mpr s,inv,invariantValid inv,rfl⟩
    | answer port _ => exact nomatch port
  noFakeReply := by intro p x port; exact nomatch port
  keepsConsumed := by intro p x l y port; exact nomatch port
  allReplies := by intro p x port; exact nomatch port

/-- The actual guarded result proves the same (translated) judgment. -/
theorem terminalJudgment (ordinary : C.Job) {p : Source C}
    {x : State C} {q : Source C} (h : invariant p x) (e : finished x q) :
    (target ordinary).infer p = (target ordinary).infer q := by
  have n := terminalNormalization ordinary p x q h e
  change normal p q at n
  cases p <;> cases q <;> try contradiction
  obtain ⟨hg,ha⟩ := n
  simp [target,inferred,ha,hg] <;> rfl

#print axioms terminalNormalization
#print axioms certificate
#print axioms compilation
#print axioms progress
#print axioms correspondence
#print axioms terminalJudgment
end OrdinalAnalysisAdapters.QuietTerminal

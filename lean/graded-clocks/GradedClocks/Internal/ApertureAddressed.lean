import GradedClocks.Internal.ApertureBridge
import GradedClocks.Internal.ApertureKBAdapter

/-! Addressed numerical observation. A projection forgets addresses only
for an upper bound. The external task always uses a single total oracle. -/
namespace Aperture.Addressed
open Tree Batch Descent Bridge

def project : Query → Tree Nat
  | .answer _ => .leaf
  | .read _ k => .node fun i => project (k i)

def service (C : Codec) (out : Output) : Tree Nat → Nat → Nat → Query
  | .leaf, _, s => .answer s
  | .node k, a, _ => .read a fun r => service C out (k (C.fst r)) (r+1) (out a r)

theorem implements (C : Codec) (out : Output) (t : Tree Nat) (a s : Nat) :
    task (service C out t a s) = path C out t a s := by
  induction t generalizing a s with
  | leaf => rfl
  | node k ih =>
    funext f
    simp only [task,service,path,ih]

theorem projectService (C : Codec) (out : Output) (t : Tree Nat) (a s : Nat) :
    project (service C out t a s) ≼ t ∧ t ≼ project (service C out t a s) := by
  induction t generalizing a s with
  | leaf => exact ⟨True.intro,True.intro⟩
  | node k ih =>
    constructor
    · exact fun r => ⟨C.fst r,(ih _ _ _).1⟩
    · intro i
      refine ⟨C.pair i 0,?_⟩
      simp only [C.left]
      exact (ih _ _ _).2

-- Cache the singleton just read before descending. This upper allows
-- repeated addresses, including a repetition along the same branch.
theorem queryUpper (q : Query) (P : History) (f : Oracle) {goal : Task}
    (eq : ∀ g, Agrees P f g → goal g = task q g) :
    ∃ t, Solves goal P f t ∧ t ≼ project q := by
  induction q generalizing P f with
  | answer v => exact ⟨.leaf,.done v eq,True.intro⟩
  | read a k ih =>
    have childSol (r : Nat) : ∃ t, Solves goal (a::P) (extend P f (fun _ => r)) t ∧
        t ≼ project (k (extend P f (fun _ => r) a)) := by
      apply ih
      intro g eg
      rw [eq g (restrict (B := [a]) eg),task,← eg a (by simp)]
    let t := fun r => Classical.choose (childSol r)
    let response := fun g => extend P f g a
    refine ⟨.node (fun g => t (response g)),.round [a] _ ?_ ?_,?_⟩
    · intro g h same
      exact congrArg t (same a (by simp))
    · intro g
      apply Solves.congr (Classical.choose_spec (childSol (response g))).1
      intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl|hi
      · simp [extend,response]; grind
      · simp [extend,hi]
    · exact fun g => ⟨_,(Classical.choose_spec (childSol (response g))).2⟩

-- One natural receipt is threaded through the handlers in addressed II.
-- A receipt of zero is the initial state, including for an empty tree.
def nextAddress (C : Codec) : Nat → Nat
  | 0 => 0
  | n+1 => C.snd n + 1

def finish (C : Codec) (out : Output) : Nat → Nat
  | 0 => 0
  | n+1 => out (C.fst n) (C.snd n)

def push (C : Codec) (s r : Nat) := receipt C (nextAddress C s) r

-- The two local rigid-head obligations at a substituted residual. The
-- query at a successor must be the actual continuation of this read.
structure Handlers (C : Codec) (out : Output) (t : Tree Nat) (q : Query) where
  residual : Tree Nat → Nat → Query → Prop
  init : residual t 0 q
  stop : ∀ {s u}, residual .leaf s u → u = .answer (finish C out s)
  ask : ∀ {k s u}, residual (.node k) s u →
    ∃ h, u = .read (nextAddress C s) h ∧
      ∀ r, residual (k (C.fst r)) (push C s r) (h r)

theorem Handlers.exactQuery {C out t q} (h : Handlers C out t q) :
    q = service C out t 0 0 := by
  suffices ∀ (v : Tree Nat) (s : Nat) (u : Query), h.residual v s u →
      u = service C out v (nextAddress C s) (finish C out s) from this _ _ _ h.init
  intro v
  induction v with
  | leaf => exact fun _ _ rel => h.stop rel
  | node k ih =>
    intro s u rel
    obtain ⟨f,rfl,cont⟩ := h.ask rel
    rw [service]
    apply congrArg (Query.read _)
    funext r
    simpa only [push,receipt,nextAddress,finish,C.left,C.right] using ih _ _ _ (cont r)

theorem Handlers.exactHeight {C out t q} (h : Handlers C out t q) :
    project q ≼ t ∧ t ≼ project q := by
  rw [h.exactQuery]
  exact projectService _ _ _ _ _

-- Interpret the ordinary two ports at result type Nat → Query.
-- The wrapper uses the ordinary port program once, with no search.
def foldPorts {X : Type} (z : X) (ask : (Nat → X) → X) : Tree Nat → X
  | .leaf => z
  | .node k => ask (fun i => foldPorts z ask (k i))

def wrapPorts (C : Codec) (out : Output) (t : Tree Nat) : Nat → Query :=
  foldPorts (fun s => .answer (finish C out s))
    (fun h s => .read (nextAddress C s) (fun r => h (C.fst r) (push C s r))) t

def interpreted (C : Codec) (out : Output) (t : Tree Nat) :
    Handlers C out t (wrapPorts C out t 0) where
  residual v s u := u = wrapPorts C out v s
  init := rfl
  stop h := h
  ask h := ⟨_,h,fun _ => rfl⟩

theorem wrappedTask (C : Codec) (out : Output) (t : Tree Nat) :
    task (wrapPorts C out t 0) = path C out t 0 0 := by
  rw [(interpreted C out t).exactQuery,implements]

variable {rep : Representation}
-- Correspondence for an actual typed A language is a distinct source
-- obligation. In particular the projection cannot be used as its task.
structure Typed (s : Stages rep) (C : Codec) where
  Term : Type
  observe : Term → Query
  forget : Term → Normal
  projection : ∀ t, project (observe t) = (describe (forget t)).prompts
  compile : s.Reader → Term
  handlers : ∀ r, Handlers C (bit C) (s.observe r) (observe (compile r))

theorem Typed.pointer {s : Stages rep} {C : Codec} (A : Typed s C) (r : s.Reader) :
    task (A.observe (A.compile r)) = path C (bit C) (s.observe r) 0 0 := by
  rw [(A.handlers r).exactQuery,implements]

def Bounds {s : Stages rep} {C : Codec} (A : Typed s C) (u : Tree Nat) :=
  ∀ t, ∃ strategy, Solves (task (A.observe t)) [] (fun _ => 0) strategy ∧ strategy ≼ u

theorem typedCalibration {s : Stages rep} {C : Codec} (A : Typed s C)
    (kb : KB.ProvesKB rep) (u : Tree Nat) : Bounds A u ↔ ThetaBound rep u := by
  constructor
  · intro bound e
    let r := s.seed e.toInput
    obtain ⟨t,sol,le⟩ := bound (A.compile r)
    have exactReader : s.observe r = descent e.order :=
      s.readerExact e
    rw [A.pointer,exactReader] at sol
    exact Tree.trans ((optimalBit C _).2 t sol) le
  · intro bound t
    obtain ⟨v,sol,le⟩ := queryUpper (A.observe t) [] (fun _ => 0)
      (goal := task (A.observe t)) (fun _ _ => rfl)
    rw [A.projection,← s.factorExact] at le
    exact ⟨v,sol,Tree.trans le ((calibration s (KB.internal kb) C u).2.2.2.2.1.mp bound _ _ _)⟩

#print axioms implements
#print axioms typedCalibration
end Aperture.Addressed


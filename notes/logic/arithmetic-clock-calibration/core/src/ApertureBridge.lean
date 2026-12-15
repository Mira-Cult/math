import Z3Source
import ApertureSyntax
import ApertureReader
import ApertureOracleStream
import ApertureLibrary
import ApertureRealizeWire

/-! Conditional arithmetic interface. No source lemma is added to the
environment. In particular, proving Stops does not construct a Z₃ proof. -/
namespace Aperture.Bridge
open Tree Descent Width Z3Source

-- The source proof must use a fixed arithmetic representation of the
-- very same PR checker (number indices 0=new, 1=old). The representation
-- theorem for this definitional extension belongs to the front end.
abbrev Representation := PR 2 → Fm

def graph (n x : NumTm) : Fm := .memN (.add (.mul (.add n x) (.add n x)) n) 0

def WO (rel : Fm) : Fm :=
  let total : Fm := .all .nat (.ex .nat (graph (.var 1) (.var 0)))
  let unique : Fm := .all .nat (.all .nat (.all .nat
    (.imp (.and (graph (.var 2) (.var 1)) (graph (.var 2) (.var 0)))
      (.eqN (.var 1) (.var 0)))))
  let failure : Fm := .ex .nat (.ex .nat (.ex .nat
    (.and (graph (.var 2) (.var 1))
      (.and (graph (.succ (.var 2)) (.var 0)) (.neg rel)))))
  .all .real (.imp (.and total unique) failure)

structure Input (rep : Representation) where
  code : PR 2
  proof : Pf
  checked : infer Ctx.z3 proof = some ⟨[],[WO (rep code)]⟩

-- The arithmetic transformations below receive Input only. External
-- well-foundedness and comparison data are used only for calibration.
structure Example (rep : Representation) extends Input rep where
  order : Order
  same : ∀ y x, test code y x = (if order.lt y x then 1 else 0)

structure Fork where
  judgments : List Syntax.Judgment
  prompts : Tree Nat

def Fork.rows (f : Fork) := f.judgments.map Syntax.Judgment.row

-- A prompt-tree leaf alone cannot distinguish a blocked raw graph from
-- genuine terminal delivery. Keep absence of blocked runs separate.
inductive Clean {P W : Type} (R : Rules P W) : State P W → Prop where
  | done (x) : Clean R (.run x [])
  | next {x k op} (all : ∀ a, Clean R (step R x k a op)) : Clean R (.run x (op::k))

-- A local erasure certificate may mention residual source terms,
-- environments and a stack invariant through its relation. It carries
-- no accessibility proof and no total-run observation hypothesis.
structure Simulation {d : Nat} (b : Raw.Body d) (tree : Tree Nat) where
  relates : Raw.Config d → Tree Nat → Prop
  launch : relates start tree
  live : ∀ {t}, ¬relates .blocked t
  finish : ∀ {x t}, relates (.run x []) t → t = .leaf
  silent : ∀ {x op k t}, relates (.run x (op::k)) t → Raw.visible op = false →
    relates (step (Raw.rules b) x k 0 op) t
  prompt : ∀ {x f k t}, relates (.run x (.ask f::k)) t →
    ∃ next, t = .node next ∧ ∀ a, relates (step (Raw.rules b) x k a (.ask f)) (next a)

namespace Simulation
variable {d : Nat} {b : Raw.Body d} {tree : Tree Nat}

theorem silentStep (x : Raw.Value d) (op : Raw.Instr d) (k a)
    (e : Raw.visible op = false) :
    step (Raw.rules b) x k a op = step (Raw.rules b) x k 0 op := by
  cases op with
  | loop n => cases n <;> rfl
  | _ => first | rfl | contradiction

theorem correct (sim : Simulation b tree) {s t}
    (h : Stops (Raw.rules b) s) (rel : sim.relates s t) :
    Clean (Raw.rules b) s ∧ branch Raw.visible s (accessible h) = t := by
  induction h generalizing t with
  | blocked => exact False.elim (sim.live rel)
  | done x =>
    generalize accessible (Stops.done (R := Raw.rules b) x) = acc
    cases acc
    exact ⟨.done _,(sim.finish rel).symm⟩
  | @next x k op all ih =>
    rw [unfoldBranch]
    dsimp only
    cases e : Raw.visible op with
    | false =>
      have stepRel (a : Nat) : sim.relates (step (Raw.rules b) x k a op) t := by
        rw [silentStep x op k a e]
        exact sim.silent rel e
      exact ⟨.next fun a => (ih a (stepRel a)).1,(ih 0 (stepRel 0)).2⟩
    | true =>
      cases op <;> try contradiction
      obtain ⟨next,rfl,hnext⟩ := sim.prompt rel
      exact ⟨.next fun a => (ih a (hnext a)).1,
        congrArg Tree.node (funext fun a => (ih a (hnext a)).2)⟩

theorem realize {p : Raw.Prog} {ok : p.width ≤ d}
    (sim : Simulation (Raw.annotate p ok) tree) :
    Clean (Raw.rules (Raw.annotate p ok)) start ∧ Raw.runTree p ok false = tree :=
  sim.correct (Raw.rawStops p ok) sim.launch

end Simulation

structure Normal where
  term : Pure.T
  typing : Pure.Deriv [] term .ground
  prompts : Tree Nat
  sees : Pure.Sees term prompts

def describe (t : Normal) : Fork := ⟨t.typing.rows,t.prompts⟩

def showsSimulation {d : Nat} {b : Raw.Body d} {t}
    (h : Realize.Shows b start t) : Simulation b t where
  relates := Realize.Shows b
  launch := h
  live e := by cases e
  finish e := by cases e; rfl
  silent e g := by cases e with
    | privateStep _ more => exact more
    | ask => contradiction
  prompt e := by cases e with
    | privateStep g => contradiction
    | ask more => exact ⟨_,rfl,more⟩

-- Remaining erasure lemma. No tree, fuel or operational termination
-- hypothesis is supplied to the root construction.
structure Backend : Prop where
  build : ∀ {m} (d : Pure.Deriv [] m .ground),
    Realize.Root (Raw.annotate (Factor.program d) (fits (Factor.allSeals d)))
      (Factor.label (Factor.factor d))

def Backend.simulate (s : Backend) {m} (d : Pure.Deriv [] m .ground) {t}
    (h : Pure.Sees (Factor.label (Factor.factor d)) t) :
    Simulation (Raw.annotate (Factor.program d) (fits (Factor.allSeals d))) t :=
  showsSimulation (Realize.launch (s.build d) h)

theorem Backend.eraseExact (s : Backend) {m} (d : Pure.Deriv [] m .ground) {t}
    (h : Pure.Sees (Factor.label (Factor.factor d)) t) :
    Raw.runTree (Factor.program d) (fits (Factor.allSeals d)) false = t :=
  (s.simulate d h).realize.2

theorem Backend.factorExact (s : Backend) (t : Normal) :
    Raw.runTree (Factor.program t.typing) (fits (Factor.allSeals t.typing)) false =
      (describe t).prompts :=
  s.eraseExact _ ((Factor.exactTree t.typing _).mp t.sees)

theorem Backend.transfer (s : Backend) {m} (d : Pure.Deriv [] m .ground) {t}
    (h : Pure.Sees m t) :
    let ok := fits (Factor.allSeals d)
    Clean (Raw.rules (Raw.annotate (Factor.program d) ok)) start ∧
    Raw.runTree (Factor.program d) ok false = t ∧
    t ≼ cap (32 * (Syntax.H d.rows + 1)) false := by
  obtain ⟨clean,eq⟩ := (s.simulate d ((Factor.exactTree d _).mp h)).realize
  refine ⟨clean,eq,?_⟩
  rw [← eq,← Syntax.exactScan]
  exact Raw.upper _ _ _

-- Intended realization: the source/stability/adequacy/online notes,
-- unpulsed pure-fork CPS, stencil factor and explicit-ρ erasure.
-- Intermediate types leave the outstanding implementations explicit.
structure Stages (rep : Representation) extends Backend where
  Relativized : Type
  Stable : Type
  Witness : Type
  extensionality : Input rep → Relativized
  stabilize : Relativized → Stable
  extract : Stable → Witness
  extracted : Witness → Pure.Oracle.Source
  adequate : ∀ (i : Input rep) (g : Stream) (m : Nat),
    let w := extracted (extract (stabilize (extensionality i)))
    Pure.Oracle.Run g (.run w.term Pure.Oracle.initial) (.num m) →
    test i.code (g (m+1)) (g m) ≠ 1

variable {rep : Representation}

abbrev Stages.Reader (s : Stages rep) := PR 2 × s.Witness

def Stages.readerTerm (s : Stages rep) (t : s.Reader) :=
  Pure.Online.seedTerm (Pure.Online.library t.1) (Pure.Oracle.compile (s.extracted t.2).term)

def Stages.readerTyped (s : Stages rep) (t : s.Reader) :
    Pure.CBV [] (s.readerTerm t) Pure.Online.I :=
  Pure.Online.seedTyped (Pure.Online.library t.1) (s.extracted t.2).typed.translate.code

noncomputable def Stages.observe (s : Stages rep) (t : s.Reader) :=
  Cache.reader (test t.1) (s.extracted t.2).tree []

theorem Stages.readerRuns (s : Stages rep) (t : s.Reader) :
    Pure.Runs (Pure.start (s.readerTerm t)) (s.observe t) := by
  let w := s.extracted t.2
  let p : Pure.Oracle.Program w.tree := ⟨w.term,w.typed,w.evaluates⟩
  exact Pure.Online.runs (Pure.Online.library t.1) p.online

def Stages.cps (s : Stages rep) (t : s.Reader) :
    Pure.Deriv [] (Pure.seed (s.readerTerm t)) .ground :=
  Pure.typedSeed (s.readerTyped t)

theorem Stages.cpsClosed (s : Stages rep) (t : s.Reader) :
    Pure.Bound 0 (Pure.seed (s.readerTerm t)) :=
  Pure.closedSeed (s.readerTyped t).scope

theorem Stages.cpsExact (s : Stages rep) (t : s.Reader) :
    Pure.Sees (Pure.seed (s.readerTerm t)) (s.observe t) :=
  Pure.unpulsed (s.readerRuns t)

def Stages.seed (s : Stages rep) (i : Input rep) : s.Reader :=
  (i.code,s.extract (s.stabilize (s.extensionality i)))

theorem Stages.firstInvalidForcedSuccessor (s : Stages rep) (i : Input rep) (g : Stream) :
    ∃ m, (∀ j, j < m → test i.code (g (j+1)) (g j) = 1) ∧
    test i.code (g (m+1)) (g m) ≠ 1 ∧ reads (s.observe (s.seed i)) g = m+2 :=
  Cache.firstInvalid _ _ (s.extracted (s.seed i).2).tree
    (s.adequate i g _ ((s.extracted (s.seed i).2).runOn g))

theorem Stages.readerExact (s : Stages rep) (e : Example rep) :
    s.observe (s.seed e.toInput) =
      descent e.order := by
  apply firstTree
  intro g
  obtain ⟨m,before,fail,count⟩ := s.firstInvalidForcedSuccessor e.toInput g
  refine ⟨m,⟨?_,?_⟩,count⟩
  · intro j hj
    have yes := before j hj
    rw [e.same] at yes
    split at yes <;> simp_all
  · intro lt
    apply fail
    rw [e.same,ite_eq_left lt]

def Stages.translate (s : Stages rep) (i : Input rep) := s.cps (s.seed i)

def Stages.index (s : Stages rep) (i : Input rep) :=
  aperture ((s.translate i).rows.map Syntax.Judgment.row)

theorem Stages.scanIndex (s : Stages rep) (i : Input rep) :
    s.index i = 32 * (Syntax.H (s.translate i).rows + 1) := by
  unfold Stages.index aperture
  rw [Syntax.exactScan]

def Stages.program (s : Stages rep) (i : Input rep) :=
  Factor.program (s.translate i)

theorem Stages.fitsIndex (s : Stages rep) (i : Input rep) :
    (s.program i).width ≤ s.index i := fits (Factor.allSeals (s.translate i))

theorem translatedClean (s : Stages rep) (i : Input rep) :
    Clean (Raw.rules (Raw.annotate (s.program i) (s.fitsIndex i))) start :=
  (s.transfer (s.translate i) (s.cpsExact _)).1

theorem Stages.programExact (s : Stages rep) (i : Input rep) :
    Raw.runTree (s.program i) (s.fitsIndex i) false = s.observe (s.seed i) :=
  (s.transfer (s.translate i) (s.cpsExact _)).2.1

theorem transfer (s : Stages rep) (e : Example rep) :
    Raw.runTree (s.program e.toInput) (s.fitsIndex e.toInput) false = descent e.order :=
  (s.programExact _).trans (s.readerExact e)

theorem cofinal (s : Stages rep) (e : Example rep) :
    descent e.order ≼ cap (s.index e.toInput) false := by
  rw [← transfer s e]
  exact Raw.upper _ _ _

theorem moreMoves {P W : Type} {R : Rules P W} {t} (h : Stops R t)
    (keep : Op P W → Bool) :
    branch keep t (accessible h) ≼ branch (fun _ => true) t (accessible h) := by
  induction h with
  | blocked => generalize accessible (Stops.blocked (R := R)) = h; cases h; trivial
  | done x => generalize accessible (Stops.done (R := R) x) = h; cases h; trivial
  | @next x k op all ih =>
    rw [unfoldBranch, unfoldBranch (fun _ => true)]
    simp only [ite_true]
    split
    · exact fun a => ⟨a,ih a⟩
    · exact Tree.trans (ih 0) (child (fun a => branch (fun _ => true) _ (accessible (all a))) 0)

theorem fullBound (d : Nat) : cap d false ≼ cap d true :=
  moreMoves (clockStops d) prompt

-- A fixed-d internal proof generator has to supply an actual checked
-- example and a descending labeling of the full Q history tree.
def Labels (E : Order) (code : List Nat → Nat) : Tree Nat → List Nat → Prop
  | .leaf, _ => True
  | .node k, p => ∀ i, E.lt (code (i::p)) (code p) ∧ Labels E code (k i) (i::p)

theorem labelBound {E : Order} {code : List Nat → Nat} {t p} (h : Labels E code t p) :
    bounded E t (below E (code p)) := by
  induction t generalizing p with
  | leaf => trivial
  | node k ih => exact fun i => ⟨_,(h i).1,ih i (h i).2⟩

def Internal (rep : Representation) :=
  ∀ d, ∃ (e : Example rep) (code : List Nat → Nat), Labels e.order code (Q true d) []

theorem ceilingStrict (internal : Internal rep) (d : Nat) :
    ∃ e : Example rep, Q true d ≼ descent e.order ∧ ¬ (descent e.order ≼ Q true d) := by
  obtain ⟨e,code,h⟩ := internal d
  have sub := compareRanks e.order (labelBound h) (checkCovers e.order (code []))
  exact ⟨e,Tree.trans sub (child _ _),fun rev =>
    strict (check e.order) (code []) (Tree.trans rev sub)⟩

open Batch

-- A comparison against every common upper bound avoids picking a
-- particular notation for countable ordinals.
def ThetaBound (rep : Representation) (u : Tree Nat) :=
  ∀ e : Example rep, descent e.order ≼ u

def AdaptiveBound (rep : Representation) (C : Codec) (u : Tree Nat) :=
  ∀ e : Example rep, ∃ strategy,
    Solves (path C (bit C) (descent e.order) 0 0) [] (fun _ => 0) strategy ∧ strategy ≼ u

theorem adaptive (C : Codec) (u : Tree Nat) :
    AdaptiveBound rep C u ↔ ThetaBound rep u := by
  constructor
  · intro h e
    obtain ⟨t,sol,le⟩ := h e
    exact Tree.trans ((optimalBit C _).2 t sol) le
  · intro h e
    obtain ⟨t,sol,le⟩ := (optimalBit C (descent e.order)).1
    exact ⟨t,sol,Tree.trans le (h e)⟩

theorem calibration (s : Stages rep) (internal : Internal rep) (C : Codec) (u : Tree Nat) :
    (ThetaBound rep u ↔ ∀ d, cap d false ≼ u) ∧
    (ThetaBound rep u ↔ ∀ d, cap d true ≼ u) ∧
    (ThetaBound rep u ↔ ∀ d, Q true d ≼ u) ∧
    (ThetaBound rep u ↔ ∀ d, Q false d ≼ u) ∧
    (ThetaBound rep u ↔ ∀ (p : Raw.Prog) (d) (ok : p.width ≤ d), Raw.runTree p ok false ≼ u) ∧
    (ThetaBound rep u ↔ AdaptiveBound rep C u) := by
  have hi (h : ThetaBound rep u) (d : Nat) : Q true d ≼ u := by
    obtain ⟨e,sub,_⟩ := ceilingStrict internal d
    exact Tree.trans sub (h e)
  have lo (h : ∀ d, cap d false ≼ u) : ThetaBound rep u :=
    fun e => Tree.trans (cofinal s e) (h _)
  have both (h : ThetaBound rep u) (d : Nat) : cap d false ≼ u :=
    Tree.trans (fullBound _) (Tree.trans (capQ _ _) (hi h d))
  have mono (d : Nat) : Q false d ≼ Q true d := by
    induction d with
    | zero => exact fullBound _
    | succ n ih =>
      intro i
      refine ⟨i,?_⟩
      by_cases e : i = 0
      · simp only [e,ite_true]; exact ih
      · simp only [ite_eq_right e]; exact fullBound _
  refine ⟨⟨both,lo⟩,⟨fun h d => Tree.trans (capQ _ _) (hi h d),
    fun h => lo fun d => Tree.trans (fullBound _) (h d)⟩,
    ⟨hi,fun h => lo fun d => Tree.trans (fullBound _) (Tree.trans (capQ _ _) (h d))⟩,
    ⟨fun h d => Tree.trans (mono d) (hi h d),fun h => lo fun d => Tree.trans (capQ _ _) (h d)⟩,
    ⟨fun h p d ok => Tree.trans (Raw.upper p ok false) (both h d),?_⟩,
    (adaptive C u).symm⟩
  intro h e
  rw [← transfer s e]
  exact h _ _ _

#print axioms transfer
#print axioms cofinal
#print axioms ceilingStrict
#print axioms calibration
end Aperture.Bridge

import L2Logic.ArithmeticCertificates
import L2Logic.SubsystemCertificates
import L2Logic.PRWellFoundedness
import OrdinalAnalysisAdaptersACA0WOP436.UniformOmegaExponentSentence
import OrdinalAnalysisAdaptersRCA0WKL0436.Certificates
import OrdinalAnalysisMathlib.CacheService
import OrdinalAnalysisMathlib.RegisterSchedule
import ArithmeticCoding.SmallExtraction
import OrdinalAnalysis.FiniteConflict
import ArithmeticCoding.FastProgramIndex

/-!
# The literal restricted Hilbert input to a bounded reader

Search terms · RCA₀ | WKL₀ | finite descent proof | binary heap |
standard soundness | chronological first failure | relative PR witness

The public coded-roster theorem restricts set quantifiers to a particular
roster. Here all graphs are needed. The heap branch argument below verifies
the actual WKL axiom for the full carrier. No effective branch selection is
claimed or used in the compiler.
-/
set_option autoImplicit false

namespace L2Logic.WKL0
open L2Logic.L2
open PALogic.Spec.PA (Term)

private def reaches (T : Nat → Prop) (x : Nat) : Nat → Prop
  | 0 => T x
  | d+1 => T x ∧ (reaches T (x+x) d ∨ reaches T (x+x+1) d)

private theorem shorter {T : Nat → Prop} {x n m : Nat} (le : n ≤ m)
    (h : reaches T x m) : reaches T x n := by
  induction m generalizing x n with
  | zero => exact Nat.eq_zero_of_le_zero le ▸ h
  | succ m ih =>
    rw [reaches] at h
    cases n with
    | zero => exact h.1
    | succ n =>
      rw [reaches]
      exact ⟨h.1,h.2.imp (ih (Nat.le_of_succ_le_succ le)) (ih (Nat.le_of_succ_le_succ le))⟩

private theorem reachRoot {T : Nat → Prop} (tree : IsTree T)
    {n x : Nat} (layer : InLayer n x) {d : Nat} (h : reaches T x d) :
    reaches T 1 (d+n) := by
  induction n generalizing x d with
  | zero =>
    simp [InLayer] at layer
    rwa [show x = 1 by omega] at h
  | succ n ih =>
    have lo := layer.1
    rw [Nat.pow_succ] at lo
    have ge := Nat.one_le_pow n 2 (by decide)
    have ht : T x := shorter (Nat.zero_le d) h
    rw [show d+(n+1) = (d+1)+n by omega]
    apply ih (layerParent layer)
    rw [reaches]
    refine ⟨parentMem tree (by omega) ht, ?_⟩
    by_cases e : x%2=0
    · left
      rwa [show x/2 + x/2 = x by omega]
    · right
      rwa [show x/2 + x/2+1 = x by omega]

private def live (T : Nat → Prop) (x : Nat) := ∀ d, reaches T x d

private theorem liveChild {T : Nat → Prop} {x : Nat} (h : live T x) :
    live T (x+x) ∨ live T (x+x+1) := by
  apply Classical.or_iff_not_imp_left.mpr
  intro nh
  obtain ⟨k,hk⟩ := Classical.not_forall.mp nh
  intro n
  have r := h (n+k+1)
  rw [reaches] at r
  exact shorter (Nat.le_add_right n k)
    (r.2.resolve_left (fun p => hk (shorter (Nat.le_add_left k n) p)))

theorem fullBranch {T : Nat → Prop} (tree : IsTree T) (unbd : IsUnbounded T) :
    ∃ A, IsBranch A T := by
  classical
  have root : live T 1 := by
    intro d
    obtain ⟨x,hx,l⟩ := layerExists tree unbd d
    simpa using reachRoot tree l (d := 0) hx
  let child (x : Nat) := if live T (x+x) then x+x else x+x+1
  let f : Nat → Nat := Nat.rec 1 (fun _ x => child x)
  have step (n : Nat) : f (n+1)=f n+f n ∨ f (n+1)=f n+f n+1 := by
    change child (f n) = _ ∨ child (f n) = _
    unfold child
    split <;> simp
  have large (n : Nat) : n < f n := by
    induction n with
    | zero => exact Nat.zero_lt_one
    | succ n ih => have := step n; omega
  have inc (i j : Nat) (h : i < j) : f i+f i ≤ f j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have := step j
      by_cases eq : i = j
      · subst i; omega
      · have := ih (by omega); omega
  have ht (n : Nat) : live T (f n) := by
    induction n with
    | zero => exact root
    | succ n ih =>
      change live T (child (f n))
      unfold child
      split
      · assumption
      · exact (liveChild ih).resolve_left (by assumption)
  refine ⟨fun x => ∃ n, f n = x, ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨n,e⟩
    have := large n
    omega
  · intro x hx h
    rcases h with ⟨n,e⟩|⟨n,e⟩ <;> cases n with
    | zero => change 1 = _ at e; omega
    | succ n => have := step n; exact ⟨n,by omega⟩
  · exact fun n => ⟨f n,large n,n,rfl⟩
  · rintro _ ⟨n,rfl⟩
    exact ht n 0
  · rintro x ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    have := large i
    rcases Nat.lt_trichotomy i j with h|h|h
    · have := inc i j h; omega
    · subst j; omega
    · have := inc j i h; omega

theorem sentenceTrue : L2.SentenceTrue sentence := by
  intro a b T
  rw [Form.holds, Pi11Controls.l2_and_holds]
  intro h
  have t : IsTree T := by
    simpa [tree,IsTree,Pi11Controls.l2_and_holds,Pi11Controls.l2_or_holds,Form.holds,
      left,right,Term.eval,PALogic.Spec.PA.Env.update,SetEnv.update] using h.1
  have u : IsUnbounded T := by
    simpa [unbounded,IsUnbounded,Form.ex0,Form.holds,Pi11Controls.l2_and_holds,
      Term.eval,PALogic.Spec.PA.Env.update,SetEnv.update,Classical.not_forall,Classical.not_not] using h.2
  obtain ⟨A,hA⟩ := fullBranch t u
  rw [Pi11Controls.l2_ex1_holds]
  refine ⟨A,?_⟩
  simpa [branch,tree,unbounded,subset,noFork,IsBranch,IsTree,IsUnbounded,
    Form.ex0,Pi11Controls.l2_and_holds,Pi11Controls.l2_or_holds,Form.holds,
    left,right,Term.eval,PALogic.Spec.PA.Env.update,SetEnv.update,Classical.not_forall,
    Classical.not_not] using hA

end L2Logic.WKL0

namespace L2Logic.RCA0
open L2

theorem Derives.fullSound {wkl : Bool} {p : Form} (h : Derives wkl p) :
    SentenceTrue p := by
  induction h with
  | ax a v _ => exact (a.sound (a.validbExact.mpr v)).fullSound
  | extra h =>
    rcases h with ⟨d,v,rfl⟩ | ⟨_,rfl⟩
    · intro a b _
      exact (ACA0.Axiom.arithComp d.x d.X d.p (sigmaArith _ v.1.1.1) v.1.2).fullSound a b
    · exact WKL0.sentenceTrue
  | mp _ _ ih jh => exact fun a b => ih a b (jh a b)
  | gen0 x _ ih => exact fun a b n => ih (a.update x n) b
  | gen1 X _ ih => exact fun a b S => ih a (b.update X S)

end L2Logic.RCA0

namespace Ground.Source
open L2Logic L2Logic.L2 Aperture.Bridge
open L2Logic.CodedOmega L2Logic.ACA0.PRWellFoundedness
open L2Logic.Arithmetized L2Logic.OmegaExponent
open PALogic.Spec.PA (Env)

abbrev Input := PR 2 × ACA0.Certificate

/-- Total single-valued graphs over all numbers. The relation is the
actual arithmetic graph of the supplied binary PR term at output one. -/
def sentence (p : PR 2) : Form :=
  wellOrderFormula (.eq .zero .zero) (rel p (.var 2) (.var 1))

def check (wkl : Bool) (p : Input) := RCA0.check wkl p.2 (sentence p.1)
def accepted (wkl : Bool) (p : Input) := RCA0.Accepts wkl p.2 (sentence p.1)

theorem exact (wkl : Bool) (p : Input) : check wkl p = true ↔ accepted wkl p :=
  RCA0.checkExact wkl p.2 _

private theorem fullIndexed (q : Form) (a : Env) (b : SetEnv) :
    q.holds a b ↔ q.holdsIndexed standardMember a b := by
  induction q generalizing a b with
  | eq | lt | mem => rfl
  | imp p q hp hq => exact imp_congr (hp a b) (hq a b)
  | neg p hp => exact not_congr (hp a b)
  | all0 x p hp => exact forall_congr' fun n => hp (a.update x n) b
  | all1 X p hp => exact forall_congr' fun S => hp a (b.update X S)

theorem relMeaning {U : Type} (M : U → Nat → Prop) (p : PR 2) (a : Env) (s : IndexEnv U) :
    (rel p (.var 2) (.var 1)).holdsIndexed M a s ↔
      test p (a 2) (a 1) = 1 := by
  let ts := pairTerms (.var 2) (.var 1)
  change ((Relation.check p).compile ts).holdsIndexed M a s ↔ _
  rw [Relation.compile_holds]
  have step : (fun i => (ts i).eval a) = cons (a 2) (cons (a 1) Fin.elim0) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i <;> rfl
  rw [step]
  rfl

def failure (p : PR 2) (f : Nat → Nat) (i : Nat) : Prop :=
  test p (f (i+1)) (f i) ≠ 1

theorem meaning (p : PR 2) (a : Env) (s : SetEnv) :
    (sentence p).holds a s ↔ ∀ f, ∃ i, failure p f i := by
  rw [fullIndexed]
  change (∀ G : Nat → Prop, ¬ (badGraph (.eq .zero .zero) (rel p (.var 2) (.var 1))).holdsIndexed
    standardMember a (s.update 0 G)) ↔ _
  have bad (G : Nat → Prop) :
      (badGraph (.eq .zero .zero) (rel p (.var 2) (.var 1))).holdsIndexed
        standardMember a (s.update 0 G) ↔
      graphBad standardMember G (fun _ => True) (fun y x => test p y x = 1) :=
    badIndexed standardMember _ _ _ _ _ _ (fun _ => iff_true_intro rfl) (fun b => relMeaning standardMember p b _)
  simp only [bad]
  constructor
  · intro h f
    apply Classical.byContradiction
    intro no
    let G (k : Nat) := f (unpair k).1 = (unpair k).2
    have lookupG (i u : Nat) : standardMember G (pair i u) ↔ f i = u := by
      simp only [standardMember,G,unpair,pair,Aperture.Batch.decoded]
    apply h G
    refine ⟨fun i => ⟨f i,(lookupG _ _).mpr rfl⟩, ?_, fun _ _ _ => trivial, ?_⟩
    · exact fun i u v hu hv => ((lookupG i u).mp hu).symm.trans ((lookupG i v).mp hv)
    · intro i u v hu hv
      rw [← (lookupG i u).mp hu, ← (lookupG (i+1) v).mp hv]
      exact Classical.byContradiction fun badEdge => no ⟨i,badEdge⟩
  · rintro h G ⟨total,_,_,desc⟩
    let f (i : Nat) := Classical.choose (total i)
    have hf (i) : standardMember G (pair i (f i)) := Classical.choose_spec (total i)
    obtain ⟨i,hi⟩ := h f
    exact hi (desc i _ _ (hf i) (hf (i+1)))

theorem fails {wkl : Bool} {p : Input} (h : accepted wkl p) (f : Nat → Nat) :
    ∃ i, failure p.1 f i :=
  (meaning p.1 (fun _ => 0) (fun _ _ => False)).mp ((RCA0.acceptsSound h).fullSound _ _) f

open OrdinalAnalysis OrdinalAnalysis.Chronological
open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates (calculus presentation)

def fullModel (wkl : Bool) : CalculusSemantics (calculus wkl) where
  Model := Env × SetEnv
  formula m q := q.holds m.1 m.2
  judgment m q := q.holds m.1 m.2

theorem semanticSoundness (wkl : Bool) :
    Capability.Derivation.SemanticSoundness (calculus wkl) (fullModel wkl) (fun _ => True) :=
  fun _ _ h m _ => (RCA0.acceptsSound h).fullSound m.1 m.2

theorem implicitSoundness (wkl : Bool) :
    Capability.Derivation.ImplicitObjectSoundness (presentation wkl) SentenceTrue :=
  fun _ h => RCA0.Derives.fullSound h

theorem sentenceMeaning (p : PR 2) :
    Capability.Justification.FormulaMeaning SentenceTrue (sentence p)
      (∀ f, ∃ i, failure p f i) :=
  ⟨⟨fun h => (meaning p (fun _ => 0) (fun _ _ => False)).mp (h _ _),
    fun h a s => (meaning p a s).mpr h⟩⟩

theorem firstFailure {wkl : Bool} {p : Input} (h : accepted wkl p) (f : Nat → Nat) :
    ∃ i, Cache.First (test p.1) f i ∧ ∀ j, Cache.First (test p.1) f j → j = i := by
  obtain ⟨i,hi,early⟩ := least_index _ (fails h f)
  have firstAt : Cache.First (test p.1) f i :=
    ⟨fun j hj => Classical.byContradiction (early j hj),hi⟩
  exact ⟨i,firstAt,fun _ e => Cache.First.unique e firstAt⟩

/-- No linearity or trichotomy assumption on the predicate. -/
theorem wellFounded {wkl : Bool} {p : Input} (h : accepted wkl p) :
    WellFounded (Cache.edge (test p.1)) :=
  (FiniteConflict.noDescent_iff_wf _).mp (fails h)

/-- These two are information-game statements. They do not yet give
a bounded implementation of the strategy on all accepted sources. -/
theorem strategyTerminates {wkl : Bool} {p : Input} (h : accepted wkl p) :
    Capability.Strategy.StrategyTerminates (problem (Cache.edge (test p.1)))
      (strategy (Cache.edge (test p.1))) :=
  Capability.Strategy.termination_ofStrategyCorrect (correct _ (wellFounded h))

theorem strategyAnswers {wkl : Bool} {p : Input} (h : accepted wkl p) :
    Capability.Strategy.StrategyAnswersCorrectly (problem (Cache.edge (test p.1)))
      (strategy (Cache.edge (test p.1))) :=
  Capability.Strategy.answers_ofStrategyCorrect (correct _ (wellFounded h))

/-- The missing pass translates the actual Hilbert tree into a proof
in the small calculus for the *same* binary predicate. Its output must
be syntax, before any stream is supplied. It may fail on arbitrary trees. -/
abbrev Pass := (p : Input) → Option (Small.Closed p.1)

def Covers (wkl : Bool) (pass : Pass) : Prop :=
  ∀ p, accepted wkl p → (pass p).isSome = true

/-- A scheduled reader installs the predicate along with the register
program. Its comparisons compile the actual PR term without reads. -/
abbrev Program := PR 2 × Code 0
def emit (p : PR 2) (d : Small.Closed p) : Program :=
  (p, (Small.extract d).compile)

def compile (wkl : Bool) (pass : Pass) (p : Input) : Option Program :=
  if check wkl p then (pass p).map (emit p.1) else none

def valid (wkl : Bool) (p : Input) (c : Program) : Prop :=
  accepted wkl p ∧ c.1 = p.1 ∧ Cache.Total (test c.1) c.2

theorem emitted (p : PR 2) (d : Small.Closed p) :
    Cache.Total (test p) (emit p d).2 :=
  fun f => Cache.exact (test p) (Small.extract d) f (Small.correct d f)

theorem success (wkl : Bool) (pass : Pass) (p : Input) :
    (compile wkl pass p).isSome = true ↔ accepted wkl p ∧ (pass p).isSome = true := by
  simp only [compile, ← exact]
  split <;> simp_all

theorem output (wkl : Bool) (pass : Pass) :
    Capability.Reduction.CompilerOutputSound (valid wkl) (compile wkl pass) := by
  intro p c e
  unfold compile at e
  split at e
  · rename_i h
    obtain ⟨d,_,rfl⟩ := Option.map_eq_some_iff.mp e
    exact ⟨(exact wkl p).mp h,rfl,emitted p.1 d⟩
  · contradiction

theorem domain_iff (wkl : Bool) (pass : Pass) :
    Capability.Reduction.CompilerExactDomain (accepted wkl) (compile wkl pass) ↔
    Covers wkl pass := by
  constructor
  · intro h p a
    exact ((success wkl pass p).mp ((h p).mpr a)).2
  · intro h p
    rw [success]
    exact ⟨And.left,fun a => ⟨a,h p a⟩⟩

def compiler (wkl : Bool) (pass : Pass) (coverage : Covers wkl pass) :
    CheckedCompiler Input (fun _ => Program) (accepted wkl) (valid wkl) :=
  ⟨compile wkl pass,(domain_iff wkl pass).mpr coverage,output wkl pass⟩


/-- The generated judgment is syntactically closed in both sorts. -/
theorem closed (p : PR 2) :
    (sentence p).freeNumVars = [] ∧ (sentence p).freeSetVars = [] := by
  have guard (x : Nat) (h : x ∈ (rel p (.var 2) (.var 1)).freeNumVars) :
      x = 2 ∨ x = 1 := by
    obtain ⟨i,hi⟩ := Relation.compile_numScope (.check p) (pairTerms (.var 2) (.var 1)) x h
    revert hi
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => Fin.elim0 k) j) i
    · intro a
      left
      exact List.mem_singleton.mp a
    · intro a
      right
      exact List.mem_singleton.mp a
  have noSet : (rel p (.var 2) (.var 1)).freeSetVars = [] := ofPA_freeSetVars_nil _
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro x h
    simp [sentence,wellOrderFormula,badGraph,Form.and,Form.freeNumVars,
      show totalGraph.freeNumVars = [] by decide,
      show singleGraph.freeNumVars = [] by decide,
      show (legalGraph (.eq .zero .zero)).freeNumVars = [] by decide,
      descendingGraph, g, gNext, graphMember, pairFormula, Form.ex0, PALogic.Spec.PA.Term.vars] at h
    have e := guard x (by grind)
    omega
  · simp [sentence,wellOrderFormula,badGraph,Form.and,Form.freeSetVars,
      totalGraph,singleGraph,legalGraph,descendingGraph,g,gNext,graphMember,pairFormula,Form.ex0,noSet]

/-- A source with an actual infinite descent must be rejected for
every proposed certificate, independently of the normalization pass. -/
theorem rejectsInfinite (wkl : Bool) (p : Input) (f : Nat → Nat)
    (h : ∀ n, test p.1 (f (n+1)) (f n) = 1) : check wkl p = false := by
  apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨i,hi⟩ := fails ((exact wkl p).mp e) f
  exact hi (h i)

theorem rejectsLoop (wkl : Bool) (p : Input) (x : Nat) (h : test p.1 x x = 1) :
    check wkl p = false :=
  rejectsInfinite wkl p (fun _ => x) (fun _ => h)

example (wkl : Bool) (c : ACA0.Certificate) :
    check wkl (.comp .succ (fun _ => .zero),c) = false :=
  rejectsLoop wkl _ 0 rfl

/-- Every successful output executes on the actual scheduled reader.
The same binary test is used at every fresh comparison, and the forced
countdown moves are included for arbitrary finite startup. -/
theorem executes {wkl : Bool} {pass : Pass} {p : Input} {c : Program}
    (h : compile wkl pass p = some c) (f : Cache.Stream) (startup : Nat) :
    Scheduled.Executes p.1 c.2 f startup := by
  obtain ⟨_,same,total⟩ := output wkl pass p c h
  rw [same] at total
  exact Scheduled.executes p.1 c.2 f startup (total f)

/-- A fixed startup and the entire scheduled computation fit below
ω^ω. This gives no claim that the checked outputs exhaust it. -/
theorem bounds {wkl : Bool} {pass : Pass} {p : Input} {c : Program}
    (h : compile wkl pass p = some c) (startup : Nat) :
    let P := Scheduled.Board.schedule (Nat × Cache.Store)
    let x := Countdown.Schedule.launch (Scheduled.launch p.1 c.2) startup
    P.promptRank (Scheduled.launch c.1 c.2) ≤ P.rank x ∧
      P.rank x < Ordinal.omega0 ^ Ordinal.omega0 := by
  obtain ⟨_,same,_⟩ := output wkl pass p c h
  rw [same]
  exact Scheduled.launch_bounds p.1 c.2 startup


/-! ## A partial pass recognizing decreases of a unary PR measure

The checked Hilbert certificate is used for admission. This pass finds
the measure in the predicate syntax and builds a fresh small induction.
It does not normalize the supplied proof. In particular a different
predicate computing the same relation need not match this pattern.
-/
namespace Measure
open Aperture.Graded.PrimitiveDescent.Index (serialFast serialFast_eq serial_inj)

/-- Project a proposed measure from the comparison's first argument.
No property of the other arguments is assumed at this stage. -/
def hint (p : PR 2) : PR 1 :=
  match p with
  | .comp (m := 3) _ xs =>
    match xs 0 with
    | .comp (m := 2) _ ys =>
      match ys 0 with
      | .comp (m := 1) m _ => m
      | _ => .zero
    | _ => .zero
  | _ => .zero

theorem recover (m : PR 1) : hint (Small.below m) = m := rfl

/-- Check *all* of the syntax at fixed arity before using the hint. -/
def pass : Pass := fun p =>
  let m := hint p.1
  if h : serialFast (Small.below m) = serialFast p.1 then
    some ((serial_inj (Small.below m) p.1 (by simpa only [serialFast_eq] using h)) ▸ Small.descent m)
  else none

theorem passExact (p : Input) :
    (pass p).isSome = true ↔ ∃ m, p.1 = Small.below m := by
  unfold pass
  dsimp only
  split
  · rename_i h
    simp only [serialFast_eq] at h
    exact ⟨fun _ => ⟨_, (serial_inj _ _ h).symm⟩,fun _ => rfl⟩
  · rename_i h
    refine ⟨fun e => by contradiction, ?_⟩
    rintro ⟨m,e⟩
    exact False.elim (h (by rw [e,recover]))

def admitted (wkl : Bool) (p : Input) :=
  accepted wkl p ∧ ∃ m, p.1 = Small.below m

theorem domain (wkl : Bool) :
    Capability.Reduction.CompilerExactDomain (admitted wkl) (compile wkl pass) :=
  fun p => (success wkl pass p).trans (and_congr_right fun _ => passExact p)

theorem correct (wkl : Bool) :
    Capability.Reduction.CompilerOutputSound (valid wkl) (compile wkl pass) :=
  output wkl pass

def reader (wkl : Bool) :
    CheckedCompiler Input (fun _ => Program) (admitted wkl) (valid wkl) :=
  ⟨compile wkl pass, domain wkl, correct wkl⟩

theorem total {wkl : Bool} {p : Input} (h : admitted wkl p) :
    ∃ c, compile wkl pass p = some c ∧
      ∀ f startup, Scheduled.Executes p.1 c.2 f startup := by
  obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp ((domain wkl p).mpr h)
  exact ⟨c,e,executes e⟩

end Measure
end Ground.Source

import OrdinalAnalysisAdaptersTransfer436.StockScopes
import OrdinalAnalysisAdaptersTransfer436.StockDriver
import OrdinalAnalysisAdaptersTransfer436.NativeCompilation
import OrdinalAnalysisAdaptersTransfer436.LazyCompilation
import OrdinalAnalysisAdaptersTransfer436.ReadingGame

/-!
# Execution and strategy contracts for the three finite-order analyses

Search terms · Stock support trimming | labeled machine | native replies |
CRel | descending stream | finite batch | singleton optimality

The external source at grade g has ceiling g+2. The runtime laws concern
the whole tagged machine, including other ceilings. The source translation
selects the actual slice of this interface used from the specified ceiling.
A separate scope keeps the lazy machine's typed jobs distinct from the
Stock image. Nothing here asserts an ordinal calibration for the theory.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.Execution
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Operational
open OrdinalAnalysis.Capability.Reduction

inductive Lane where
  | clock | laver | collapse

def key (l : Lane) (g : Nat) : Adapters.AdapterKey :=
  ⟨"Z_" ++ toString (g + 2), match l with
    | .clock => "graded raw reader"
    | .laver => "native selected reader"
    | .collapse => "lazy CPS reader", none⟩

structure Port where
  sig : Signature
  target : Target sig
  machine : Machine sig

structure Source extends Port where
  fixed : TransportSource sig
  tag : SourceTranslation fixed
  fragment : fixed.Proof → sig.Program → Prop

open Z3Source Aperture.Tier Aperture.Tier.Source.Target in
def rawBound (g : Nat) (p : StockReader.Request) (result : Option StockReader.Image) :=
  ∃ b, result = some b ∧ b.grade ≤ max 1 g ∧ b.grade ≤ ceiling (Support.level p.2)

open FlatBH.GeneralProof Z3Source FiniteTrace
  Aperture.Tier Aperture.Tier.Native Aperture.Tier.Native.Ask Aperture.Tier.Source in
def lazyBounded (g : Nat) (p : Pf × Fm) (result : Option Aperture.Pure.S) :=
  ∃ i : Input (StockReader.trim g p.1),
    i.proof = p.1 ∧ i.conclusion = p.2 ∧ result = some (sourceProgram i) ∧
    OperatorCertificate.actualGrade (operator i) ≤ g ∧
    OperatorCertificate.actualGrade (operator i) ≤ Support.level p.1 - 2 ∧
    ordinalValid (StockReader.trim g p.1 - 2) (lazyBound i) = true

def source (l : Lane) (g : Nat) : Source :=
  match l with
  | .clock => ⟨⟨_, StockReader.goal, StockReader.reader⟩,
      StockReader.fixed g, StockReader.tag g, rawBound g⟩
  | .laver => ⟨⟨_, NativeCompilation.goal, NativeCompilation.reader⟩,
      NativeCompilation.fixed g, NativeCompilation.tag g, NativeCompilation.restricted g⟩
  | .collapse => ⟨⟨_, LazyCompilation.target, LazyCompilation.machine⟩,
      LazyCompilation.fixed g, LazyCompilation.trim g, lazyBounded g⟩

abbrev Site := Scope Source (Σ α : Type, α → Prop) Unmeasured
def site (l : Lane) (g : Nat) : Site :=
  let r := source l g
  ⟨.component (.ofCalculus (Stock.stock (g + 2))), r, ⟨_, r.fixed.admitted⟩,
    .unmeasured, .host, none⟩

abbrev MachineLaw := {σ : Signature} → Target σ → Machine σ → Prop
abbrev run (C : MachineLaw) (s : Site) := C s.presentation.target s.presentation.machine
abbrev Preserved : MachineLaw := fun _ m => InvariantPreservation m
abbrev Valid : MachineLaw := fun _ m => ValidityPreservation m
abbrev Mapped (s : Site) := SourceAdmissionPreserved s.presentation.fixed
  s.presentation.target s.presentation.tag
abbrev Reflected (s : Site) := SourceAdmissionReflected s.presentation.fixed
  s.presentation.target s.presentation.tag
abbrev Commutes (s : Site) := SourceInferenceCommutes s.presentation.fixed
  s.presentation.target s.presentation.tag

variable (l : Lane) (g : Nat)
abbrev Installed (C : Site → Prop) := At (site l g) (key l g) (Fixed (site l g) C)

private theorem pick {C : Site → Prop}
    (clock : C (site .clock g)) (laver : C (site .laver g)) (collapse : C (site .collapse g)) :
    C (site l g) := by
  cases l <;> assumption

instance compiledTyping : Installed l g (run CompiledTyping) :=
  install _ _ _ (pick l g (C := run CompiledTyping)
    StockReader.compiledTyping NativeCompilation.compiledTyping LazyCompilation.compiledTyping)
instance compiledEntry : Installed l g (run CompiledEntry) :=
  install _ _ _ (pick l g (C := run CompiledEntry)
    StockReader.compiledEntry NativeCompilation.compiledEntry LazyCompilation.compiledEntry)
instance starts : Installed l g (run InitialInvariant) :=
  install _ _ _ (pick l g (C := run InitialInvariant)
    StockReader.starts NativeCompilation.starts LazyCompilation.initial)
instance initialValid : Installed l g (run InitialValidity) :=
  install _ _ _ (pick l g (C := run InitialValidity)
    StockReader.initialValid NativeCompilation.initialValid LazyCompilation.initialValid)
instance keepsInvariant : Installed l g (run Preserved) :=
  install _ _ _ (pick l g (C := run Preserved)
    StockReader.keepsInvariant NativeCompilation.keepsInvariant LazyCompilation.preserved)
instance keepsValid : Installed l g (run Valid) :=
  install _ _ _ (pick l g (C := run Valid)
    StockReader.keepsValid NativeCompilation.keepsValid LazyCompilation.keepsValid)
instance belongs : Installed l g (run RuntimeCorrespondence) :=
  install _ _ _ (pick l g (C := run RuntimeCorrespondence)
    StockReader.belongs NativeCompilation.belongs LazyCompilation.belongs)
instance forward : Installed l g (run StepSimulationForward) :=
  install _ _ _ (pick l g (C := run StepSimulationForward)
    StockReader.forward NativeCompilation.forward LazyCompilation.forward)
instance complete : Installed l g (run StepSimulationComplete) :=
  install _ _ _ (pick l g (C := run StepSimulationComplete)
    StockReader.complete NativeCompilation.complete LazyCompilation.complete)
instance progress : Installed l g (run RuntimeProgress) :=
  install _ _ _ (pick l g (C := run RuntimeProgress)
    StockReader.progress NativeCompilation.progress LazyCompilation.progress)
instance preserves : Installed l g Mapped :=
  install _ _ _ (pick l g (C := Mapped)
    (StockReader.preserves g) (NativeCompilation.preserves g) (LazyCompilation.preserves g))
instance reflects : Installed l g Reflected :=
  install _ _ _ (pick l g (C := Reflected)
    (StockReader.reflects g) (NativeCompilation.reflects g) (LazyCompilation.reflects g))
instance inference : Installed l g Commutes :=
  install _ _ _ (pick l g (C := Commutes)
    (StockReader.inference g) (NativeCompilation.inference g) (LazyCompilation.commutes g))

/-- All closed well-typed lazy jobs, including a reachable draw, form
the collapse reply benchmark. No assertion that the Stock compiler
can emit every job or reach a draw is needed. -/
abbrev ReplySite := Scope Port (Σ α : Type, α → Prop) Unmeasured
def replies : ReplySite :=
  match l with
  | .collapse => ⟨.benchmark,
      ⟨_, LazyCompilation.Component.native, LazyCompilation.Component.runtime⟩,
      ⟨_, LazyCompilation.Component.native.source⟩, .unmeasured, .host, none⟩
  | .clock | .laver =>
      let s := site l g
      ⟨s.subject, s.presentation.toPort, s.admitted, .unmeasured, .host, none⟩

abbrev reply (C : MachineLaw) (s : ReplySite) := C s.presentation.target s.presentation.machine
abbrev RepliesFor (C : MachineLaw) :=
  At (replies l g) (key l g) (Fixed (replies l g) (reply C))

private theorem pickReply {C : MachineLaw}
    (clock : reply C (replies .clock g)) (laver : reply C (replies .laver g))
    (collapse : reply C (replies .collapse g)) : reply C (replies l g) := by
  cases l <;> assumption

instance nextPort : RepliesFor l g ReplyAtWaitingPort :=
  install _ _ _ (pickReply l g (C := ReplyAtWaitingPort)
    StockReader.nextPort NativeCompilation.nextPort LazyCompilation.Component.atPort)
instance owns : RepliesFor l g ReplyOwnership :=
  install _ _ _ (pickReply l g (C := ReplyOwnership)
    StockReader.owns NativeCompilation.owns LazyCompilation.Component.owns)
instance legal : RepliesFor l g ReplyLegality :=
  install _ _ _ (pickReply l g (C := ReplyLegality)
    StockReader.legal NativeCompilation.legal LazyCompilation.Component.replyLegal)
instance fresh : RepliesFor l g ReplyFreshness :=
  install _ _ _ (pickReply l g (C := ReplyFreshness)
    StockReader.fresh NativeCompilation.fresh LazyCompilation.Component.fresh)
instance consumes : RepliesFor l g ReplyConsumption :=
  install _ _ _ (pickReply l g (C := ReplyConsumption)
    StockReader.consumes NativeCompilation.consumes LazyCompilation.Component.consumed)
instance monotone : RepliesFor l g ConsumptionMonotone :=
  install _ _ _ (pickReply l g (C := ConsumptionMonotone)
    StockReader.monotone NativeCompilation.monotone LazyCompilation.Component.monotone)
instance allAnswers : RepliesFor l g EveryLegalReply :=
  install _ _ _ (pickReply l g (C := EveryLegalReply)
    StockReader.allAnswers NativeCompilation.allAnswers LazyCompilation.Component.allAnswers)

abbrev Bounded (s : Site) := FragmentPreservingCompilation s.presentation.fixed
  s.presentation.machine s.presentation.tag s.presentation.fragment

instance restricts : Installed l g Bounded :=
  install _ _ _ (pick l g (C := Bounded)
    (StockReader.restricts g) (NativeCompilation.restricts g) (LazyCompilation.fragment g))

abbrev Accessible (_ : Site) := ∀ p, StockReader.admitted p →
  Capability.Reduction.RootedAccessibility NativeCompilation.stepRel (NativeCompilation.reader.init p)
instance nativeLaunch : Installed .laver g Accessible :=
  install _ _ _ NativeCompilation.accessible

/-- The lazy front end parses a tagged proof with a singleton conclusion.
Its dependent result precedes erasure to a CPS program. -/
structure FrontEnd where
  input : Type
  output : input → Type
  accepted : input → Prop
  valid : (p : input) → output p → Prop
  parse : (p : input) → Option (output p)

def parser : FrontEnd :=
  match l with
  | .clock => ⟨_, _, StockReader.admitted, StockReader.Valid, StockReader.compile⟩
  | .laver => ⟨_, _, StockReader.admitted, NativeCompilation.Valid, NativeCompilation.compile⟩
  | .collapse => ⟨_, _, LazyCompilation.admitted, LazyCompilation.validOutput, LazyCompilation.parse⟩

abbrev ParseSite := Scope FrontEnd (Σ α : Type, α → Prop) Unmeasured
def parsing : ParseSite :=
  ⟨(site l g).subject, parser l, (site l g).admitted, .unmeasured, .host, none⟩

abbrev Domain (s : ParseSite) :=
  CompilerExactDomain s.presentation.accepted s.presentation.parse
abbrev Sound (s : ParseSite) :=
  CompilerOutputSound s.presentation.valid s.presentation.parse

instance domain : At (parsing l g) (key l g) (Fixed (parsing l g) Domain) := by
  apply install
  cases l
  · exact StockReader.domain
  · exact NativeCompilation.domain
  · exact LazyCompilation.domain

instance sound : At (parsing l g) (key l g) (Fixed (parsing l g) Sound) := by
  apply install
  cases l
  · exact StockReader.sound
  · exact NativeCompilation.sound
  · exact LazyCompilation.sound

/-- At the external ceiling, acceptance is exact after support trimming.
The two implications are read from the chosen dictionaries. -/
theorem admissionAt (p : (site l g).admitted.1) :
    (site l g).presentation.target.source ((site l g).presentation.tag.proof p) ↔
    (site l g).admitted.2 p :=
  ⟨Scoped.read (site l g) (key l g) Reflected p, Scoped.read (site l g) (key l g) Mapped p⟩

def tagged (p : (parsing l g).admitted.1) : (parser l).input := by
  cases l
  · exact (StockReader.tag g).proof p
  · exact (NativeCompilation.tag g).proof p
  · exact (LazyCompilation.trim g).proof p

/-- The parser sees exactly the requests admitted by the fixed source,
including rejection on malformed requests. -/
theorem parserDomain (p : (parsing l g).admitted.1) :
    ((parser l).parse (tagged l g p)).isSome = true ↔ (parsing l g).admitted.2 p := by
  refine (Scoped.read (parsing l g) (key l g) Domain (tagged l g p)).trans ?_
  cases l
  · exact admissionAt .clock g p
  · exact admissionAt .laver g p
  · exact admissionAt .collapse g p

/-- Both sides of the domain test occur at every ceiling. -/
theorem parserAccepts (l : Lane) (g : Nat) :
    ∃ (p : (parsing l g).admitted.1) (x : (parser l).output (tagged l g p)),
      (parsing l g).admitted.2 p ∧
      (parser l).parse (tagged l g p) = some x ∧ (parser l).valid (tagged l g p) x := by
  obtain ⟨p, _, ok, _⟩ := (site l g).presentation.fixed.ordinaryWitness
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp ((parserDomain l g p).mpr ok)
  exact ⟨p, x, ok, hx, (Scoped.read (parsing l g) (key l g) Sound) _ x hx⟩

theorem parserRejects (l : Lane) (g : Nat) : ∃ p, (parser l).parse (tagged l g p) = none := by
  suffices h : ∃ p, ¬ (parsing l g).admitted.2 p by
    obtain ⟨p, np⟩ := h
    refine ⟨p, ?_⟩
    cases h : (parser l).parse (tagged l g p) with
    | none => rfl
    | some x => exact False.elim (np ((parserDomain l g p).mp (by rw [h]; rfl)))
  cases l
  · exact ⟨(.zero, .botL), by intro h; cases h⟩
  · exact ⟨(.zero, .botL), by intro h; cases h⟩
  · exact ⟨(.botL, .bot), by intro h; cases h⟩

theorem noJobRelabel (C : MachineLaw) :
    ¬ Nonempty (At { replies .collapse g with subject := (site .collapse g).subject }
      (key .collapse g) (Fixed (replies .collapse g) (reply C))) := by
  apply no_relabel
  intro e
  have h : Subject.benchmark = .component (.ofCalculus (Stock.stock (g + 2))) :=
    congrArg Scope.subject e
  cases h

/-! ## Paired contradiction driver common to the three analyses

The paired input admits proofs of any sequent. The contradiction clause
is specifically the false singleton. The iteration equality covers
initialization only, with no external replies or descent claim.
-/
namespace Paired
open StockDriver
abbrev Input := Scope (Target sig × Machine sig × SourceTranslation (fixed g))
  ((fixed g).Proof → Prop) Unmeasured
def request : Input g :=
  ⟨.component (.ofCalculus (Stock.stock (g + 2))), ⟨target, driver, pack g⟩,
    (fixed g).admitted, .unmeasured, .host, none⟩
def pairedKey : Adapters.AdapterKey :=
  ⟨"Z_" ++ toString (g + 2), "Stock paired contradiction driver", none⟩
abbrev Has (C : Input g → Prop) := At (request g) (pairedKey g) (Fixed (request g) C)
abbrev Accepted (s : Input g) := ContradictionAdmission s.presentation.1
abbrev Initialize (s : Input g) := DriverInitialization s.presentation.2.1 choose
abbrev Injective (s : Input g) := SourceJudgmentInjective (fixed g) s.presentation.2.2
abbrev Preserves (s : Input g) :=
  SourceContradictionPreserved (fixed g) s.presentation.1 s.presentation.2.2

instance accepted : Has g (Accepted g) := install _ _ _ contradictionAdmission
instance initialized : Has g (Initialize g) := install _ _ _ initialization
instance injects : Has g (Injective g) := install _ _ _ (injective g)
instance preservesBad : Has g (Preserves g) := install _ _ _ (bad_preserved g)
end Paired

/-! ## Information game at a fixed proof of a binary strict linear comparison

The root value is a **minimum** over correct strategies. It is neither an
upper bound for every strategy nor a theory norm. Both cost models count
one unit per request, regardless of the number of entries in the batch.
-/
noncomputable section
namespace Information
attribute [local instance] ReadingGame.orderWellOrder
open Aperture.Levels ReadingGame OrdinalAnalysisMathlib.ReadingRanks
open OrdinalAnalysis.Capability.Strategy

variable (i : Present (g + 2))
structure Cost where
  rank : (game i).Strategy → (game i).Transcript → Ordinal.{0}
  minimum : Ordinal.{0}

abbrev GameSite := Scope (Present (g + 2)) ((game i).Strategy → Prop) (Cost g i)
def batches : GameSite g i :=
  ⟨.component (.ofCalculus (Stock.stock (g + 2))), i, (game i).Correct,
    ⟨strategyRank (order i).lt, 1 + Ordinal.type (order i).lt / Ordinal.omega0⟩, .host, none⟩
def singles : GameSite g i :=
  { batches g i with
    admitted := fun s => (game i).Correct s ∧ SingleAdversary.Single s
    measurement := ⟨strategyRank (order i).lt,
      Ordinal.omega0 + (Ordinal.type (order i).lt / Ordinal.omega0 - 1)⟩ }

def gameKey : Adapters.AdapterKey := ⟨"Z_" ++ toString (g + 2), "Stock failed-edge game", none⟩

abbrev WF (_ : GameSite g i) := AllCorrectStrategyTreesWF (game i)
abbrev Exact (s : GameSite g i) :=
  ExactStrategyRankRecursion (game i) (· ≤ ·) Order.succ s.measurement.rank
abbrev Ranked (s : GameSite g i) :=
  StrategyRanks (game i) (· ≤ ·) Order.succ s.measurement.rank
abbrev Best (_ : GameSite g i) :=
  StrategyOptimality (game i) (· ≤ ·) Order.succ (strategyRank (order i).lt) (ranks i)
abbrev One (_ : GameSite g i) :=
  RestrictedStrategyOptimality (game i) (· ≤ ·) Order.succ (strategyRank (order i).lt)
    (ranks i) SingleAdversary.Single
abbrev Lower (s : GameSite g i) :=
  StrategyLowerBound (game i) (· ≤ ·) s.measurement.rank (batch i).strategy
abbrev Answers (_ : GameSite g i) := StrategyAnswersCorrectly (game i) (batch i).strategy
abbrev Stops (_ : GameSite g i) := StrategyTerminates (game i) (batch i).strategy

abbrev Has (C : GameSite g i → Sort _) :=
  At (batches g i) (gameKey g) (Fixed (batches g i) C)
instance wf : Has g i (WF g i) := install _ _ _ (wellFounded i)
instance exactRank : Has g i (Exact g i) := install _ _ _ (recursion i)
instance ranked : Has g i (Ranked g i) := install _ _ _ (ranks i)
instance best : Has g i (Best g i) := install _ _ _ (batch i)
instance one : At (singles g i) (gameKey g) (Fixed (singles g i) (One g i)) :=
  install _ _ _ (single i)
instance minBound : Has g i (Lower g i) := install _ _ _ (lower i)
instance answersCorrect : Has g i (Answers g i) := install _ _ _ (answers i)
instance stops : Has g i (Stops g i) := install _ _ _ (terminates i)

theorem batchMinimum :
    let s := Scoped.read (batches g i) (gameKey g) (Best g i)
    (batches g i).measurement.rank s.strategy [] = (batches g i).measurement.minimum :=
  batchRank i

theorem singleMinimum :
    let s := Scoped.read (singles g i) (gameKey g) (One g i)
    (singles g i).measurement.rank s.strategy [] = (singles g i).measurement.minimum :=
  singleRank i

end Information
end
end OrdinalAnalysisAdapters.Execution

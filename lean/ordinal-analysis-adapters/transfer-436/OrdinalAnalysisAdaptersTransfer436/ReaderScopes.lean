import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.ScheduledRanks
import OrdinalAnalysisAdaptersTransfer436.TupleProofs

/-!
# Restricted proof sources and independent bounded-loop benchmarks

Search terms · full standard model | RCA₀ | WKL₀ | chronological reader |
bounded registers | tuple comparisons | free script | instruction rank

The source dictionaries quantify over the actual restricted calculi. The
strategy dictionaries start with accepted descent certificates and concern
an information game. The measured dictionaries concern explicit families of
scripts and programs, with no predicate of Hilbert proof admission.
-/
set_option autoImplicit false

namespace Ground.ReaderScopes
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Chronological
open OrdinalAnalysisAdaptersRCA0WKL0436.Certificates (calculus presentation theoryName)
open L2Logic L2Logic.L2 Aperture.Bridge

/-! ## Full-set soundness -/

def key (wkl : Bool) : Adapters.AdapterKey :=
  ⟨theoryName wkl, "restricted Hilbert and chronological first failure", none⟩

structure Interpretation where
  wkl : Bool
  model : CalculusSemantics (calculus wkl)

abbrev ProofScope := Scope Interpretation (ACA0.Certificate → Form → Prop) Unmeasured

def proofs (wkl : Bool) : ProofScope :=
  ⟨.theory (presentation wkl), ⟨wkl, Source.fullModel wkl⟩, RCA0.Accepts wkl,
    .unmeasured, .host, none⟩

abbrev Explicit (s : ProofScope) :=
  Capability.Derivation.SemanticSoundness (calculus s.presentation.wkl)
    s.presentation.model (fun _ => True)

abbrev Implicit (s : ProofScope) :=
  Capability.Derivation.ImplicitObjectSoundness (presentation s.presentation.wkl) SentenceTrue

instance explicitProofs (wkl : Bool) : At (proofs wkl) (key wkl) (Fixed (proofs wkl) Explicit) :=
  install _ _ _ (Source.semanticSoundness wkl)

instance implicitProofs (wkl : Bool) : At (proofs wkl) (key wkl) (Fixed (proofs wkl) Implicit) :=
  install _ _ _ (Source.implicitSoundness wkl)

theorem sound (wkl : Bool) :
    Capability.Derivation.SemanticSoundness (calculus wkl) (Source.fullModel wkl) (fun _ => True) :=
  Scoped.read (proofs wkl) (key wkl) Explicit

theorem derives (wkl : Bool) :
    Capability.Derivation.ImplicitObjectSoundness (presentation wkl) SentenceTrue :=
  Scoped.read (proofs wkl) (key wkl) Implicit

/-- Reusing the WKL certificate dictionary at the RCA scope fails on a
particular extra-axiom leaf, irrespective of how the key is labelled. -/
theorem noWKLLeaf (k : Adapters.AdapterKey) :
    ¬ Nonempty (At (proofs false) k (Fixed (proofs true) Explicit)) := by
  apply no_relabel
  intro e
  have h : (proofs true).admitted (.extra WKL0.sentence) WKL0.sentence :=
    (RCA0.checkExact _ _ _).mp (by decide)
  rw [e] at h
  exact Bool.false_ne_true ((RCA0.checkExact false _ _).mpr h)

/-! ## Syntax and strategy -/

def statements (wkl : Bool) : Scope (PR 2 → Form) Type Unmeasured :=
  ⟨.component (presentation wkl), Source.sentence, PR 2, .unmeasured, .host, none⟩

abbrev Meaning (p : PR 2) (s : Scope (PR 2 → Form) Type Unmeasured) :=
  Capability.Justification.FormulaMeaning SentenceTrue (s.presentation p)
    (∀ f, ∃ i, Source.failure p f i)

instance denotes (wkl : Bool) (p : PR 2) :
    At (statements wkl) (key wkl) (Fixed (statements wkl) (Meaning p)) :=
  install _ _ _ (Source.sentenceMeaning p)

theorem meaning (wkl : Bool) (p : PR 2) :
    Capability.Justification.FormulaMeaning SentenceTrue (Source.sentence p)
      (∀ f, ∃ i, Source.failure p f i) :=
  Scoped.read (statements wkl) (key wkl) (Meaning p)

abbrev GameScope := Scope (PR 2 → Cache.Test) (Source.Input → Prop) Unmeasured

def games (wkl : Bool) : GameScope :=
  ⟨.component (presentation wkl), test, Source.accepted wkl, .unmeasured, .host, none⟩

abbrev Terminates (s : GameScope) :=
  ∀ p, s.admitted p →
    Capability.Strategy.StrategyTerminates (problem (Cache.edge (s.presentation p.1)))
      (strategy (Cache.edge (s.presentation p.1)))

abbrev Answers (s : GameScope) :=
  ∀ p, s.admitted p →
    Capability.Strategy.StrategyAnswersCorrectly (problem (Cache.edge (s.presentation p.1)))
      (strategy (Cache.edge (s.presentation p.1)))

instance gameTermination (wkl : Bool) :
    At (games wkl) (key wkl) (Fixed (games wkl) Terminates) :=
  install _ _ _ (fun _ h => Source.strategyTerminates h)

instance gameAnswers (wkl : Bool) :
    At (games wkl) (key wkl) (Fixed (games wkl) Answers) :=
  install _ _ _ (fun _ h => Source.strategyAnswers h)

theorem terminates (wkl : Bool) (p : Source.Input) (h : Source.accepted wkl p) :
    Capability.Strategy.StrategyTerminates (problem (Cache.edge (test p.1)))
      (strategy (Cache.edge (test p.1))) :=
  Scoped.read (games wkl) (key wkl) Terminates p h

theorem answers (wkl : Bool) (p : Source.Input) (h : Source.accepted wkl p) :
    Capability.Strategy.StrategyAnswersCorrectly (problem (Cache.edge (test p.1)))
      (strategy (Cache.edge (test p.1))) :=
  Scoped.read (games wkl) (key wkl) Answers p h

open RCA0.Context in
/-- One literal Hilbert tree works under either axiom guard. For the
empty comparison the generated graph asks for 0 = 1, which fails by
the successor axiom. The information games thus have an admitted input,
independently of any claim about tuple descent at positive dimension. -/
theorem nonemptyGames :
    ∃ c : ACA0.Certificate, ∀ wkl : Bool, (games wkl).admitted (.zero,c) := by
  have reject : RCA0.Derives false (.imp (.eq .zero (.succ .zero)) TupleProofs.lt) := by
    apply introImp (Γ := [])
    have neq : D [.eq .zero (.succ .zero)] (.neg (.eq (.succ .zero) .zero)) :=
      lift (.ax (.pa1 .zero) trivial trivial)
    exact mp (mp ((under _).ex_falso _ _) neq) (eqSymm (hyp List.mem_cons_self))
  obtain ⟨c,rca,wkl⟩ := TupleProofs.graphCheck .zero reject
  refine ⟨c,?_⟩
  intro b
  apply (Source.exact b _).mp
  cases b
  · exact rca
  · exact wkl

/-! ## Supremum benchmarks -/

noncomputable section
open scoped Ordinal
open Scheduled.Ranks

def benchmarkKey : Adapters.AdapterKey :=
  ⟨"benchmark", "bounded-loop scripts and explicit tuple readers", none⟩

/-- The free prompt tree permits all private digits, including every
loop count. Only singleton launches of nonempty scripts are measured. -/
def scripts :=
  Scope.measured .benchmark Free.Step
    ⟨(· ≤ ·), fun s : Free.Script => WellFounded.rank Free.Step [s], ω ^ ω⟩ .host none

instance freeCalibration : At scripts benchmarkKey (Fixed scripts Supremum) :=
  install _ _ _ ⟨Free.sharp⟩

theorem freeSupremum :
    Capability.Calibration.SupremumCalibration (· ≤ ·)
      (fun s : Free.Script => WellFounded.rank Free.Step [s]) (ω ^ ω) :=
  Scoped.read scripts benchmarkKey Supremum

/-- Each n selects the PR comparison on n+1 coordinates and its concrete
bounded reader. The query relation is obtained from completed cache logs. -/
def recorded :=
  Scope.measured .benchmark (Tuple.predicate, Tuple.reader)
    ⟨(· ≤ ·), Tuple.recordedRank, ω ^ ω⟩ .host none

instance recordedCalibration : At recorded benchmarkKey (Fixed recorded Supremum) :=
  install _ _ _ Tuple.calibrated

theorem recordedSupremum :
    Capability.Calibration.SupremumCalibration (· ≤ ·) Tuple.recordedRank (ω ^ ω) :=
  Scoped.read recorded benchmarkKey Supremum

/-- The scheduled strategy exposes fresh queries. Prompts additionally
charge private instructions. Countdown ranks also include forced stretches
and a finite launch delay chosen separately at every dimension. -/
inductive Observation where
  | fresh
  | prompts
  | countdown (startup : Nat → Nat)

def Observation.rank : Observation → Nat → Ordinal.{0}
  | .fresh => tupleFresh
  | .prompts => fun n => prompt (tupleBoard n)
  | .countdown startup => fun n => counted (tupleBoard n) (startup n)

def scheduled (o : Observation) :=
  Scope.measured .benchmark (tupleBoard, o) ⟨(· ≤ ·), o.rank, ω ^ ω⟩ .host none

instance scheduledCalibration (o : Observation) :
    At (scheduled o) benchmarkKey (Fixed (scheduled o) Supremum) := by
  apply install
  cases o with
  | fresh => exact tupleQueries
  | prompts => exact tuplePrompts
  | countdown startup => exact tupleCountdown startup

theorem scheduledSupremum (o : Observation) :
    Capability.Calibration.SupremumCalibration (· ≤ ·) o.rank (ω ^ ω) :=
  Scoped.read (scheduled o) benchmarkKey Supremum

/-- Even a common supremum does not let the scheduler's private
instructions count as fresh answers. -/
theorem distinctObservations :
    ¬ Nonempty (At (scheduled .fresh) benchmarkKey (Fixed (scheduled .prompts) Supremum)) := by
  apply no_relabel
  intro h
  have : Observation.prompts = Observation.fresh :=
    congrArg (fun s => s.presentation.2) h
  cases this

theorem noPromotion (wkl : Bool) (o : Observation) :
    ¬ Nonempty (At { scheduled o with subject := .theory (presentation wkl) }
      benchmarkKey (Fixed (scheduled o) Supremum)) := by
  apply no_relabel
  intro e
  have : Subject.benchmark = .theory (presentation wkl) := congrArg Scope.subject e
  cases this

end
end Ground.ReaderScopes

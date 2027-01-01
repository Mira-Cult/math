import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.BuchholzOperator
import OrdinalAnalysisAdaptersTransfer436.ExponentTransfer
import OrdinalAnalysisAdaptersTransfer436.CollapseTransfer
import FiniteOrderCollapsing.ClockNormality
import OperatorCapabilities
import OrdinalAnalysisAdaptersPAMathlib436.ConventionalCNF

/-!
# Selecting host functors, support maps and embeddings

Search terms · dilator | positive exponent words | Buchholz U | decorated
history | finite probe support | initial embeddings | higher orbit

The three order operators act on arbitrary small strict linear orders.
Their embedding sources differ. The higher operator takes functors as
arguments and uses finite supports on probes for its support laws.
None of these requests asserts an object-language preservation proof.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Operators
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Capability.Operator
open OrdinalAnalysis.BuchholzTail FiniteTrace.ClockNative

def key : Adapters.AdapterKey := ⟨"host operators", "orders and embeddings", none⟩

inductive Family
  | powers (n : Nat)
  | words
  | histories (g : Nat)

def Family.operator : Family → OrderFunctor.{0}
  | .powers n => ExponentTransfer.stage n
  | .words => uFunctor
  | .histories g => clockOperator g

def Family.bundle : (p : Family) → DilatorSpec p.operator
  | .powers n => ExponentTransfer.dilator n
  | .words => BuchholzOperator.dilator
  | .histories g => CollapseOperators.dilator g

abbrev Site := Scope Family (Type 1) Unmeasured
def site (p : Family) : Site := ⟨.benchmark, p, RelationalOrder.{0}, .unmeasured, .host, none⟩

abbrev Op (s : Site) := s.presentation.operator
abbrev Dilation (s : Site) := DilatorSpec (Op s)
abbrev Support (s : Site) := FiniteSupport (Op s)
abbrev Preserves (s : Site) := WellOrderPreservation (Op s)
abbrev Identity (s : Site) := OperatorIdentityLaw (Op s)
abbrev Composition (s : Site) := OperatorCompositionLaw (Op s)
abbrev Natural (s : Site) := OperatorSupportNatural (Op s) s.presentation.bundle.support.support
abbrev Range (s : Site) := OperatorSupportExactRange (Op s) s.presentation.bundle.support.support

variable (p : Family)
instance dilation : At (site p) key (Fixed (site p) Dilation) := install _ _ _ p.bundle
instance finite : At (site p) key (Fixed (site p) Support) := install _ _ _ p.bundle.support
instance preserves : At (site p) key (Fixed (site p) Preserves) := install _ _ _ p.bundle.preserves
instance identity : At (site p) key (Fixed (site p) Identity) :=
  install _ _ _ (identity_ofOrderFunctor p.operator)
instance composition : At (site p) key (Fixed (site p) Composition) :=
  install _ _ _ (composition_ofOrderFunctor p.operator)
instance natural : At (site p) key (Fixed (site p) Natural) :=
  install _ _ _ (natural_ofFiniteSupport p.bundle.support)
instance range : At (site p) key (Fixed (site p) Range) :=
  install _ _ _ (range_ofFiniteSupport p.bundle.support)

theorem supportAgrees :
    Scoped.read (site p) key Support = (Scoped.read (site p) key Dilation).support := rfl

inductive Arrow
  | singleton (n : Nat)
  | atom
  | cutoff (g n : Nat)

def Arrow.source : Arrow → OrderFunctor.{0}
  | .cutoff g n => fixedCutoff g n
  | _ => OrderFunctor.idFunctor

def Arrow.target : Arrow → Family
  | .singleton n => .powers n
  | .atom => .words
  | .cutoff g _ => .histories g

def Arrow.inclusion : (a : Arrow) → FunctorEmbedding a.source a.target.operator
  | .singleton n => ExponentTransfer.marker n
  | .atom => BuchholzOperator.marker
  | .cutoff g n => CollapseTransfer.cut g n

abbrev ArrowSite := Scope Arrow (Type 1) Unmeasured
def arrow (a : Arrow) : ArrowSite := ⟨.benchmark, a, RelationalOrder.{0}, .unmeasured, .host, none⟩
abbrev Embed (s : ArrowSite) :=
  FunctorEmbedding s.presentation.source s.presentation.target.operator
abbrev Commutes (s : ArrowSite) := NaturalFunctorEmbedding s.presentation.inclusion.component

variable (a : Arrow)
instance embed : At (arrow a) key (Fixed (arrow a) Embed) := install _ _ _ a.inclusion
instance commutes : At (arrow a) key (Fixed (arrow a) Commutes) :=
  install _ _ _ (natural_ofFunctorEmbedding a.inclusion)

theorem selectedNatural : NaturalFunctorEmbedding (Scoped.read (arrow a) key Embed).component :=
  Scoped.read (arrow a) key Commutes

/-- Normality is requested only for the positive exponent iterates. -/
abbrev Powers := Scope Nat (Type 1) Unmeasured
def powers (n : Nat) : Powers := ⟨.benchmark, n, RelationalOrder.{0}, .unmeasured, .host, none⟩
abbrev Cut (s : Powers) := NormalSupportCut (ExponentTransfer.stage s.presentation)
  (Scoped.read (site (.powers s.presentation)) key Support)
  (Scoped.read (arrow (.singleton s.presentation)) key Embed)
abbrev Initial (s : Site) := InitialEmbeddingPreservation (Op s)
variable (n : Nat)
instance cut : At (powers n) key (Fixed (powers n) Cut) :=
  install _ _ _ (ExponentTransfer.normal n)
instance initial : At (site (.powers n)) key (Fixed (site (.powers n)) Initial) :=
  install _ _ _ (Scoped.read (powers n) key Cut).initialPreservation

/-- The order operators all have exact finite support. Only the
positive exponent iterates preserve every initial embedding. The
negative cases test the inclusion of the empty order into a singleton. -/
theorem initialExactly : Nonempty (At (site p) key (Fixed (site p) Initial)) ↔
    ∃ m, p = .powers m := by
  constructor
  · rintro ⟨d⟩
    cases p with
    | powers m => exact ⟨m, rfl⟩
    | words => exact (BuchholzOperator.notInitialPreservation d.witness.value).elim
    | histories g => exact (notInitialPreservation g d.witness.value).elim
  · rintro ⟨m, rfl⟩
    exact ⟨initial m⟩

/-! The higher orbit acts on all small functors. For its support
calculus the admitted data are finite supports. Preservation asks that
each input admitting a dilator structure produce another such output. -/
abbrev Higher := Scope Nat (OrderFunctor.{0} → Type 1) Unmeasured
def orbit (g : Nat) : Higher := ⟨.benchmark, g, FiniteSupport, .unmeasured, .host, none⟩
abbrev P (s : Higher) := clockHigherOrbit s.presentation
abbrev Probes (s : Higher) := HigherFiniteSupport (P s) RelationalOrder.finite s.admitted
abbrev ProbeNatural (s : Higher) := HigherSupportNatural (P s) RelationalOrder.finite
    FiniteSupport (CollapseOperators.higherSupport s.presentation).support
abbrev ProbeRange (s : Higher) := HigherSupportExactRange (P s) RelationalOrder.finite
    FiniteSupport (CollapseOperators.higherSupport s.presentation).support
abbrev HigherSite := Scope HigherOperator.{0} (Type 1) Unmeasured
def action (g : Nat) : HigherSite :=
  ⟨.benchmark, clockHigherOrbit g, OrderFunctor.{0}, .unmeasured, .host, none⟩
abbrev HIdentity (s : HigherSite) := HigherOperatorIdentityLaw s.presentation
abbrev HComposition (s : HigherSite) := HigherOperatorCompositionLaw s.presentation
abbrev Preserver := Scope HigherOperator.{0} (OrderFunctor.{0} → Prop) Unmeasured
def dilators (g : Nat) : Preserver :=
  ⟨.benchmark, clockHigherOrbit g, fun D => Nonempty (DilatorSpec D), .unmeasured, .host, none⟩
abbrev HWellOrder (s : Preserver) := HigherWellOrderPreservation s.presentation

variable (g : Nat)
instance probes : At (orbit g) key (Fixed (orbit g) Probes) :=
  install _ _ _ (CollapseOperators.higherSupport g)
instance probeNatural : At (orbit g) key (Fixed (orbit g) ProbeNatural) :=
  install _ _ _ (CollapseOperators.higherSupportNatural g)
instance probeRange : At (orbit g) key (Fixed (orbit g) ProbeRange) :=
  install _ _ _ (CollapseOperators.higherSupportRange g)
instance higherIdentity : At (action g) key (Fixed (action g) HIdentity) :=
  install _ _ _ (CollapseOperators.higherIdentity g)
instance higherComposition : At (action g) key (Fixed (action g) HComposition) :=
  install _ _ _ (CollapseOperators.higherComposition g)
instance higherPreserves : At (dilators g) key (Fixed (dilators g) HWellOrder) :=
  install _ _ _ (CollapseOperators.higherPreserves g)

/-- All three benchmarks supply actual inputs to both higher laws. -/
theorem admitted : Nonempty ((orbit g).admitted p.operator) ∧ (dilators g).admitted p.operator :=
  ⟨⟨Scoped.read (site p) key Support⟩, ⟨Scoped.read (site p) key Dilation⟩⟩

theorem selectedRange : HigherSupportExactRange (P (orbit g)) RelationalOrder.finite
    FiniteSupport (Scoped.read (orbit g) key Probes).support :=
  Scoped.read (orbit g) key ProbeRange

open OrdinalAnalysisAdaptersPAMathlib436.IntrinsicCNF

/-- A syntactic expansion of the two symbols on all partial ground inputs. -/
structure Bases where
  source : FirstOrderOrdinalBasis doubledSignature Ordinal.{0}
  target : FirstOrderOrdinalBasis signature Ordinal.{0}
  preserves : ∀ s, target.sort (doubledSortMap s) = source.sort s

abbrev Ground := Scope Bases (Type 1) Unmeasured
def doubled : Ground :=
  ⟨.benchmark, ⟨doubledBasis, conventionalBasis, fun _ => rfl⟩,
    (Σ f : doubledSignature.Symbol, Fin (doubledSignature.spec f).input.length → Option Ordinal.{0}),
    .unmeasured, .host, none⟩
abbrev Expansion (s : Ground) :=
  GroundBasisExpansion s.presentation.source s.presentation.target doubledSortMap s.presentation.preserves
instance expansion : At doubled key (Fixed doubled Expansion) := install _ _ _ doubledExpansion

end OrdinalAnalysisAdapters.Operators

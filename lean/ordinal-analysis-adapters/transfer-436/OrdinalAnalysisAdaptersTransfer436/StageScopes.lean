import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.BoundedPositions
import OrdinalAnalysisAdaptersTransfer436.RelativeOrders
import OrdinalAnalysisAdaptersTransfer436.HistoryStages
import OrdinalAnalysisAdaptersTransfer436.LimitInstances
import OrdinalAnalysisAdaptersTransfer436.CollapseTransfer
import OrdinalAnalysisAdaptersTransfer436.CollapseProgram

/-!
# Scope of positions, stage norms and host notation transports

Search terms · initial cuts | clock histories | diagonal markers | grade blocks |
predecessor positions | partial successor | finite powers | Buchholz

A selection fixes the notation on which positions are counted. The comparison
order can have different syntax. Its legal names are matched by the specific
isomorphism used in Positions.pair. None of these scopes measures a proof.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Stages
open OrdinalAnalysis OrdinalAnalysis.Positions OrdinalAnalysis.Positions.Bounded
open OrdinalAnalysis.Scoped OrdinalAnalysis.Capability

structure Selection where
  source : Presentation
  key : Adapters.AdapterKey

namespace Selection
variable (p : Selection)
abbrev N := p.source.names

/-- Exact predecessor rank on every legal name. The partial successor
uses ordinal enumeration, without a claim of effective realization. -/
abbrev Positions := Scope (p.N.order.Carrier → Option p.N.order.Carrier)
  Type (Measurement p.N.order.Carrier Ordinal.{0})
def positions : p.Positions :=
  Scope.measured .benchmark p.source.operation.compute
    ⟨(· ≤ ·), position p.N, bound p.source⟩ .host none

abbrev PositionLaw (C : p.Positions → Sort _) := At p.positions p.key (Fixed p.positions C)
abbrev Recursion (s : p.Positions) :=
  Calibration.RankRecursion p.N.order.lt s.measurement.le Order.succ s.measurement.rank
abbrev Successor (s : p.Positions) := Notation.NotationOperation p.N.order s.measurement.rank
  (fun x => Order.succ (s.measurement.rank x)) (fits p.N)
abbrev Domain (s : p.Positions) := Notation.NotationOperationDomain s.presentation (fits p.N)
abbrev Meaning (s : p.Positions) := Notation.NotationOperationValue s.presentation
  s.measurement.rank (fun x => Order.succ (s.measurement.rank x))

instance recursion : p.PositionLaw p.Recursion := install _ _ _ p.source.rank
instance successor : p.PositionLaw p.Successor := install _ _ _ p.source.operation
instance domain : p.PositionLaw p.Domain := install _ _ _ p.source.domain
instance meaning : p.PositionLaw p.Meaning := install _ _ _ p.source.value

/-- Both rank functions count every predecessor in the respective
order. The codomain and comparison map are the ones from
`Positions.pair`, including its decoded Buchholz term orders. -/
abbrev RankMap := Scope (((pair p.source).A → (pair p.source).B) ×
  ((pair p.source).B → Ordinal.{0})) Type (Measurement (pair p.source).A Ordinal.{0})
def paired : p.RankMap :=
  Scope.measured .benchmark ((pair p.source).e, right p.source)
    ⟨(· ≤ ·), left p.source, bound p.source⟩ .host none

abbrev TransportLaw (C : p.RankMap → Prop) := At p.paired p.key (Fixed p.paired C)
abbrev Exact (s : p.RankMap) := Calibration.ExactRankMap s.measurement.le
  s.measurement.rank s.presentation.2 s.presentation.1
abbrev UpperBound (s : p.RankMap) := Calibration.PointwiseRankUpper s.measurement.le
  s.measurement.rank s.presentation.2 s.presentation.1
abbrev LowerBound (s : p.RankMap) := Calibration.PointwiseRankLower s.measurement.le
  s.measurement.rank s.presentation.2 s.presentation.1
abbrev Equivalent (s : p.RankMap) := ∀ a, Calibration.RankEquivalence s.measurement.le
  (s.measurement.rank a) (s.presentation.2 (s.presentation.1 a))

instance exactRanks : p.TransportLaw p.Exact := install _ _ _ (exactMap p.source)
instance upperBound : p.TransportLaw p.UpperBound := install _ _ _ (Positions.upper p.source)
instance lowerBound : p.TransportLaw p.LowerBound := install _ _ _ (Positions.lower p.source)
instance equivalent : p.TransportLaw p.Equivalent := install _ _ _ (equivalence p.source)

/-- Only legal names contribute positions. A rejected name is assigned the
ceiling. Upper and strict are universal in the supplied attainment predicate.
Neither law claims that a program realizes any particular position. -/
abbrev Interval := Scope (p.N.Code → Value p.source) Type
  (Measurement p.N.order.Carrier (Value p.source))
def interval : p.Interval :=
  Scope.measured .benchmark (denote p.source)
    ⟨(· ≤ ·), fun a => denote p.source a.val, top p.source⟩ .host none

abbrev Covered (s : p.Interval) :=
  Calibration.CutExhaustion (· < ·) Eq s.measurement.rank s.measurement.ceiling
abbrev Below (s : p.Interval) :=
  ∀ (S : Operational.Signature) (a : Value p.source → S.Source → Prop),
    Calibration.CalibratedUpperBound p.N.order
      (target p.source (S := S) a) s.presentation
abbrev Strict (s : p.Interval) :=
  ∀ (S : Operational.Signature) (a : Value p.source → S.Source → Prop),
    Calibration.CalibratedStrictMap p.N.order
      (target p.source (S := S) a) s.presentation

instance covered : At p.interval p.key (Fixed p.interval p.Covered) :=
  install _ _ _ (Bounded.range p.source)
instance below : At p.interval p.key (Fixed p.interval p.Below) :=
  install _ _ _ fun S => Bounded.below p.source (S := S)
instance strict : At p.interval p.key (Fixed p.interval p.Strict) :=
  install _ _ _ fun S => Bounded.strict p.source (S := S)


end Selection

inductive Site where
  | clock | marker | collapse (g d : Nat)

namespace Site

def selected : Site → Selection
  | .clock => ⟨.history, ⟨"notation benchmark", "nonempty literal histories", none⟩⟩
  | .marker => ⟨.marker, ⟨"notation benchmark", "diagonal graph marker", none⟩⟩
  | .collapse g d => ⟨.collapse g d, ⟨"notation benchmark", "fixed clock-native marker", none⟩⟩

variable (p : Site)
abbrev N := p.selected.N
abbrev key := p.selected.key
abbrev OrderSite := Scope (OrdinalAnalysis.Order p.N.Code) (p.N.Code → Prop) Unmeasured
def names : p.OrderSite := ⟨.benchmark, p.N.order, p.N.order.legal, .unmeasured, .host, none⟩
abbrev Law (C : p.OrderSite → Prop) := At p.names p.key (Fixed p.names C)
abbrev Irrefl (s : p.OrderSite) := Notation.OrderIrreflexive s.presentation
abbrev Trans (s : p.OrderSite) := Notation.OrderTransitive s.presentation
abbrev Total (s : p.OrderSite) := Notation.OrderComparable s.presentation
abbrev Founded (s : p.OrderSite) := Notation.WellFoundedSpec s.presentation

instance irrefl : p.Law p.Irrefl := install _ _ _ p.selected.source.verified.irrefl
instance trans : p.Law p.Trans := install _ _ _ p.selected.source.verified.trans
instance total : p.Law p.Total := install _ _ _ p.selected.source.verified.total
instance founded : p.Law p.Founded := install _ _ _ p.selected.source.verified.wf

end Site

/- The candidate markers supply the rank family; the ambient legal
order supplies its ceiling. Exhaustion uses their strict lower sets. -/
namespace ClassicalStages
variable (s : NotationStages.System)

def key : Adapters.AdapterKey := ⟨"notation benchmark", "classical increasing cuts", none⟩
abbrev Site := Scope (Nat → s.presentation.Code → Prop) Type (Measurement Nat Ordinal.{0})
local instance : WellOrderedNotation s.presentation := s.ordered
local instance : IsWellOrder s.presentation.order.Carrier s.presentation.order.lt :=
  Positions.wo s.ordered

def stages : Site s := Scope.measured .benchmark s.cut
  ⟨(· ≤ ·), fun n => position s.presentation (s.marker n), Ordinal.type s.presentation.order.lt⟩
  .host none

abbrev Cuts (t : Site s) := Notation.InitialSegmentExhaustion s.presentation.order t.presentation
abbrev Growth (t : Site s) := Calibration.StrictNormGrowth Nat.lt (· < ·) t.measurement.rank

instance cuts : At (stages s) key (Fixed (stages s) (Cuts s)) := install _ _ _ s.cuts
instance growth : At (stages s) key (Fixed (stages s) (Growth s)) := install _ _ _ s.growth
end ClassicalStages

namespace PhysicalStages
open HistoryStages
variable {N : OrdinalNotation.{0}} [w : WellOrderedNotation N]
  (e : RelIso OrdinalAnalysisAdapters436.ClockTransfer.words.lt N.order.lt)

def key : Adapters.AdapterKey := ⟨"notation benchmark", "inclusive leading-digit cuts", none⟩
abbrev Site (N : OrdinalNotation.{0}) :=
  Scope (Nat → N.Code → Prop) Type (Measurement Nat Ordinal.{0})

local instance : IsWellOrder N.order.Carrier N.order.lt := Positions.wo w
def stages : Site N := Scope.measured .benchmark (through e)
  ⟨(· ≤ ·), norm e, Ordinal.type N.order.lt⟩ .host none

abbrev Cuts (N : OrdinalNotation.{0}) (t : Site N) :=
  Notation.InitialSegmentExhaustion N.order t.presentation
abbrev Growth (N : OrdinalNotation.{0}) (t : Site N) :=
  Calibration.StrictNormGrowth Nat.lt (· < ·) t.measurement.rank

instance cuts : At (stages e) key (Fixed (stages e) (Cuts N)) := install _ _ _ (exhaustion e)
instance strict : At (stages e) key (Fixed (stages e) (Growth N)) := install _ _ _ (growth e)

open FiniteTrace.ClockNative
def widthKey : Adapters.AdapterKey := ⟨"notation benchmark", "fixed grade, width cutoffs", none⟩
abbrev WidthSite := Scope Nat Type (Measurement Nat Ordinal.{0})
def widths (g : Nat) : WidthSite :=
  let r := Width.norm g (RelationalOrder.finite 0) (finite_wf 0)
  Scope.measured .benchmark g ⟨(· ≤ ·), r, ⨆ n, r n⟩ .host none

abbrev Increasing (t : WidthSite) := Calibration.StrictNormGrowth Nat.lt (· < ·) t.measurement.rank
instance increasing (g : Nat) : At (widths g) widthKey (Fixed (widths g) Increasing) :=
  install _ _ _ (Width.emptyGrowth g)
end PhysicalStages

open OrdinalAnalysisAdapters.GradedClocks LaverMarkers FiniteTrace.ClockNative
open OrdinalAnalysisAdapters436.ClockTransfer (words)
open Aperture.MarkerAddress (Interface)

/-- Raw Boolean tests, with no claim about a serialized interpreter. -/
inductive Test where
  | clock | marker (M : Interface) (q : Nat) | collapse

namespace Test

def order : Test → OrdinalAnalysis.Order Nat
  | .clock => literalHistories
  | .marker M q => markerOrder M q
  | .collapse => Parity.numericOrder

def ops : (p : Test) → DecisionOps p.order
  | .clock => literalHistoryDecisions
  | .marker M q => markerDecisions M q
  | .collapse => Parity.clockNativeDecision

def key : Adapters.AdapterKey := ⟨"notation benchmark", "Boolean tests", none⟩
variable (p : Test)
abbrev Tests := Scope ((Nat → Bool) × (Nat → Nat → Bool)) (Nat → Prop) Unmeasured
def tests : Tests := ⟨.benchmark, (p.ops.legalCheck, p.ops.lessCheck),
  p.order.legal, .unmeasured, .host, none⟩
abbrev Legal (s : Tests) := Notation.LegalCheckExact p.order s.presentation.1
abbrev Compare (s : Tests) := Notation.ComparisonCheckExact p.order s.presentation.2

instance legal : At p.tests key (Fixed p.tests p.Legal) := install _ _ _ p.ops.legalExact
instance compare : At p.tests key (Fixed p.tests p.Compare) := install _ _ _ p.ops.lessExact
end Test

/-- In the fourth case the domain is the set of reached query ports.
The other three choices use all nonzero limits in their legal orders. -/
inductive LimitsAt where
  | clock | marker (M : Interface) (q : Nat) | collapse (g d : Nat) | ports

namespace LimitsAt
open OrdinalAnalysisAdapters436.ClockTransfer (atPort fundamental)
open LimitSequences

def notationAt : LimitsAt → OrdinalNotation
  | .clock => .ofOrder literalHistories
  | .marker M q => .ofOrder (markerOrder M q)
  | .collapse g d => .ofOrder (fixedMarkerOrder g d)
  | .ports => .ofOrder literalAll

def admitted : (p : LimitsAt) → p.notationAt.order.Carrier → Prop
  | .clock => IsLimit literalHistories
  | .marker M q => IsLimit (markerOrder M q)
  | .collapse g d => IsLimit (fixedMarkerOrder g d)
  | .ports => atPort

def sequence : (p : LimitsAt) → Notation.FundamentalSequence p.notationAt.order p.admitted
  | .clock => Limits.clock
  | .marker M q => Limits.laver M q
  | .collapse g d => Limits.collapse g d
  | .ports => fundamental

def key : Adapters.AdapterKey := ⟨"notation benchmark", "increasing cofinal sequences", none⟩
variable (p : LimitsAt)
abbrev Site := Scope (p.notationAt.order.Carrier → Nat → p.notationAt.order.Carrier)
  (p.notationAt.order.Carrier → Prop) Unmeasured
def limits : p.Site := ⟨.benchmark, p.sequence.sequence, p.admitted, .unmeasured, .host, none⟩
abbrev Sequence (s : p.Site) := Notation.FundamentalSequence p.notationAt.order s.admitted
abbrev Earlier (s : p.Site) := Notation.FundamentalBelow p.notationAt.order s.admitted s.presentation
abbrev Increasing (s : p.Site) := Notation.FundamentalIncreasing p.notationAt.order s.admitted s.presentation
abbrev Approaches (s : p.Site) := Notation.FundamentalCofinal p.notationAt.order s.admitted s.presentation
abbrev Law (C : p.Site → Sort _) := At p.limits key (Fixed p.limits C)

instance sequences : p.Law p.Sequence := install _ _ _ p.sequence
instance earlier : p.Law p.Earlier := install _ _ _ p.sequence.below
instance increasing : p.Law p.Increasing := install _ _ _ p.sequence.increasing
instance approaches : p.Law p.Approaches := install _ _ _ p.sequence.cofinal

theorem selected : (Scoped.read p.limits key p.Sequence).sequence = p.limits.presentation := rfl
end LimitsAt

/-- The image of the raw map is precisely the legal target. -/
inductive ComparisonAt where
  | clock | collapse (g d : Nat)

namespace ComparisonAt
open OrdinalAnalysisAdapters436.ClockTransfer (physical)
def source : ComparisonAt → OrdinalNotation
  | .clock => .ofOrder words
  | .collapse g d => .ofOrder (fixedHistoryOrder g d)

def target : ComparisonAt → OrdinalNotation
  | .clock => .ofOrder literalHistories
  | .collapse g d => .ofOrder (fixedMarkerOrder g d)

def transport : (p : ComparisonAt) → Notation.OrderIsomorphism p.source.order p.target.order
  | .clock => OrdinalAnalysisAdapters436.ClockTransfer.iso
  | .collapse g d => fixedMarkerIso g d

def raw : (p : ComparisonAt) → Notation.OrderEmbedding p.source.order p.target.order
  | .clock => physical
  | .collapse g d => CollapseTransfer.marker g d

def key : Adapters.AdapterKey := ⟨"notation benchmark", "history codes", none⟩
variable (p : ComparisonAt)
abbrev Orders := Scope (OrdinalAnalysis.Order p.source.Code × OrdinalAnalysis.Order p.target.Code)
  (p.source.Code → Prop) Unmeasured
def orders : p.Orders :=
  ⟨.benchmark, (p.source.order,p.target.order), p.source.order.legal, .unmeasured, .host, none⟩

abbrev Law (C : p.Orders → Sort _) := At p.orders key (Fixed p.orders C)
abbrev Isomorphic (s : p.Orders) := Notation.OrderIsomorphism s.presentation.1 s.presentation.2
abbrev RawMap (s : p.Orders) := Notation.OrderEmbedding s.presentation.1 s.presentation.2
abbrev Embeds (s : p.Orders) := Notation.StrictEmbedding s.presentation.1.lt s.presentation.2.lt
abbrev Cofinal (s : p.Orders) := Notation.CofinalEmbedding s.presentation.1.lt s.presentation.2.lt
abbrev ExistsMap (s : p.Orders) :=
  Notation.HostEmbeddingExists s.presentation.1.lt s.presentation.2.lt

instance isomorphic : p.Law p.Isomorphic := install _ _ _ p.transport
instance rawMapLaw : p.Law p.RawMap := install _ _ _ p.raw
instance embedding : p.Law p.Embeds := install _ _ _ p.transport.forward
instance cofinal : p.Law p.Cofinal := install _ _ _ (Notation.cofinal_ofOrderIsomorphism p.transport)
instance hostMap : p.Law p.ExistsMap := install _ _ _ (Notation.hostExists_ofOrderIsomorphism p.transport)

abbrev Embedding := Scope (p.source.order.Carrier → p.target.order.Carrier) Type Unmeasured
def map : p.Embedding :=
  ⟨.benchmark, p.transport.forward.embed, p.source.order.Carrier, .unmeasured, .host, none⟩
abbrev MapLaw (C : p.Embedding → Prop) := At p.map key (Fixed p.map C)
abbrev Injective (s : p.Embedding) := Notation.MapInjective s.presentation
abbrev Unbounded (s : p.Embedding) := Notation.MapCofinal p.target.order.lt s.presentation
abbrev Preserves (s : p.Embedding) :=
  Notation.ComparisonPreserved p.source.order.lt p.target.order.lt s.presentation
abbrev Reflects (s : p.Embedding) :=
  Notation.ComparisonReflected p.source.order.lt p.target.order.lt s.presentation

instance injective : p.MapLaw p.Injective := install _ _ _ p.transport.forward.injective
instance unbounded : p.MapLaw p.Unbounded :=
  install _ _ _ (Notation.cofinal_ofOrderIsomorphism p.transport).cofinal
instance preserves : p.MapLaw p.Preserves :=
  install _ _ _ (Notation.preservation_ofStrictEmbedding p.transport.forward)
instance reflects : p.MapLaw p.Reflects :=
  install _ _ _ (Notation.reflection_ofStrictEmbedding p.transport.forward)

theorem agrees (a : p.source.order.Carrier) :
    (Scoped.read p.orders key p.RawMap).map a.val =
      ((Scoped.read p.orders key p.Isomorphic).forward.embed a).val := by cases p <;> rfl
end ComparisonAt

end OrdinalAnalysisAdapters.Stages

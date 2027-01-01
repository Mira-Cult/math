import VeblenOrdinals.RawNormalization
import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersTransfer436.StageScopes
import OrdinalAnalysisAdaptersPAMathlib436.Fundamental
import OrdinalAnalysisAdaptersBuchholzMathlib436.FreshEffective

/-!
# Classical notations as scoped benchmarks

Search terms · Cantor normal form | Veblen | finite-index Buchholz union |
Bachmann–Howard | serialized comparison | predecessor position |
order isomorphism | legal carrier | notation benchmark

For each notation we fix its two presentations, its published PR
programs, and its independently specified ordinal interval. The rank
on either side counts all predecessors in the legal order. These
queries do not ascribe any ordinal to a proof or to a machine state.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Conventional
open OrdinalAnalysis OrdinalAnalysis.Positions OrdinalAnalysis.Positions.Bounded
open OrdinalAnalysis.Scoped OrdinalAnalysis.Capability
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open OrdinalAnalysisAdaptersPA436 OrdinalAnalysisAdaptersVeblen436
open OrdinalAnalysisAdaptersParameterFree436

/-- Restrict the available presentations to the conventional benchmarks. -/
inductive System where
  | cnf | powers | veblen | union | bh

namespace System
def source : System → Presentation
  | .cnf => .cnf
  | .powers => .powers
  | .veblen => .veblen
  | .union => .union
  | .bh => .bh

def selected (p : System) : OrdinalAnalysisAdapters.Stages.Selection :=
  ⟨p.source,
  ⟨"notation benchmark", match p with
    | .cnf => "CNF below ε₀"
    | .powers => "CNF below ω^ω"
    | .veblen => "Veblen below Γ₀"
    | .union => "Buchholz finite-index union"
    | .bh => "Buchholz cut (2,1)", none⟩⟩

abbrev key (p : System) := p.selected.key

variable (p : System)

abbrev N := p.source.names

@[instance_reducible] def effective : EffectiveWellOrderedNotation p.N abi := by
  cases p with
  | cnf => exact e0Effective
  | powers => exact rca0ProvidesEffective.witness
  | veblen => exact gammaEffective
  | union => exact countableEffective
  | bh => exact OrdinalAnalysisAdaptersParameterFree436.cutEffective 2 1 (by decide)

/- Pair syntax with serialized comparisons for CNF and Veblen.
For the two Buchholz orders the source is already numerical, so the
second presentation consists of the actual decoded terms. -/
open ParameterFreeReaders.Buchholz in
def other : System → OrdinalNotation
  | .cnf => .ofOrder (numeric e0Effective)
  | .powers => .ofOrder (numeric rca0ProvidesEffective.witness)
  | .veblen => .ofOrder (numeric gammaEffective)
  | .union => .ofOrder termOrder
  | .bh => .ofOrder (Code := Term) ⟨fun t => Legal t ∧ LT t (D 0 (B 2 1)), LT⟩

def iso : Notation.OrderIsomorphism p.N.order p.other.order := by
  cases p with
  | cnf => exact numericalIso e0Effective
  | powers => exact numericalIso rca0ProvidesEffective.witness
  | veblen => exact numericalIso gammaEffective
  | union => exact countableIso
  | bh => exact freshIso 1

/-- Total raw forward function, with its agreement proved only on
legal inputs. Buchholz codes are decoded and tree names are encoded. -/
def rawMap : (p : System) → p.N.Code → p.other.Code
  | .cnf => e0Effective.encoding.encode
  | .powers => rca0ProvidesEffective.witness.encoding.encode
  | .veblen => gammaEffective.encoding.encode
  | .union => ParameterFreeReaders.Buchholz.uncode
  | .bh => ParameterFreeReaders.Buchholz.uncode

theorem agrees (a : p.N.order.Carrier) :
    p.rawMap a.val = (p.iso.forward.embed a).val := by cases p <;> rfl

def rawEmbedding : Notation.OrderEmbedding p.N.order p.other.order where
  map := p.rawMap
  legal a ha := by
    rw [p.agrees ⟨a, ha⟩]
    exact (p.iso.forward.embed _).property
  injective a b ha hb h := by
    rw [p.agrees ⟨a, ha⟩, p.agrees ⟨b, hb⟩] at h
    exact congrArg Subtype.val (p.iso.forward.injective _ _ (Subtype.ext h))
  exact a b ha hb := by
    rw [p.agrees ⟨a, ha⟩, p.agrees ⟨b, hb⟩]
    exact (p.iso.forward.exact ⟨a, ha⟩ ⟨b, hb⟩).symm

/-- The unmeasured scope fixes the two actual orders and admits
exactly the legal source names. Only host order content is used. -/
abbrev Orders := Scope (OrdinalAnalysis.Order p.N.Code × OrdinalAnalysis.Order p.other.Code)
  (p.N.Code → Prop) Unmeasured
def orders : p.Orders :=
  ⟨.benchmark, (p.N.order,p.other.order), p.N.order.legal, .unmeasured, .host, none⟩

abbrev Law (C : p.Orders → Sort _) := At p.orders p.key (Fixed p.orders C)
abbrev Irrefl (s : p.Orders) := Notation.OrderIrreflexive s.presentation.1
abbrev Trans (s : p.Orders) := Notation.OrderTransitive s.presentation.1
abbrev Total (s : p.Orders) := Notation.OrderComparable s.presentation.1
abbrev Founded (s : p.Orders) := Notation.WellFoundedSpec s.presentation.1
abbrev Isomorphic (s : p.Orders) := Notation.OrderIsomorphism s.presentation.1 s.presentation.2
abbrev RawMap (s : p.Orders) := Notation.OrderEmbedding s.presentation.1 s.presentation.2
abbrev Embeds (s : p.Orders) := Notation.StrictEmbedding s.presentation.1.lt s.presentation.2.lt
abbrev Cofinal (s : p.Orders) := Notation.CofinalEmbedding s.presentation.1.lt s.presentation.2.lt
abbrev ExistsMap (s : p.Orders) :=
  Notation.HostEmbeddingExists s.presentation.1.lt s.presentation.2.lt

instance irrefl : p.Law p.Irrefl := install _ _ _ p.source.verified.irrefl
instance trans : p.Law p.Trans := install _ _ _ p.source.verified.trans
instance total : p.Law p.Total := install _ _ _ p.source.verified.total
instance founded : p.Law p.Founded := install _ _ _ p.source.verified.wf
instance isomorphic : p.Law p.Isomorphic := install _ _ _ p.iso
instance rawMapLaw : p.Law p.RawMap := install _ _ _ p.rawEmbedding
instance embedding : p.Law p.Embeds := install _ _ _ p.iso.forward
instance cofinal : p.Law p.Cofinal := install _ _ _ (Notation.cofinal_ofOrderIsomorphism p.iso)
instance hostMap : p.Law p.ExistsMap := install _ _ _ (Notation.hostExists_ofOrderIsomorphism p.iso)

/-- These four laws are about the particular map in the isomorphism. -/
abbrev Embedding := Scope (p.N.order.Carrier → p.other.order.Carrier)
  Type Unmeasured
def transport : p.Embedding :=
  ⟨.benchmark, p.iso.forward.embed, p.N.order.Carrier, .unmeasured, .host, none⟩
abbrev MapLaw (C : p.Embedding → Prop) := At p.transport p.key (Fixed p.transport C)
abbrev Injective (s : p.Embedding) := Notation.MapInjective s.presentation
abbrev Unbounded (s : p.Embedding) := Notation.MapCofinal p.other.order.lt s.presentation
abbrev Preserves (s : p.Embedding) :=
  Notation.ComparisonPreserved p.N.order.lt p.other.order.lt s.presentation
abbrev Reflects (s : p.Embedding) :=
  Notation.ComparisonReflected p.N.order.lt p.other.order.lt s.presentation

instance injective : p.MapLaw p.Injective := install _ _ _ p.iso.forward.injective
instance unbounded : p.MapLaw p.Unbounded :=
  install _ _ _ (Notation.cofinal_ofOrderIsomorphism p.iso).cofinal
instance preserves : p.MapLaw p.Preserves :=
  install _ _ _ (Notation.preservation_ofStrictEmbedding p.iso.forward)
instance reflects : p.MapLaw p.Reflects :=
  install _ _ _ (Notation.reflection_ofStrictEmbedding p.iso.forward)

/-- The published raw decision laws quantify over every natural number.
Their typed projections speak about encoded names and legal pairs. -/
structure CodeData where
  encoding : CodeEncoding p.N.Code
  legalIndex : Nat
  compareIndex : Nat

abbrev Programs := Scope p.CodeData Type Unmeasured
def programs : p.Programs :=
  ⟨.benchmark, ⟨p.effective.encoding, p.effective.decision.legalIndex,
    p.effective.decision.compareIndex⟩, Nat, .unmeasured, .numeric abi, none⟩

abbrev Decision (C : p.Programs → Sort _) := At p.programs p.key (Fixed p.programs C)
abbrev Pairs (_ : p.Programs) := Capability.Realization.PairDecoding abi
abbrev DecisionRaw (s : p.Programs) := Capability.Realization.RawArithmeticDecision
  p.N.order s.presentation.encoding abi pairDecode
abbrev Legal (s : p.Programs) := Capability.Realization.NumericalLegality
  p.N.order s.presentation.encoding abi s.presentation.legalIndex
abbrev Compare (s : p.Programs) := Capability.Realization.NumericalComparison
  p.N.order s.presentation.encoding abi s.presentation.compareIndex
abbrev Recognize (s : p.Programs) := Capability.Realization.PredicateRealization
  abi s.presentation.encoding.encode p.N.order.legal
abbrev Check (s : p.Programs) := Notation.LegalCheckExact p.N.order
  (fun x => abi.denote s.presentation.legalIndex (s.presentation.encoding.encode x) == 1)
abbrev Less (s : p.Programs) := Notation.ComparisonCheckExact p.N.order
  (fun x y => abi.denote s.presentation.compareIndex
    (abi.pairInput (s.presentation.encoding.encode x) (s.presentation.encoding.encode y)) == 1)

instance pairDecoding : p.Decision p.Pairs := install _ _ _ p.effective.pairDecoding
instance raw : p.Decision p.DecisionRaw := by
  apply install
  have h : p.effective.pairDecoding = pairDecode := by cases p <;> rfl
  unfold DecisionRaw
  rw [← h]
  exact p.effective.decision
instance legal : p.Decision p.Legal := install _ _ _ p.effective.decision.toArithmeticDecision.legalPR
instance compare : p.Decision p.Compare :=
  install _ _ _ p.effective.decision.toArithmeticDecision.comparePR
instance recognize : p.Decision p.Recognize :=
  install _ _ _ ⟨_, p.effective.decision.toArithmeticDecision.legalPR⟩
instance check : p.Decision p.Check := install _ _ _ fun x =>
  beq_iff_eq.trans (p.effective.decision.toArithmeticDecision.legalPR.2 x)
instance less : p.Decision p.Less := install _ _ _ fun x y hx hy =>
  beq_iff_eq.trans (p.effective.decision.toArithmeticDecision.comparePR.2 x y hx hy)

/-- The carrier decoder also rejects syntactically well-formed illegal
names. Round-trip and canonicality are extensional host facts. -/
abbrev Codec := Scope (CodeEncoding p.N.order.Carrier) Type Unmeasured
def codec : p.Codec :=
  ⟨.benchmark, p.effective.decision.names, p.N.order.Carrier, .unmeasured, .host, none⟩
abbrev RoundTrip (s : p.Codec) :=
  Capability.Realization.CodecRoundTrip s.presentation.encode s.presentation.decode
abbrev Canonical (s : p.Codec) :=
  Capability.Realization.CodecCanonical s.presentation.encode s.presentation.decode

instance roundTrip : At p.codec p.key (Fixed p.codec p.RoundTrip) :=
  install _ _ _ p.codec.presentation.decodeEncode
instance canonical : At p.codec p.key (Fixed p.codec p.Canonical) :=
  install _ _ _ p.codec.presentation.canonical

open OrdinalAnalysisAdaptersPAMathlib436 OrdinalAnalysisAdaptersBuchholzMathlib436

/-- Retain the exact syntactic limit test of each published sequence. -/
def isLimit : (p : System) → p.N.order.Carrier → Prop
  | .cnf => e0FundamentalTarget.isLimit
  | .powers => rca0FundamentalProfile.target.isLimit
  | .veblen => gammaFundamentalTarget.isLimit
  | .union => countableFundamentalProfile.target.isLimit
  | .bh => kpFundamentalProfile.target.isLimit

def sequence : Notation.FundamentalSequence p.N.order p.isLimit := by
  cases p with
  | cnf => exact e0ProvidesFundamental.witness
  | powers => exact rca0ProvidesFundamental.witness
  | veblen => exact gammaProvidesFundamental.witness
  | union => exact countableProvidesFundamental.witness
  | bh => exact kpProvidesFundamental.witness

abbrev Limits := Scope (p.N.order.Carrier → Nat → p.N.order.Carrier)
  (p.N.order.Carrier → Prop) Unmeasured
def limits : p.Limits :=
  ⟨.benchmark, p.sequence.sequence, p.isLimit, .unmeasured, .host, none⟩
abbrev Sequence (s : p.Limits) := Notation.FundamentalSequence p.N.order s.admitted
abbrev Earlier (s : p.Limits) := Notation.FundamentalBelow p.N.order s.admitted s.presentation
abbrev Increasing (s : p.Limits) := Notation.FundamentalIncreasing p.N.order s.admitted s.presentation
abbrev Approaches (s : p.Limits) := Notation.FundamentalCofinal p.N.order s.admitted s.presentation
abbrev LimitLaw (C : p.Limits → Sort _) := At p.limits p.key (Fixed p.limits C)

instance fundamentalLaw : p.LimitLaw p.Sequence := install _ _ _ p.sequence
instance earlier : p.LimitLaw p.Earlier := install _ _ _ p.sequence.below
instance increasing : p.LimitLaw p.Increasing := install _ _ _ p.sequence.increasing
instance approaches : p.LimitLaw p.Approaches := install _ _ _ p.sequence.cofinal

abbrev positions := p.selected.positions
abbrev Recursion := p.selected.Recursion
abbrev Successor := p.selected.Successor
abbrev Domain := p.selected.Domain
abbrev Meaning := p.selected.Meaning
abbrev paired := p.selected.paired
abbrev Exact := p.selected.Exact
abbrev UpperBound := p.selected.UpperBound
abbrev LowerBound := p.selected.LowerBound
abbrev Equivalent := p.selected.Equivalent
abbrev interval := p.selected.interval
abbrev Covered := p.selected.Covered
abbrev Below := p.selected.Below
abbrev Strict := p.selected.Strict

/-- No measured entry can be offered unchanged at a theory request. -/
theorem noPromotion (T : JudgmentPresentation) :
    ¬ Nonempty (At { p.paired with subject := .theory T } p.key (Fixed p.paired p.Exact)) := by
  apply no_relabel
  intro h
  have bad : Subject.benchmark = .theory T := congrArg Scope.subject h
  cases bad

end System
end OrdinalAnalysisAdapters.Conventional

namespace OrdinalAnalysisAdapters.Conventional.AllRaw
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysisAdaptersVeblen436
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open VeblenNotation VeblenNotation.Coding
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.Graded.PrimitiveDescent.Index

/-- Two distinct contracts on the same Veblen syntax. Serializing the
published guarded comparison keeps its rejection behavior. Serializing
the normalized comparison recovers the value order on all expressions. -/
def unaryOf (f : PR 2) : PR 1 := two f (one first (.proj 0)) (one second (.proj 0))

def input (x y : Raw) : Nat := abi.pairInput (code x) (code y)

theorem paired (f : PR 2) (x y : Raw) :
    abi.denote (serialFast (unaryOf f)) (input x y) = test f (code x) (code y) := by
  rw [denote_fastSerial]
  unfold unary unaryOf
  rw [runTwo,runOne,runOne,runFirst,runSecond]
  change test f (decode (encodeFast (code x) (code y))).1
    (decode (encodeFast (code x) (code y))).2 = _
  rw [encodeFast_eq, decoded]

def evaluate (i : Nat) (x y : Raw) := abi.denote i (input x y) == 1

theorem guardedFails :
    ¬ Capability.Realization.NumericalCompareMeaning gammaNotation.order
      (evaluate gammaRawDecision.compareIndex) := by
  intro h
  have wrong := (h .zero unsorted).mpr (Raw.value_pos _ _ _)
  have same : gammaRawDecision.compareIndex = serialFast strictUnary := rfl
  have base : strictUnary = unaryOf strictCode := rfl
  rw [evaluate, same, base] at wrong
  rw [paired, guardedMiss.1] at wrong
  contradiction

def index := serialFast (unaryOf lessValueCode)

theorem checked : abi.check index = true := check_fastSerial _

theorem meaningful :
    Capability.Realization.NumericalCompareMeaning gammaNotation.order (evaluate index) := by
  intro x y
  change Raw at x y
  rw [evaluate, index, paired, lessValue_exact]
  change _ ↔ x.value < y.value
  rw [← Raw.lessValue_exact]
  cases x.lessValue y <;> decide

def key : Adapters.AdapterKey := ⟨"notation benchmark", "Veblen all-expression comparison", none⟩
abbrev Site := Scope Nat Type Unmeasured
def programs : Site := ⟨.benchmark, index, Raw × Raw, .unmeasured, .numeric abi, none⟩
abbrev Meaning (s : Site) :=
  Capability.Realization.NumericalCompareMeaning gammaNotation.order (evaluate s.presentation)

instance allPairs : At programs key (Fixed programs Meaning) :=
  install _ _ _ meaningful

theorem noGuarded :
    ¬ Nonempty (At { programs with presentation := gammaRawDecision.compareIndex } key
      (Fixed { programs with presentation := gammaRawDecision.compareIndex } Meaning)) := by
  rintro ⟨d⟩
  exact guardedFails d.witness.value

theorem everyBit (q : Nat) :
    let x := VeblenNotation.Coding.read (decodeFast q).1
    let y := VeblenNotation.Coding.read (decodeFast q).2
    abi.denote index q = if x.lessValue y then 1 else 0 := by
  intro x y
  have e : input x y = q := by
    change encodeFast (code x) (code y) = _
    rw [show code x = _ from code_read (decodeFast q).1,
      show code y = _ from code_read (decodeFast q).2, encodeFast_eq, decodeFast_inverse]
  exact (congrArg (abi.denote index) e.symm).trans
    ((paired _ x y).trans (lessValue_exact x y))

theorem everyNat (q : Nat) :
    abi.denote index q = 1 ↔
    (VeblenNotation.Coding.read (decodeFast q).1).value <
      (VeblenNotation.Coding.read (decodeFast q).2).value := by
  rw [everyBit, ← Raw.lessValue_exact]
  cases (VeblenNotation.Coding.read (decodeFast q).1).lessValue
      (VeblenNotation.Coding.read (decodeFast q).2) <;> decide

theorem disagreement : index ≠ gammaRawDecision.compareIndex := by
  intro e
  exact guardedFails (e ▸ meaningful)

theorem agreement (a b : Raw) (ha : a.Normal) (hb : b.Normal) :
    evaluate index a b = evaluate gammaRawDecision.compareIndex a b := by
  apply Bool.eq_iff_iff.mpr
  refine (meaningful a b).trans ?_
  unfold evaluate
  rw [beq_iff_eq]
  exact (gammaRawDecision.toArithmeticDecision.comparePR.2 a b ha hb).symm

end OrdinalAnalysisAdapters.Conventional.AllRaw

namespace OrdinalAnalysisAdapters.Conventional.Projection
open OrdinalAnalysis OrdinalAnalysis.Scoped
open OrdinalAnalysisAdapters.Conventional
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
variable (p : System)
theorem indices :
    (Scoped.read p.programs p.key p.DecisionRaw).legalIndex = p.programs.presentation.legalIndex ∧
    (Scoped.read p.programs p.key p.DecisionRaw).compareIndex = p.programs.presentation.compareIndex := by
  cases p <;> exact ⟨rfl,rfl⟩
theorem recognition :
    (Scoped.read p.programs p.key p.Recognize).index = p.programs.presentation.legalIndex := rfl
theorem decoder : (Scoped.read p.programs p.key p.Pairs) = pairDecode := by
  cases p <;> rfl
theorem sequence : (Scoped.read p.limits p.key p.Sequence).sequence = p.limits.presentation := rfl
theorem successor : (Scoped.read p.positions p.key p.Successor).compute = p.positions.presentation := rfl
theorem map : (Scoped.read p.orders p.key p.Isomorphic).forward.embed = p.transport.presentation := rfl
theorem raw : (Scoped.read p.orders p.key p.RawMap).map = p.rawMap := rfl
end OrdinalAnalysisAdapters.Conventional.Projection

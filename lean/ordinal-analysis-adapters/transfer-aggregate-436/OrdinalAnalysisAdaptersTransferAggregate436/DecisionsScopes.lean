import OrdinalAnalysisAdaptersTransfer436.ProgramScopes
import AggregateCapabilities
import MarkerCapabilities
import NativeLaverEffectiveNotation
import NativeRankNameNotation
import NumericAggregateCapabilities
import OrdinalAnalysisAdapters436.VerifiedClockNotation
import OrdinalAnalysisAdaptersAggregate436.SemanticProfile
import OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeArithmeticDecision
import OrdinalAnalysisAdaptersGranular436
import ReaderCapabilities

/-!
# Raw decisions for physical and aggregate names

Search terms · guarded marker order | typed PR legality | Cantor pair |
raw term verifier | source grammar | aggregate synthesis | prefix cuts

The raw ABI tests every natural number. The typed PR comparison has
a law on legal codes. A program at a fixed stage does not implement
selection of the stage's certificate.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Decisions
open OrdinalAnalysis OrdinalAnalysis.Scoped
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open NativeLongAsk.OrderSemantic
open NativeLongAsk.OrderSemantic.AggregateCalibration
open NativeLongAsk.OrderSemantic.OpenAggregate

/-! The typed programs use the same admission and evaluator as the other
syntax selections. -/
open PrimitivePrograms.Selection.Syntax
def history : Programs :=
  ⟨⟨Nat, GradedClocks.literalHistories, id⟩,
   OrdinalAnalysisAdaptersGranular436.Clock.typedLegal,
   OrdinalAnalysisAdaptersGranular436.Clock.typedCompare⟩
def addresses (M : Aperture.MarkerAddress.Interface) (q : Nat) : Programs :=
  ⟨⟨Nat, LaverMarkers.markerOrder M q, id⟩,
   LaverMarkers.typedLegal M q, LaverMarkers.typedCompare M q⟩
def readers (p : Aperture.Bridge.PR 3) (t : ParameterFreeReaders.Term) : Programs :=
  ⟨⟨Nat, ParameterFree.historyOrder p t, id⟩,
   ParameterFree.typedLegal p t, ParameterFree.typedCompare p t⟩

namespace Raw
inductive Point where
  | literal | padded | grade (g : Nat) | master
  | marker (M : Aperture.MarkerAddress.Interface) (q : Nat)
  | native | stage (g : Nat) (i : Stage g) | cutoff (g n : Nat) | trace (g n : Nat)

def order : Point → OrdinalAnalysis.Order Nat
  | .literal => GradedClocks.literalHistories
  | .padded => GradedClocks.literalAll
  | .grade g => (NativeRankNameNotation.gradeNotation g).order
  | .master => NativeRankNameNotation.masterNotation.order
  | .marker M q => (NativeLaverNotation.markNotation M q).order
  | .native => FiniteTrace.ClockNative.Parity.numericOrder
  | .stage _ i => (certNotation (stagePresent i)).order
  | .cutoff g n => (certNotation (cutoffPresent g n)).order
  | .trace g n => (numericNotation g n).order

def tests : (p : Point) →
    Capability.Realization.RawArithmeticDecision (order p) naturalEncoding abi pairDecode
  | .literal => OrdinalAnalysisAdapters436.VerifiedClocks.historyRawDecision
  | .padded => OrdinalAnalysisAdapters436.VerifiedClocks.paddedRawDecision
  | .grade g => (NativeRankNameNotation.gradeEffective g).decision
  | .master => NativeRankNameNotation.masterEffective.decision
  | .marker M q => NativeLaverNotation.markerDecision M q
  | .native => OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeDecision.rawArithmeticDecision
  | .stage _ i => (certEffectiveNotation (stagePresent i)).decision
  | .cutoff g n => (certEffectiveNotation (cutoffPresent g n)).decision
  | .trace g n => numericRawDecision g n

abbrev Site := Scope (OrdinalAnalysis.Order Nat × Nat × Nat) Type Unmeasured
def key : Adapters.AdapterKey := ⟨"notation benchmark", "raw numerical decision", none⟩
variable (p : Point)
def site : Site :=
  ⟨.benchmark, (order p, (tests p).legalIndex, (tests p).compareIndex),
    Nat, .unmeasured, .numeric abi, none⟩
abbrev Decision (s : Site) := Capability.Realization.RawArithmeticDecision
  s.presentation.1 naturalEncoding abi pairDecode
instance raw : At (site p) key (Fixed (site p) Decision) := install _ _ _ (tests p)

theorem selected :
    (Scoped.read (site p) key Decision).legalIndex = (site p).presentation.2.1 ∧
    (Scoped.read (site p) key Decision).compareIndex = (site p).presentation.2.2 := ⟨rfl,rfl⟩

/-- Reading the cutoff comparator needs the cutoff program itself,
regardless of how a proof of its WO sentence was obtained. -/
theorem cutoffProgram (g n : Nat) :
    (Scoped.read (site (.cutoff g n)) key Decision).compareIndex =
      Aperture.Graded.PrimitiveDescent.Index.serial (packedCompare (prefixCutPR g n)) := rfl
end Raw

namespace Semantic
open NativeLongAsk NativeLongAsk.OrderFormation
open OrdinalAnalysisAdaptersAggregate436.SemanticProfile
def key : Adapters.AdapterKey := ⟨"ordinary relational orders", "semantic aggregate", none⟩
variable (g : Nat)
abbrev Host := Scope (Target g) Type Unmeasured
def positions : Host g :=
  ⟨.benchmark, (profile g).target, (profile g).target.order.Carrier, .unmeasured, .host, none⟩
abbrev Cuts (s : Host g) :=
  Capability.Notation.InitialSegmentExhaustion s.presentation.order s.presentation.cut
instance cuts : At (positions g) key (Fixed (positions g) (Cuts g)) :=
  install _ _ _ (initialCuts g)

theorem sameCuts :
    Scoped.read (positions g) key (Cuts g) = exactPerGradeCuts.exhaustion g := rfl

def trees : Host g :=
  ⟨.benchmark, (profile g).target, FormationTree g, .unmeasured, .host, none⟩
abbrev Generated (_ : Host g) :=
  Capability.Notation.AggregateOperatorGeneration (semanticAlgebra g) root
    (FormationTree g) (semanticAlgebra g).evaluateTree sourceOrder potentialOrder
instance generated : At (trees g) key (Fixed (trees g) (Generated g)) :=
  install _ _ _ (generationDictionary g).generated

variable (n : Nat)
abbrev Pair {C : Type} := Scope (OrdinalAnalysis.Order Nat × OrdinalAnalysis.Order C) Type Unmeasured
def legal := Scope.mk .benchmark ((numericNotation g n).order, ordinaryNotation.{0} g n)
  (numericNotation g n).order.Carrier Unmeasured.unmeasured .host none
abbrev Embeds {C : Type} (s : Pair (C := C)) :=
  Capability.Notation.StrictEmbedding s.presentation.1.lt s.presentation.2.lt
instance embeds : At (legal g n) key (Fixed (legal g n) Embeds) :=
  install _ _ _ (numericEmbedding g n)
end Semantic
end OrdinalAnalysisAdapters.Decisions
open OrdinalAnalysis OrdinalAnalysis.Scoped
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
namespace OrdinalAnalysisAdapters.Decisions.Raw

open Aperture.KB (Word valid earlier unpack)
open Aperture.Graded (capOmega)
open OrdinalAnalysisAdapters436.ClockTransfer (number read_number)

/-- Every well-founded tree rejects some nonempty finite path. Such a
path distinguishes both serialized tests on the two literal orders. -/
theorem guardedVsPadded :
    ∃ a, abi.denote (Scoped.read (site .literal) key Decision).legalIndex a = 0 ∧
      abi.denote (Scoped.read (site .padded) key Decision).legalIndex a = 1 ∧
      abi.denote (Scoped.read (site .literal) key Decision).compareIndex (abi.pairInput a (a+1)) = 0 ∧
      abi.denote (Scoped.read (site .padded) key Decision).compareIndex (abi.pairInput a (a+1)) = 1 := by
  have rejected (t : Aperture.Tree Nat) : ∃ w : Word, w ≠ [] ∧ valid t w = false := by
    induction t with
    | leaf => exact ⟨[0], by simp, rfl⟩
    | node f ih =>
      obtain ⟨w, _, h⟩ := ih 0
      exact ⟨0 :: w, by simp, h⟩
  obtain ⟨w, ne, h⟩ := rejected (capOmega true)
  let a := number w
  have bad : valid (capOmega true) (unpack (a+1)) = false := by rw [read_number w ne, h]
  let l := Scoped.read (site .literal) key Decision
  let p := Scoped.read (site .padded) key Decision
  have noName : ¬ rawLegal (site .literal).presentation.1 naturalEncoding a := by
    rintro ⟨b, eq, good⟩
    have e : a = b := Option.some.inj eq
    subst b
    exact Bool.noConfusion (bad.symm.trans good)
  refine ⟨a, l.rejectIllegal a noName, (p.legalExact a).mpr ⟨a, rfl, trivial⟩, ?_, ?_⟩
  · refine (l.compareBit _).resolve_right ?_
    intro yes
    obtain ⟨u,v,eq,b,_,eb,_,ok,_,_⟩ := (l.compareExact _).mp yes
    have same : a = u := congrArg Prod.fst (Option.some.inj ((pairDecode.roundTrip a (a+1)).symm.trans eq))
    exact noName ⟨b, (congrArg naturalEncoding.decode same).trans eb, ok⟩
  · apply (p.compareExact _).mpr
    refine ⟨a, a+1, pairDecode.roundTrip _ _, a, a+1, rfl, rfl, trivial, trivial, ?_⟩
    change earlier (capOmega true) (a+1) (a+1+1) = true
    simp [earlier,bad]
end OrdinalAnalysisAdapters.Decisions.Raw

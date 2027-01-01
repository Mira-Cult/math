import OrdinalAnalysisAdaptersTransfer436.PrimitivePrograms
import OrdinalAnalysis.Scoped

/-!
# Selecting the published unary programs and their machine translation

Search terms · serialized PR | characteristic function | packed comparison |
primitive predicate | Mathlib partial recursive code | admitted inputs

The notation benchmark chooses the actual pair of tests. The machine
translation applies uniformly to every checked serialized unary program.
Neither operation measures ranks or supplies object derivations.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.PrimitivePrograms.Selection
open OrdinalAnalysis OrdinalAnalysis.Scoped
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

def key : Adapters.AdapterKey := ⟨"notation benchmark", "unary PR tests", none⟩

/-- The countable union and every strictly positive fresh index. -/
def tower : Option Nat → Benchmark
  | none => .union
  | some n => .fresh (n + 1)

abbrev Site := Scope Programs (Type) Unmeasured
def port (b : Benchmark) : Site :=
  ⟨.benchmark, programs b, Bool × Nat, .unmeasured, .numeric abi, none⟩

def chosen (s : Site) (c : Bool) := if c then s.presentation.compare else s.presentation.legal

abbrev Unary (s : Site) := Capability.Realization.AritySpec slots
  [s.presentation.legal.index, s.presentation.compare.index] 1
abbrev Truth (s : Site) := ∀ c, Capability.Realization.PrimitivePredicate abi.check slots call
  (fun x => [x]) (chosen s c).meaning 1
abbrev Bit (s : Site) := ∀ c, Capability.Realization.PrimitiveFunction abi.check slots call
  (fun x => [x]) (indicator (chosen s c).meaning)

variable (b : Benchmark)
instance arity : At (port b) key (Fixed (port b) Unary) := install _ _ _ (arities b)
instance truth : At (port b) key (Fixed (port b) Truth) := install _ _ _ (predicate b)
instance bit : At (port b) key (Fixed (port b) Bit) := install _ _ _ (characteristic b)

/-- The two specifications select the published index itself. -/
theorem exactIndices (c : Bool) :
    (Scoped.read (port b) key Truth c).index = (selected b c).index ∧
    (Scoped.read (port b) key Bit c).index = (selected b c).index := ⟨rfl, rfl⟩

abbrev Backend := Scope ComputationPresentation (Type) Unmeasured
def backend : Backend :=
  ⟨.benchmark, machine, Nat × Nat, .unmeasured, .machine machine, none⟩
abbrev Determinate (s : Backend) := Capability.Realization.ComputationDeterministic s.presentation
instance determinate : At backend key (Fixed backend Determinate) :=
  install _ _ _ deterministic

abbrev Compiler := Scope (NumericABI × ComputationPresentation) (Type) Unmeasured
def compiler : Compiler :=
  ⟨.benchmark, (abi, machine), { i // abi.check i = true } × Nat,
    .unmeasured, .machine machine, none⟩
abbrev Translate (s : Compiler) :=
  Capability.Realization.NumericalMachineTranslation s.presentation.1 s.presentation.2
instance translate : At compiler key (Fixed compiler Translate) := install _ _ _ translation

/-- Link the selected compiler and function to the same tests on raw input. -/
theorem compiled (c : Bool) (n : Nat) :
    machine.evaluates ((Scoped.read compiler key Translate).compile
      (Scoped.read (port b) key Bit c).index) n 1 ↔ (chosen (port b) c).meaning n :=
  (selected b c).compiled n

/-! ## Checked strict embeddings

Each map fixes both orders and both codecs. Raw programs also fix
the failure convention. Graph queries name the interpreter separately
from the numerical ABI. No cofinality is inferred.
-/
structure MapData where
  A : Type
  B : Type
  source : A → A → Prop
  target : B → B → Prop
  map : StrictEmbedding source target
  input : CodeEncoding A
  output : CodeEncoding B
  tagged : CodeEncoding (Option B)
  interpreter : ComputationPresentation

abbrev MapSite := Scope MapData (Type) Unmeasured
abbrev Embed (s : MapSite) := Capability.Realization.NumericalEmbedding s.presentation.map
  abi s.presentation.input s.presentation.output
abbrev TypedMap (s : MapSite) := Capability.Realization.TypedNumericalRealization abi
  s.presentation.input s.presentation.output s.presentation.map.embed
abbrev Compute (s : MapSite) := Capability.Realization.FunctionRealization abi
  s.presentation.input.encode s.presentation.output.encode s.presentation.map.embed
abbrev RawEmbed (s : MapSite) := Capability.Realization.RawNumericalEmbedding s.presentation.map
  abi s.presentation.input s.presentation.tagged
abbrev RawMap (s : MapSite) := Capability.Realization.RawFunctionRealization abi
  s.presentation.input s.presentation.tagged s.presentation.map.embed
abbrev Effective (s : MapSite) := Capability.Realization.EffectiveEmbedding s.presentation.map
  s.presentation.interpreter s.presentation.input s.presentation.output
abbrev Graph (s : MapSite) := Capability.Realization.GraphFunctionRealization
  s.presentation.interpreter s.presentation.input s.presentation.output s.presentation.map.embed

structure MapProgram where
  data : MapData
  typed : Capability.Realization.NumericalEmbedding data.map abi data.input data.output
  guarded : Capability.Realization.RawNumericalEmbedding data.map abi data.input data.tagged
  interpreted : Capability.Realization.EffectiveEmbedding data.map data.interpreter data.input data.output

namespace MapProgram
variable (p : MapProgram)
def onNames : MapSite := ⟨.benchmark, p.data, p.data.A, .unmeasured, .numeric abi, none⟩
def onCodes : MapSite := ⟨.benchmark, p.data, Nat, .unmeasured, .numeric abi, none⟩
def onGraph : MapSite :=
  ⟨.benchmark, p.data, p.data.A, .unmeasured, .machine p.data.interpreter, none⟩

def mapKey : Adapters.AdapterKey := ⟨"notation benchmark", "strict PR embedding", none⟩

instance typedMap : At p.onNames mapKey (Fixed p.onNames TypedMap) := install _ _ _ p.typed
instance compute : At p.onNames mapKey (Fixed p.onNames Compute) :=
  install _ _ _ ⟨p.typed.index, p.typed.checked, p.typed.exact⟩
instance rawMap : At p.onCodes mapKey (Fixed p.onCodes RawMap) := install _ _ _ p.guarded
instance graph : At p.onGraph mapKey (Fixed p.onGraph Graph) := install _ _ _ p.interpreted

open OrdinalAnalysisAdaptersPA436.CNF in
def power (cut : Option BeeperPA.Ordinal.RawE0) : MapProgram :=
  ⟨⟨_, _, _, _, strict cut, names cut, names none, result, abi.asComputation "PR"⟩,
    numerical cut, raw cut, OrdinalAnalysisAdaptersPA436.CNF.effective cut⟩

open OrdinalAnalysisAdaptersParameterFree436.Tower in
def buchholz (m : Nat) : MapProgram :=
  ⟨⟨_, _, _, _, strict m, naturalEncoding, names m, (names m).withFailure, interpreter⟩,
    numerical m, raw m, OrdinalAnalysisAdaptersParameterFree436.Tower.effective m⟩

open OrdinalAnalysisAdaptersVeblen436.Tower in
def veblen : MapProgram :=
  ⟨⟨_, _, _, _, strict, naturalEncoding, names, names.withFailure, interpreter⟩,
    numerical, raw, OrdinalAnalysisAdaptersVeblen436.Tower.effective⟩

open LaverTransfer in
def address : MapProgram :=
  ⟨⟨_, _, _, _, embedding, historyCodec, naturalEncoding, Examples.optionalEncoding, interpreter⟩,
    numericalEmbedding, rawEmbedding, effectiveEmbedding⟩

open CollapseProgram in
def markerMap (g d : Nat) : MapProgram :=
  ⟨⟨_, _, _, _, embedding g d, packing g d, naturalEncoding, Examples.optionalEncoding, evaluator⟩,
    numerical g d, raw g d, CollapseProgram.effective g d⟩

open OrdinalAnalysisAdapters436.ClockTransfer in
abbrev Port := { a // atPort a }

open OrdinalAnalysisAdapters436.ClockTransfer in
def reply (a : Port) : MapProgram :=
  ⟨⟨_, _, _, _, replyEmbedding a.val a.property, naturalEncoding, naturalEncoding,
      Examples.optionalEncoding, computation⟩,
    numericEmbedding a.val a.property, rawEmbedding a.val a.property,
    effectiveEmbedding a.val a.property⟩

/-- The historical function cell is the uniform answer program on *all*
pairs. A fixed reached-port specialization would weaken its contract. -/
def answers : Scope (Nat × Nat → Nat) (Type) Unmeasured :=
  ⟨.benchmark, fun p => Aperture.Bridge.test StockSponsor.Graph.Numeric.answer p.1 p.2,
    Nat × Nat, .unmeasured, .numeric abi, none⟩
abbrev Answer (s : Scope (Nat × Nat → Nat) (Type) Unmeasured) :=
  Capability.Realization.FunctionRealization abi
    (fun p : Nat × Nat => abi.pairInput p.1 p.2) id s.presentation
instance answer : At answers mapKey (Fixed answers Answer) :=
  install _ _ _ OrdinalAnalysisAdapters436.ClockTransfer.answerProgram

/-- The raw interface permits failure. These three natural decoders are total. -/
noncomputable def rawResult (m : MapProgram) (k : Nat) :=
  abi.denote (Scoped.read m.onCodes mapKey RawMap).index k
theorem rawResult_eq (m : MapProgram) (k : Nat) :
    rawResult m k = m.data.tagged.encode ((m.data.input.decode k).map m.data.map.embed) :=
  (Scoped.read m.onCodes mapKey RawMap).exact k
theorem alwaysSuccess (a : Port) (i k : Nat) :
    rawResult (reply a) k ≠ 0 ∧ rawResult veblen k ≠ 0 ∧ rawResult (buchholz i) k ≠ 0 := by
  rw [rawResult_eq, rawResult_eq, rawResult_eq]
  exact ⟨Nat.succ_ne_zero _,Nat.succ_ne_zero _,Nat.succ_ne_zero _⟩

end MapProgram
/-! ## Typed Aperture PR syntax

The unary and binary typed programs run directly under PR.eval.
They are host syntax, distinct from the numerical interfaces above.
The binary specification is restricted to legal names even where
a separate Boolean comparison theorem covers all raw pairs.
-/
namespace Syntax
open Aperture.Bridge (PR)
structure Data where
  Code : Type
  order : OrdinalAnalysis.Order Code
  encode : Code → Nat

abbrev Tests := Scope Data Type Unmeasured
abbrev Legal (s : Tests) := Capability.Realization.TypedLegalityProgram
  s.presentation.order PR (@PR.eval) s.presentation.encode
abbrev Compare (s : Tests) := Capability.Realization.TypedComparisonProgram
  s.presentation.order PR (@PR.eval) s.presentation.encode

structure Programs where
  data : Data
  legal : Capability.Realization.TypedLegalityProgram data.order PR (@PR.eval) data.encode
  compare : Capability.Realization.TypedComparisonProgram data.order PR (@PR.eval) data.encode

variable (p : Programs)
def unaryTest : Tests := ⟨.benchmark, p.data, p.data.Code, .unmeasured, .host, none⟩
def binaryTest : Tests :=
  ⟨.benchmark, p.data, p.data.order.Carrier × p.data.order.Carrier, .unmeasured, .host, none⟩
def typedKey : Adapters.AdapterKey := ⟨"notation benchmark", "Aperture PR syntax", none⟩
instance legal : At (unaryTest p) typedKey (Fixed (unaryTest p) Legal) :=
  install _ _ _ p.legal
instance compare : At (binaryTest p) typedKey (Fixed (binaryTest p) Compare) :=
  install _ _ _ p.compare

open OrdinalAnalysisAdaptersPA436.CNF in
def cnf (b : Option BeeperPA.Ordinal.RawE0) : Programs :=
  ⟨⟨_, source b, BeeperPA.Ordinal.Coding.code⟩, typedLegal b, typedComparison b⟩

open OrdinalAnalysisAdaptersParameterFree436.Tower in
def bh : Programs :=
  ⟨⟨_, (notationAt 1).order, id⟩, typedLegal 1, typedCompare 1⟩

open OrdinalAnalysisAdaptersVeblen436 OrdinalAnalysisAdaptersVeblen436.Tower in
def gamma : Programs :=
  ⟨⟨_, gammaNotation.order, VeblenNotation.Coding.code⟩, typedLegal, typedCompare⟩

open CollapseProgram in
def native : Programs :=
  ⟨⟨_, FiniteTrace.ClockNative.Parity.numericOrder, id⟩, typedLegal, typedCompare⟩

structure Boolean where
  Code : Type
  order : OrdinalAnalysis.Order Code
  test : Code → Code → Bool

structure Correct where
  data : Boolean
  meaning : Capability.Realization.NumericalCompareMeaning data.order data.test

abbrev RawPairs := Scope Boolean Type Unmeasured
def pairs (c : Correct) : RawPairs :=
  ⟨.benchmark, c.data, c.data.Code × c.data.Code, .unmeasured, .host, none⟩
abbrev Meaning (s : RawPairs) :=
  Capability.Realization.NumericalCompareMeaning s.presentation.order s.presentation.test
def boolKey : Adapters.AdapterKey := ⟨"notation benchmark", "raw Boolean comparison", none⟩
instance meaning (c : Correct) : At (pairs c) boolKey (Fixed (pairs c) Meaning) :=
  install _ _ _ c.meaning

open OrdinalAnalysisAdaptersPA436.CNF in
def treeLess (b : Option BeeperPA.Ordinal.RawE0) : Correct :=
  ⟨⟨_, source b, BeeperPA.Ordinal.RawE0.ltb⟩, compareMeaning b⟩

open OrdinalAnalysisAdaptersParameterFree436.Tower in
def freshLess (m : Nat) : Correct :=
  ⟨⟨_, (notationAt m).order, ParameterFreeReaders.Buchholz.beforeCode⟩,
    OrdinalAnalysisAdaptersParameterFree436.Tower.meaning m⟩

open FiniteTrace.ClockNative.Parity in
def nativeLess : Correct := ⟨⟨_, numericOrder, clockNativeDecision.lessCheck⟩, CollapseProgram.meaning⟩

open OrdinalAnalysisAdapters.GradedClocks in
def clockLess : Correct :=
  ⟨⟨_, literalAll, literalAllDecisions.lessCheck⟩, OrdinalAnalysisAdapters436.ClockTransfer.compareMeaning⟩

open Aperture.MarkerAddress Aperture.MarkerAddress.Graph in
def chartLess : Correct :=
  ⟨⟨_, LaverTransfer.chart, fun a b => Aperture.Bridge.test (beforeCodePR interface 0) a b == 1⟩,
    LaverTransfer.compareMeaning⟩

end Syntax
/-! ## Numerical checks for histories, marker addresses and clock-native terms

These contracts use the same indices as the unary tests above. In
particular a padded comparison has the required behavior on legal pairs
without conflating its raw behavior with a guarded strict comparison.
-/
namespace Physical
inductive System
  | history | marker | native

def label : System → Benchmark
  | .history => .history
  | .marker => .chart
  | .native => .collapse

def order : System → OrdinalAnalysis.Order Nat
  | .history => GradedClocks.literalHistories
  | .marker => LaverTransfer.chart
  | .native => FiniteTrace.ClockNative.Parity.numericOrder

abbrev Checks := Scope (OrdinalAnalysis.Order Nat × Programs) Type Unmeasured
variable (p : System)
def names : Checks :=
  ⟨.benchmark, (order p, programs (label p)), Nat, .unmeasured, .numeric abi, none⟩
def legalPairs : Checks :=
  ⟨.benchmark, (order p, programs (label p)), (order p).Carrier × (order p).Carrier,
    .unmeasured, .numeric abi, none⟩
def packed : Checks :=
  ⟨.benchmark, (order p, programs (label p)), Nat × Nat, .unmeasured, .numeric abi, none⟩

abbrev Legal (s : Checks) := Capability.Realization.NumericalLegality
  s.presentation.1 naturalEncoding abi s.presentation.2.legal.index
abbrev Compare (s : Checks) := Capability.Realization.NumericalComparison
  s.presentation.1 naturalEncoding abi s.presentation.2.compare.index
abbrev Recognize (s : Checks) := Capability.Realization.PredicateRealization
  abi naturalEncoding.encode s.presentation.1.legal
abbrev Decode (_ : Checks) := Capability.Realization.PairDecoding abi
def checkKey : Adapters.AdapterKey := ⟨"notation benchmark", "physical PR checks", none⟩

instance legal : At (names p) checkKey (Fixed (names p) Legal) := by
  apply install
  cases p with
  | history => exact OrdinalAnalysisAdapters436.ClockTransfer.numericalLegal
  | marker => exact LaverTransfer.numericalLegal
  | native => exact CollapseProgram.numericalLegal
instance compare : At (legalPairs p) checkKey (Fixed (legalPairs p) Compare) := by
  apply install
  cases p with
  | history => exact OrdinalAnalysisAdapters436.ClockTransfer.numericalComparison
  | marker => exact LaverTransfer.numericalComparison
  | native => exact CollapseProgram.numericalCompare
instance recognize : At (names p) checkKey (Fixed (names p) Recognize) :=
  install _ _ _ ⟨(names p).presentation.2.legal.index, Scoped.read (names p) checkKey Legal⟩
instance decode : At (packed p) checkKey (Fixed (packed p) Decode) :=
  install _ _ _ OrdinalAnalysisAdapters436.ClockTransfer.pairs

end Physical
end OrdinalAnalysisAdapters.PrimitivePrograms.Selection

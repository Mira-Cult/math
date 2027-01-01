import OrdinalAnalysisAdaptersTransfer436.PowerGeneration
import OrdinalAnalysisAdaptersTransfer436.VeblenGeneration
import OrdinalAnalysis.Scoped
import OrdinalAnalysisAdaptersPAMathlib436.ConventionalCNF

/-!
# Generated ordinal terms as host benchmarks

Search terms · symbolic inequalities | indexed ordinal alphabet | least
closure | finite exponent | Veblen grammar | ε₀ | ω^ω | Γ₀

The closure bound belongs to an ordinary ground algebra. No result here
measures a proof. The fixed open comparisons have their own valuation
domains, and the indexed terms have a separate syntax and admission test.
-/
set_option autoImplicit false
noncomputable section
namespace OrdinalAnalysisAdapters.Generation
open OrdinalAnalysis OrdinalAnalysis.Scoped OrdinalAnalysis.Capability
open OrdinalAnalysisAdaptersPAMathlib436 OrdinalAnalysisAdaptersVeblen436
open _root_.Ordinal
open scoped _root_.Ordinal

inductive Example where
  | epsilon | powers | gamma

namespace Example
variable (p : Example)
def key : Adapters.AdapterKey :=
  ⟨"notation benchmark", match p with
    | .epsilon => "CNF grammar below ε₀"
    | .powers => "CNF grammar below ω^ω"
    | .gamma => "Veblen grammar below Γ₀", none⟩

def bound : Example → Ordinal.{0}
  | .epsilon => ε₀
  | .powers => ω ^ ω
  | .gamma => Γ₀

structure Grammar where
  signature : OperatorSignature
  terms : OperatorInterpretation.{0} signature
  sort : Fin signature.sortCount
  readout : terms.Value sort → Option Ordinal.{0}
  canonical : OrdinalAnalysis.Order (OperatorTerm signature sort)
  basis : FirstOrderOrdinalBasis signature Ordinal.{0}
  cut : (s : Fin signature.sortCount) → Ordinal.{0} →
    OrdinalGroundSort.Value Ordinal.{0} (basis.sort s) → Prop

open IntrinsicCNF in
def grammar : Example → Grammar
  | .epsilon => ⟨signature, interpretation, 0, fun a => some a.val.value,
                 notationOrder, conventionalBasis, ordinalCut⟩
  | .powers => ⟨signature, interpretation, 0, PowerGeneration.readout,
                PowerGeneration.canonicalPowers, PowerGeneration.basis, PowerGeneration.below⟩
  | .gamma => ⟨Generation.signature, Generation.interpretation, 0, fun a => some (Generation.value a),
               Generation.termOrder, Generation.basis, Generation.cut⟩

abbrev Site := Scope Grammar Type Unmeasured
/-- Normalization tests every closed term, including terms outside the cut. -/
def closedTerms : Site :=
  ⟨.benchmark, p.grammar, OperatorTerm p.grammar.signature p.grammar.sort, .unmeasured, .host, none⟩
abbrev Normalize (s : Site) := Notation.IntrinsicOperatorGeneration
  s.presentation.terms s.presentation.sort s.presentation.readout (· < ·) s.presentation.canonical

/-- Ground semantics has no normality restriction on operator expressions.
The primitive receives an actual tuple of concrete inputs. -/
def tuples : Site :=
  ⟨.benchmark, p.grammar, Σ f : p.grammar.signature.Symbol,
    (i : Fin (p.grammar.signature.spec f).input.length) →
      p.grammar.terms.Value ((p.grammar.signature.spec f).input.get i), .unmeasured, .host, none⟩
abbrev Semantics (s : Site) :=
  Notation.FirstOrderOrdinalSemantics s.presentation.terms s.presentation.basis

/-- Least closure compares every closed boundary. Its measure is the
claimed least ordinal itself. There is no family of proof ranks. -/
abbrev Closure := Scope Grammar (Ordinal.{0} → Prop) Ordinal.{0}
def cuts : Closure :=
  ⟨.benchmark, p.grammar, p.grammar.basis.ClosedAt p.grammar.cut, p.bound, .host, none⟩
abbrev LeastBoundary (s : Closure) := Calibration.FirstOrderLeastClosure
  s.presentation.basis s.presentation.cut (· ≤ ·) s.measurement

instance intrinsic : At p.closedTerms p.key (Fixed p.closedTerms Normalize) :=
  install _ _ _ (by cases p
                    · exact IntrinsicCNF.intrinsic
                    · exact PowerGeneration.intrinsicPowers
                    · exact Generation.intrinsic)
instance meaning : At p.tuples p.key (Fixed p.tuples Semantics) :=
  install _ _ _ (by cases p
                    · exact IntrinsicCNF.firstOrderOrdinalSemantics
                    · exact PowerGeneration.semantics
                    · exact Generation.semantics)
instance closure : At p.cuts p.key (Fixed p.cuts LeastBoundary) :=
  install _ _ _ (by cases p
                    · exact IntrinsicCNF.epsilonLeastClosure
                    · exact PowerGeneration.least
                    · exact Generation.leastClosure)

def contextVars : (q : Example) → Fin q.grammar.signature.sortCount → Type
  | .epsilon => IntrinsicCNF.OneVariable
  | .powers => IntrinsicCNF.OneVariable
  | .gamma => fun _ => Bool

structure Comparison where
  relation : p.grammar.terms.Value p.grammar.sort → p.grammar.terms.Value p.grammar.sort → Prop
  left : OpenOperatorTerm p.grammar.signature p.contextVars p.grammar.sort
  right : OpenOperatorTerm p.grammar.signature p.contextVars p.grammar.sort

open IntrinsicCNF in
def comparison : (q : Example) → Comparison q
  | .epsilon => ⟨fun a b => a.val.value < b.val.value,
                 plus IntrinsicCNF.omega naturalVariable, omegaSquared⟩
  | .powers => ⟨fun a b => a.val.value < b.val.value ∧ b.val.value < ω ^ ω,
                plus IntrinsicCNF.omega naturalVariable, omegaSquared⟩
  | .gamma => ⟨fun a b => Generation.value a < Generation.value b,
               Generation.phi (.var false) (.var true),
               Generation.phi (.var false) (Generation.plus (.var true)
                 (Generation.phi Generation.zero Generation.zero))⟩

def allowed : (q : Example) → q.grammar.terms.Valuation q.contextVars → Prop
  | .epsilon => IntrinsicCNF.finiteValuation
  | .powers => IntrinsicCNF.finiteValuation
  | .gamma => fun _ => True

abbrev Tests := Scope p.Comparison (p.grammar.terms.Valuation p.contextVars → Prop) Unmeasured
def valuations : p.Tests := ⟨.benchmark, p.comparison, p.allowed, .unmeasured, .host, none⟩
abbrev Symbolic (s : p.Tests) := Notation.SymbolicComparison p.grammar.terms s.admitted
  s.presentation.relation s.presentation.left s.presentation.right

instance symbolic : At p.valuations p.key (Fixed p.valuations p.Symbolic) :=
  install _ _ _ (by cases p
                    · exact IntrinsicCNF.omegaPlusFinite
                    · exact PowerGeneration.symbolicPowers
                    · exact Generation.symbolic)

theorem inhabited : ∃ ρ, p.valuations.admitted ρ := by
  cases p
  · exact PowerGeneration.finiteExists
  · exact PowerGeneration.finiteExists
  · exact ⟨fun _ _ => ⟨VeblenNotation.Raw.zero, trivial⟩, trivial⟩

structure Alphabet where
  labels : IndexedOrdinalSignature
  meaning : IndexedOrdinalInterpretation labels Ordinal.{0}
  order : OrdinalAnalysis.Order (IndexedOrdinalTerm labels)
  value : order.Carrier → Ordinal.{0}

open PowerGeneration in
def alphabet : Example → Alphabet
  | .epsilon => ⟨PowerGeneration.alphabet, PowerGeneration.meaning ε₀, terms ε₀, fun t => (readTree t.val).value⟩
  | .powers => ⟨PowerGeneration.alphabet, PowerGeneration.meaning (ω ^ ω), terms (ω ^ ω), fun t => (readTree t.val).value⟩
  | .gamma => ⟨Generation.alphabet, Generation.indexed, Generation.indexedOrder,
               fun t => (Generation.parse t.val).value⟩

abbrev Trees := Scope Alphabet Type Unmeasured
def trees : Trees :=
  ⟨.benchmark, p.alphabet, p.alphabet.order.Carrier, .unmeasured, .host, none⟩
abbrev Indexed (s : Trees) := Notation.IndexedOrdinalGeneration
  s.presentation.meaning s.presentation.order s.presentation.value

instance indexed : At p.trees p.key (Fixed p.trees Indexed) :=
  install _ _ _ (by cases p
                    · exact PowerGeneration.indexed ε₀
                    · exact PowerGeneration.indexed (ω ^ ω)
                    · exact Generation.indexedGeneration)

end Example
end OrdinalAnalysisAdapters.Generation

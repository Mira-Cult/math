-- Search terms · marker serialization | effective descent | primitive recursion
import FiniteOrderCollapsingArithmetic.ClockNativeMarkerEmbedding
import FiniteOrderCollapsing.ClockNativeOperators
import FiniteOrderCollapsingArithmetic.MarkerProgram
import OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeArithmeticDecision
import OrdinalAnalysis.Capability
import OrdinalAnalysis.Examples
import OrdinalAnalysisAdaptersCollapseArithmetic436.CanonicalPRA
/-!
Dictionaries for the clock-native raw comparator and the actual PR marker.
The domain consists of the accepted histories of one grade and width.
The target relation is on numbers, with a separate legality proof for
each image. The raw program rejects every nonmember.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.CollapseProgram
open OrdinalAnalysis FiniteTrace.ClockNative FiniteTrace.ClockNative.Parity
open FiniteTrace.ClockNative.Raw Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open OrdinalAnalysisAdaptersCollapseArithmetic436.ClockNativeDecision

theorem legal : Capability.Notation.LegalCheckExact numericOrder clockNativeDecision.legalCheck :=
  clockNativeDecision.legalExact

theorem comparison :
    Capability.Notation.ComparisonCheckExact numericOrder clockNativeDecision.lessCheck :=
  clockNativeDecision.lessExact

theorem meaning :
    Capability.Realization.NumericalCompareMeaning numericOrder clockNativeDecision.lessCheck :=
  fun _ _ => beq_iff_eq

def typedLegal : Capability.Realization.TypedLegalityProgram numericOrder PR
    (fun _ p => p.eval) id where
  program := legalCode
  exact x := by
    have e : (fun _ : Fin 1 => x) = cons x Fin.elim0 := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    change legalCode.eval (fun _ => x) = 1 ↔ _
    rw [e]
    exact Iff.rfl

def typedCompare : Capability.Realization.TypedComparisonProgram numericOrder PR
    (fun _ p => p.eval) id where
  program := strictCode
  exact x y _ _ := by
    have e : (fun i : Fin 2 => if i.val = 0 then x else y) = cons x (cons y Fin.elim0) := by
      funext i
      exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i
    change strictCode.eval (fun i => if i.val = 0 then x else y) = 1 ↔ _
    rw [e]
    exact Iff.rfl

theorem numericalLegal : Capability.Realization.NumericalLegality numericOrder naturalEncoding
    abi rawArithmeticDecision.legalIndex :=
  rawArithmeticDecision.toArithmeticDecision.legalPR

theorem numericalCompare : Capability.Realization.NumericalComparison numericOrder naturalEncoding
    abi rawArithmeticDecision.compareIndex :=
  rawArithmeticDecision.toArithmeticDecision.comparePR

def predicate : Capability.Realization.PredicateRealization abi id numericOrder.legal :=
  ⟨rawArithmeticDecision.legalIndex, numericalLegal⟩

def packing (g d : Nat) : CodeEncoding (fixedHistoryOrder g d).Carrier where
  encode x := packN x.val
  decode n := if h : accepted g d (Aperture.KB.unpack n) = true then
    some ⟨Aperture.KB.unpack n, h⟩ else none
  decodeEncode := by
    rintro ⟨w, hw⟩
    change accepted g d w = true at hw
    simp [pack_nat, Aperture.KB.unpack_pack, hw]
  canonical := by
    intro n x h
    split at h
    · cases h
      exact pack_unpack_nat n
    · contradiction

theorem roundTrip (g d : Nat) :
    Capability.Realization.CodecRoundTrip (packing g d).encode (packing g d).decode :=
  (packing g d).decodeEncode

theorem canonical (g d : Nat) :
    Capability.Realization.CodecCanonical (packing g d).encode (packing g d).decode :=
  (packing g d).canonical

def embedding (g d : Nat) :
    StrictEmbedding (fixedHistoryOrder g d).lt numericOrder.before where
  embed x := encode (mark g d x.val)
  injective _ _ h := (fixedRawEmbedding g d).injective _ _ (Subtype.ext h)
  exact := (fixedRawEmbedding g d).exact

theorem imageLegal (g d : Nat) (x : (fixedHistoryOrder g d).Carrier) :
    numericOrder.legal ((embedding g d).embed x) :=
  ((fixedRawEmbedding g d).embed x).property

def numerical (g d : Nat) :
    Capability.Realization.NumericalEmbedding (embedding g d) abi (packing g d) naturalEncoding :=
  ⟨serialFast (markerProgram g d),
   OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.check_fastSerial _,
   fun x => (denote_fastSerial _ _).trans (markerProgram_eval g d x.val)⟩

def typed (g d : Nat) :
    Capability.Realization.TypedNumericalRealization abi (packing g d) naturalEncoding
      (embedding g d).embed := numerical g d

def maps (g d : Nat) :
    Capability.Realization.FunctionRealization abi (packing g d).encode id
      (embedding g d).embed :=
  ⟨(numerical g d).index, (numerical g d).checked, (numerical g d).exact⟩

def raw (g d : Nat) : Capability.Realization.RawNumericalEmbedding (embedding g d)
    abi (packing g d) Examples.optionalEncoding where
  index := serialFast (checkedMarkerProgram g d)
  checked := OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive.check_fastSerial _
  exact n := by
    rw [denote_fastSerial]
    conv => lhs; rw [← pack_unpack_nat n, checkedMarkerProgram_eval]
    by_cases h : accepted g d (Aperture.KB.unpack n) = true
    · simp only [packing, h, ↓reduceIte]
      rfl
    · simp only [packing, h]
      rfl

def rawMap (g d : Nat) :
    Capability.Realization.RawFunctionRealization abi (packing g d) Examples.optionalEncoding
      (embedding g d).embed := raw g d

/-- The computation relation here is exactly the graph of the serialized PR evaluator. -/
def evaluator := abi.asComputation "Aperture serialized unary PR"

theorem deterministic : Capability.Realization.ComputationDeterministic evaluator :=
  abi.asComputation_deterministic _

def effective (g d : Nat) : Capability.Realization.EffectiveEmbedding (embedding g d)
    evaluator (packing g d) naturalEncoding :=
  Capability.Realization.GraphFunctionRealization.ofNumerical
    (abi.asComputationTranslation _) (numerical g d)

def graph (g d : Nat) :
    Capability.Realization.GraphFunctionRealization evaluator (packing g d) naturalEncoding
      (embedding g d).embed := effective g d

/-- All states are legal by the history subtype. The step relation uses
the original one-digit extension operation and requires no oracle. -/
def child (g d : Nat) (v w : (fixedHistoryOrder g d).Carrier) : Prop :=
  ∃ a, v.val = w.val ++ [a]

def descent (g d : Nat) : DescentSpec (fun _ => True) (child g d) numericOrder where
  quote := (embedding g d).embed
  legal w _ := imageLegal g d w
  strict w v _ _ h := by
    apply ((embedding g d).exact v w).mpr
    obtain ⟨a, ha⟩ := h
    change Aperture.KB.before v.val w.val = true
    rw [ha]
    exact before_extend w.val a

def numericalDescent (g d : Nat) :
    Capability.Realization.NumericalDescentLabel (descent g d) abi (packing g d) naturalEncoding :=
  numerical g d

def rawDescent (g d : Nat) :
    Capability.Realization.RawNumericalDescentLabel (descent g d)
      abi (packing g d) Examples.optionalEncoding :=
  raw g d

def effectiveDescent (g d : Nat) :
    Capability.Realization.EffectiveDescentLabel (descent g d) evaluator
      (packing g d) naturalEncoding := effective g d

end OrdinalAnalysisAdapters.CollapseProgram

namespace OrdinalAnalysisAdaptersCollapseArithmetic436.OriginalGuard
open OrdinalAnalysis Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Object
open FiniteTrace.ClockNative.Raw FiniteTrace.ClockNative.Raw.Source
open CanonicalPRA (truth before)
open ClockNativeDecision (strict_true)

/-- Search terms · historical bare checker | strictCode endpoint validity |
full legality conjunct | literal PRA arithmetic descent.

The truth equivalence for the original conjunction uses both endpoint
guards of the actual numerical strict comparator. It does not assume
a derivation of the formula or any property of the acceptance predicate. -/
def accepts (q : PR 1) (p : Nat) : Bool := decide (at1 q p = O)
def marker (l : PR 1) (p n : Nat) : Nat := at2 (sourceCollapsePR l) p n

theorem guardMeaning (q l : PR 1) (ν : Nat → Nat) :
    (collapseFormula q l).holds ν ↔
      (accepts q (ν 0) = true →
        before (marker l (ν 0) (ν 1+1)) (marker l (ν 0) (ν 1)) = true) := by
  unfold collapseFormula
  rw [Fm.holds, Fm.holdsConj]
  simp only [Fm.holds,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val,
    accepts,before,decide_eq_true_eq]
  constructor
  · exact fun h ok => (h ok).2
  · intro h ok
    exact ⟨((strict_true _ _).mp (h ok)).2.1, h ok⟩

theorem meaning (q l : PR 1) :
    Capability.Justification.FormulaMeaning truth (collapseFormula q l)
      (∀ p n, accepts q p = true → before (marker l p (n+1)) (marker l p n) = true) := by
  constructor
  constructor
  · intro h p n
    let ν : Nat → Nat := extend p (extend n (fun _ => 0))
    exact (guardMeaning q l ν).mp (h ν)
  · intro h ν
    exact (guardMeaning q l ν).mpr (h (ν 0) (ν 1))

theorem descent {q l : PR 1} (d : Derives plain [] (collapseFormula q l)) :
    Capability.Justification.LiteralArithmeticDescent
      OrdinalAnalysisAdaptersPRA436.presentation (collapseFormula q l) truth
      (accepts q) (marker l) before :=
  ⟨meaning q l,d⟩
end OrdinalAnalysisAdaptersCollapseArithmetic436.OriginalGuard

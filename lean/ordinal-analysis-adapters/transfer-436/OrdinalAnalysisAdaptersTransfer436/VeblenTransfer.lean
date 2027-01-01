import OrdinalAnalysis.DecisionTransfer
import OrdinalAnalysisAdaptersVeblen436.Fundamental

/-!
# An effective cofinal embedding into the classical Γ₀ notation
Search terms · Veblen stage | ATR₀ | legal carrier | arity-two PR comparison

The serialized program computes the published stages, with a separate
proof of strict increase and cofinality. This concerns the notation
benchmark. It supplies no ATR₀ proof transformation.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersVeblen436.Tower
open OrdinalAnalysis VeblenNotation VeblenNotation.Coding
open Aperture.Bridge Aperture.Code
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

abbrev names := gammaRawDecision.names

theorem legality : Capability.Realization.NumericalLegality gammaNotation.order gammaEncoding
    abi gammaRawDecision.legalIndex := gammaRawDecision.toArithmeticDecision.legalPR

theorem comparison : Capability.Realization.NumericalComparison gammaNotation.order gammaEncoding
    abi gammaRawDecision.compareIndex := gammaRawDecision.toArithmeticDecision.comparePR

def recognizes : Capability.Realization.PredicateRealization abi code gammaNotation.order.legal :=
  ⟨_, legality⟩

def typedLegal : Capability.Realization.TypedLegalityProgram gammaNotation.order PR (@PR.eval) code where
  program := validCode
  exact x := by
    change Raw at x
    have h : (fun _ : Fin 1 => code x) = cons (code x) Fin.elim0 := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    refine (iff_of_eq (congrArg (fun v => validCode.eval v = 1) h)).trans ?_
    change unary validCode (code x) = 1 ↔ x.Normal
    rw [valid_exact, ←Raw.normalCheck_exact]
    simp

def typedCompare : Capability.Realization.TypedComparisonProgram gammaNotation.order PR
    (@PR.eval) code where
  program := strictCode
  exact x y hx hy := by
    change Raw at x y
    have h : (fun i : Fin 2 => if i.val = 0 then code x else code y) =
        cons (code x) (cons (code y) Fin.elim0) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact Fin.cases rfl (fun k => Fin.elim0 k) j
    refine (iff_of_eq (congrArg (fun v => strictCode.eval v = 1) h)).trans ?_
    refine Iff.trans ?_ (gammaDecision.lessExact x y hx hy)
    change test strictCode (code x) (code y) = 1 ↔ (Raw.compare x y == .lt) = true
    rw [strict_exact, (Raw.normalCheck_exact _).mpr hx, (Raw.normalCheck_exact _).mpr hy]
    simp

theorem roundTrip : Capability.Realization.CodecRoundTrip names.encode names.decode :=
  names.decodeEncode

theorem canonical : Capability.Realization.CodecCanonical names.encode names.decode :=
  names.canonical

def point (k : Nat) : gammaNotation.order.Carrier := ⟨gammaStage k, gammaStage_normal k⟩

def strict : Capability.Notation.StrictEmbedding (fun i j : Nat => i < j) gammaNotation.order.lt :=
  OrdinalAnalysis.Order.sequenceEmbedding (O := gammaNotation.order) point
    (fun a b h e => (lt_asymm (show Raw.value a.val < Raw.value b.val from h)) e)
    (fun _ _ h => gammaStage_strictMono h)

def orderEmbedding : Capability.Notation.OrderEmbedding
    (⟨fun _ => True, Nat.lt⟩ : OrdinalAnalysis.Order Nat) gammaNotation.order :=
  OrdinalAnalysis.Order.sequenceOrderEmbedding strict

def cofinal : Capability.Notation.CofinalEmbedding (fun i j : Nat => i < j)
    gammaNotation.order.lt where
  strictEmbedding := strict
  cofinal a := by
    obtain ⟨k,h⟩ := gammaStage_cofinal (Raw.value a.val) (Raw.value_lt_gamma a.val)
    exact ⟨k,Or.inr h⟩

def numerical : Capability.Realization.NumericalEmbedding strict abi naturalEncoding names :=
  ⟨_,check_fastSerial stageUnary,gammaStageDenote⟩

def typed : Capability.Realization.TypedNumericalRealization abi naturalEncoding names point :=
  numerical

def function : Capability.Realization.FunctionRealization abi id names.encode point :=
  ⟨_,numerical.checked,numerical.exact⟩

def raw : Capability.Realization.RawNumericalEmbedding strict abi naturalEncoding
    names.withFailure where
  index := Aperture.Graded.PrimitiveDescent.Index.serialFast (inc stageUnary)
  checked := check_fastSerial _
  exact k := by
    rw [denote_fastSerial]
    exact congrArg Nat.succ (stage_exact k)

def rawFunction : Capability.Realization.RawFunctionRealization abi naturalEncoding
    names.withFailure point := raw

def interpreter := abi.asComputation "Aperture serialized PR"

theorem deterministic : Capability.Realization.ComputationDeterministic interpreter :=
  abi.asComputation_deterministic _

def effective : Capability.Realization.EffectiveEmbedding strict interpreter naturalEncoding names :=
  Capability.Realization.GraphFunctionRealization.ofNumerical
    (abi.asComputationTranslation _) numerical

def graph : Capability.Realization.GraphFunctionRealization interpreter naturalEncoding
    names point := effective

end OrdinalAnalysisAdaptersVeblen436.Tower

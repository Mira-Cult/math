import OrdinalAnalysis.DecisionTransfer
import OrdinalAnalysisAdaptersParameterFree436.FiniteUnion

/-!
# Programs for cofinal sequences below fresh Buchholz markers
Search terms · Bachmann–Howard | finite-index ψ cuts | cofinal tower |
primitive recursive numerical embedding

At fixed m ≥ 1, k ↦ D₀(B m k) is strictly increasing and cofinal below
D₀(D_{m+1}0). The case m = 1 uses the KP benchmark code. The same
construction works for the individual finite cuts of the Π¹₁-CA₀
presentation. No object-calculus calibration or surjectivity follows.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersParameterFree436.Tower
open OrdinalAnalysis ParameterFreeReaders.Buchholz
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

variable (m : Nat)
abbrev notationAt := cutNotation (m+1) 1
abbrev decision := (cutEffective (m+1) 1 (Nat.zero_lt_succ m)).decision
abbrev names := (decision m).names

theorem legality :
    Capability.Realization.NumericalLegality (notationAt m).order naturalEncoding abi
      (decision m).legalIndex := (decision m).toArithmeticDecision.legalPR

theorem comparison :
    Capability.Realization.NumericalComparison (notationAt m).order naturalEncoding abi
      (decision m).compareIndex := (decision m).toArithmeticDecision.comparePR

def recognizes : Capability.Realization.PredicateRealization abi id (notationAt m).order.legal :=
  ⟨_, legality m⟩

theorem meaning : Capability.Realization.NumericalCompareMeaning (notationAt m).order beforeCode :=
  fun a b => by
    change Nat at a b
    change beforeCode a b = true ↔ test comparePR a b = 1
    rw [comparePRExact]
    simp

def typedLegal :
    Capability.Realization.TypedLegalityProgram (notationAt m).order PR (@PR.eval) id where
  program := cutValidPR (m+1) 1
  exact x := by
    have h : (fun _ : Fin 1 => id x) = cons x Fin.elim0 := by
      funext i
      exact Fin.cases rfl (fun j => Fin.elim0 j) i
    rw [h]
    rfl

def typedCompare :
    Capability.Realization.TypedComparisonProgram (notationAt m).order PR (@PR.eval) id where
  program := comparePR
  exact x y _ _ := by
    change Nat at x y
    have h : (fun i : Fin 2 => if i.val = 0 then id x else id y) =
        cons x (cons y Fin.elim0) := by
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact Fin.cases rfl (fun k => Fin.elim0 k) j
    exact iff_of_eq (congrArg (fun v => comparePR.eval v = 1) h)

theorem roundTrip :
    Capability.Realization.CodecRoundTrip (names m).encode (names m).decode :=
  (names m).decodeEncode

theorem canonical :
    Capability.Realization.CodecCanonical (names m).encode (names m).decode :=
  (names m).canonical

def point (k : Nat) : (notationAt m).order.Carrier :=
  ⟨cutCode m k, (cutValidPRExact (m+1) 1 _).mpr (by
    rw [cutCode,uncode_code]
    exact ⟨(fresh_sequence m).1 k,(fresh_sequence m).2.1 k⟩)⟩

theorem increasing (i j : Nat) (h : i < j) :
    (notationAt m).order.lt (point m i) (point m j) := by
  apply (cutBefore (cutCode m i) (cutCode m j)).mpr
  rw [cutCode,cutCode,uncode_code,uncode_code]
  exact (fresh_sequence m).2.2.1 i j h

def strict : Capability.Notation.StrictEmbedding (fun i j : Nat => i < j) (notationAt m).order.lt :=
  Order.sequenceEmbedding (O := (notationAt m).order) (point m) (by
    intro a b h e
    exact irrefl _ (trans ((cutBefore a.val b.val).mp h) ((cutBefore b.val a.val).mp e)))
    (increasing m)

def orderEmbedding : Capability.Notation.OrderEmbedding
    (⟨fun _ => True, Nat.lt⟩ : Order Nat) (notationAt m).order :=
  Order.sequenceOrderEmbedding (strict m)

def cofinal : Capability.Notation.CofinalEmbedding (fun i j : Nat => i < j)
    (notationAt m).order.lt where
  strictEmbedding := strict m
  cofinal a := by
    obtain ⟨ha,ht⟩ := (cutValidPRExact (m+1) 1 a.val).mp a.property
    obtain ⟨k,hk⟩ := (fresh_sequence m).2.2.2 _ ha ht
    refine ⟨k,Or.inr ((cutBefore a.val (cutCode m k)).mpr ?_)⟩
    rw [cutCode,uncode_code]
    exact hk

/-- The exact Cantor-pair code of a unary D constructor. -/
def principal {n : Nat} (i : Nat) (a : PR n) : PR n :=
  inc (pair (constant i) (pair a .zero))

theorem principal_eval {n : Nat} (i : Nat) (a : PR n) (v : Fin n → Nat) :
    (principal i a).eval v = Aperture.Batch.encode i (Aperture.Batch.encode (a.eval v) 0) + 1 := by
  rw [principal,runInc,runPair,runPair,runConstant]
  rfl

def iterate : PR 1 := .recN .zero (principal m (.proj 0))

theorem iterate_eval (k : Nat) : unary (iterate m) k = code (B m k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (principal m (.proj 0 : PR 2)).eval
      (cons (unary (iterate m) k) (cons k Fin.elim0)) = _
    rw [principal_eval,ih]
    rfl

def program : PR 1 := principal 0 (iterate m)

theorem program_eval (k : Nat) : unary (program m) k = cutCode m k := by
  unfold program unary
  rw [principal_eval]
  change Aperture.Batch.encode 0 (Aperture.Batch.encode (unary (iterate m) k) 0) + 1 = _
  rw [iterate_eval]
  rfl

def numerical : Capability.Realization.NumericalEmbedding (strict m) abi naturalEncoding
    (names m) where
  index := serialFast (program m)
  checked := check_fastSerial _
  exact k := (denote_fastSerial _ k).trans (program_eval m k)

def typed : Capability.Realization.TypedNumericalRealization abi naturalEncoding
    (names m) (point m) := numerical m

def function : Capability.Realization.FunctionRealization abi id (names m).encode (point m) :=
  ⟨_,(numerical m).checked,(numerical m).exact⟩

/-- Every natural number is an index. Result code zero denotes failure. -/
def raw : Capability.Realization.RawNumericalEmbedding (strict m) abi naturalEncoding
    (names m).withFailure where
  index := serialFast (inc (program m))
  checked := check_fastSerial _
  exact k := by
    rw [denote_fastSerial]
    exact congrArg Nat.succ (program_eval m k)

def rawFunction : Capability.Realization.RawFunctionRealization abi naturalEncoding
    (names m).withFailure (point m) := raw m

def interpreter := abi.asComputation "Aperture serialized PR"

theorem deterministic : Capability.Realization.ComputationDeterministic interpreter :=
  abi.asComputation_deterministic _

def effective : Capability.Realization.EffectiveEmbedding (strict m) interpreter
    naturalEncoding (names m) :=
  Capability.Realization.GraphFunctionRealization.ofNumerical
    (abi.asComputationTranslation _) (numerical m)

def graph : Capability.Realization.GraphFunctionRealization interpreter naturalEncoding
    (names m) (point m) := effective m

end OrdinalAnalysisAdaptersParameterFree436.Tower

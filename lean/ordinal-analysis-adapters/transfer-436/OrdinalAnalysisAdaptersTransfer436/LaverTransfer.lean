import GradedClocks.GraphMarkerLift
import MarkerCapabilities
import OrdinalAnalysisAdapters436.VerifiedClockNotation

/-! # A numerical map into the physical Laver marker chart

Search terms · rootless history | diagonal schedule | strict embedding |
physical chart descent | invalid code rejection

Source codes are the valid *nonempty* universal clock histories. The map
selects a zero-receipt path, checked against the actual graph interface.
It compares the chosen addresses in the published padded comparator,
without identifying this chart with a visible-only chart or claiming a
rank equality. Both numerical programs use the existing serialized PR ABI.
-/
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.LaverTransfer
open OrdinalAnalysis Aperture Aperture.MarkerAddress Aperture.MarkerAddress.Graph
open Aperture.Graded.PrimitiveDescent.Index
open OrdinalAnalysisAdapters.GradedClocks OrdinalAnalysisAdapters.LaverMarkers
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive

abbrev History := literalHistories.Carrier

def historyCodec : CodeEncoding History where
  encode h := h.val
  decode n := if h : KB.valid (Graded.capOmega true) (KB.unpack (n+1))
    then some ⟨n, h⟩ else none
  decodeEncode h := dite_eq_left h.property
  canonical n a eq := by
    split at eq
    · cases eq
      rfl
    · cases eq

theorem roundTrip : Capability.Realization.CodecRoundTrip historyCodec.encode historyCodec.decode :=
  historyCodec.decodeEncode

theorem canonical : Capability.Realization.CodecCanonical historyCodec.encode historyCodec.decode :=
  historyCodec.canonical

abbrev chart := markerOrder interface 0

def address (h : History) : Nat := liftCode h.val

def embedding : Capability.Notation.StrictEmbedding literalHistories.lt chart.before where
  embed := address
  injective a b e := Subtype.ext (liftInjective a.property b.property e)
  exact a b := iff_of_eq (congrArg (· = true) (liftCompare a.property b.property))

/-- States already carry the history legality proof. Every one-digit
extension remaining in that carrier is allowed. -/
def child (t s : History) : Prop := ∃ i, KB.unpack (t.val+1) = KB.unpack (s.val+1) ++ [i]

def descent : Capability.Reduction.DescentSpec (fun _ => True) child chart where
  quote := address
  legal h _ := liftLegal h.property
  strict s t _ _ step := by
    apply (embedding.exact t s).mpr
    change KB.earlier (Graded.capOmega true) (t.val+1) (s.val+1) = true
    obtain ⟨i, hi⟩ := step
    have valid (a : History) : KB.valid (Graded.capOmega true) (KB.unpack (a.val+1)) = true := a.property
    rw [KB.earlier, ite_eq_left (valid t), valid s, Bool.true_and, hi, KB.earlierExtension]

theorem hostDescent : Capability.Reduction.HostDescentLabelExists (fun _ => True) child chart :=
  ⟨descent⟩

def function : Capability.Realization.FunctionRealization abi historyCodec.encode
    naturalEncoding.encode address :=
  ⟨serialFast liftCodePR, check_fastSerial _, fun h =>
    (denote_fastSerial _ _).trans (liftCodeExact h.val)⟩

def typed : Capability.Realization.TypedNumericalRealization abi historyCodec naturalEncoding address :=
  Capability.Realization.TypedNumericalRealization.ofOperational function

def raw : Capability.Realization.RawFunctionRealization abi historyCodec Examples.optionalEncoding
    address where
  index := serialFast checkedLiftPR
  checked := check_fastSerial _
  exact n := by
    rw [denote_fastSerial, checkedLiftExact]
    simp only [historyCodec]
    split <;> rfl

def numericalEmbedding :
    Capability.Realization.NumericalEmbedding embedding abi historyCodec naturalEncoding := typed

def rawEmbedding :
    Capability.Realization.RawNumericalEmbedding embedding abi historyCodec Examples.optionalEncoding := raw

def numericalDescent :
    Capability.Realization.NumericalDescentLabel descent abi historyCodec naturalEncoding := typed

def rawDescent :
    Capability.Realization.RawNumericalDescentLabel descent abi historyCodec Examples.optionalEncoding := raw

/-- The graph of the actual PR interpreter, with the same program index. -/
abbrev interpreter := abi.asComputation "serialized Aperture PR"

theorem deterministic : Capability.Realization.ComputationDeterministic interpreter :=
  abi.asComputation_deterministic _

def graph : Capability.Realization.GraphFunctionRealization interpreter historyCodec naturalEncoding
    address :=
  Capability.Realization.GraphFunctionRealization.ofNumerical (abi.asComputationTranslation _) typed

def effectiveEmbedding : Capability.Realization.EffectiveEmbedding embedding interpreter
    historyCodec naturalEncoding := graph

def effectiveDescent : Capability.Realization.EffectiveDescentLabel descent interpreter
    historyCodec naturalEncoding := graph

/-- The address compiler is defined exactly on legal rootless histories.
The endpoint recovered by the graph checker must be the original slot. -/
def compile (n : Nat) := (historyCodec.decode n).map address

theorem domain : Capability.Reduction.CompilerExactDomain literalHistories.legal compile := by
  intro n
  simp [compile, historyCodec, literalHistories]
  split <;> simp_all
  rfl

theorem sound : Capability.Reduction.CompilerOutputSound
    (fun n a => chart.legal a ∧ check interface 0 (decodePath a) = some (n+1)) compile := by
  intro n a e
  unfold compile historyCodec at e
  simp only at e
  split at e
  · rename_i h
    cases e
    exact ⟨liftLegal h, by
      change check interface 0 (decodePath (liftCode n)) = some (n+1)
      rw [liftCode, pathRoundtrip, liftedCheck _ h, KB.pack_unpack]⟩
  · cases e

theorem compareMeaning : Capability.Realization.NumericalCompareMeaning chart
    (fun a b => Bridge.test (beforeCodePR interface 0) a b == 1) := by
  intro a b
  rw [beq_iff_eq, beforeCodeExact]
  change _ ↔ beforeCode interface 0 a b = true
  cases beforeCode interface 0 a b <;> simp

def legality : Capability.Realization.PredicateRealization abi naturalEncoding.encode chart.legal :=
  ⟨serialFast (validCodePR interface 0), check_fastSerial _, fun a => by
    rw [denote_fastSerial, validCodeExact]
    change (if validCode interface 0 a then 1 else 0 : Nat) = 1 ↔ validCode interface 0 a = true
    cases validCode interface 0 a <;> simp⟩

theorem numericalLegal : Capability.Realization.NumericalLegality chart naturalEncoding abi
    legality.index := legality.exact

open OrdinalAnalysisAdapters436.VerifiedClocks

theorem numericalComparison : Capability.Realization.NumericalComparison chart naturalEncoding abi
    (serialFast (unaryPair (beforeCodePR interface 0))) := by
  refine ⟨check_fastSerial _, fun a b _ _ => ?_⟩
  rw [unaryPair_denote]
  change Bridge.test _ (Batch.decodeFast (Batch.encodeFast a b)).1
    (Batch.decodeFast (Batch.encodeFast a b)).2 = 1 ↔ _
  rw [Batch.decodeFast_eq, Batch.encodeFast_eq, Batch.decoded]
  exact beq_iff_eq.symm.trans (compareMeaning a b)


/-- A genuine edge exists already at the grade and width selectors. -/
theorem hasEdge : ∃ t s, child t s := by
  let word (w : KB.Word) (hw : KB.pack w ≠ 0)
      (h : KB.valid (Graded.capOmega true) w) : History :=
    ⟨KB.pack w - 1, by
      change KB.valid (Graded.capOmega true) (KB.unpack (KB.pack w - 1 + 1)) = true
      rw [Nat.sub_add_cancel (by omega), KB.unpack_pack, h]⟩
  refine ⟨word [0,0] (by simp [KB.pack]) (by simp [KB.valid, Graded.capOmega]),
    word [0] (by simp [KB.pack]) (by simp [KB.valid, Graded.capOmega]), 0, ?_⟩
  simp [word, KB.pack, KB.unpack, Batch.decoded]

/-- The source excludes the empty root. Therefore even this checked
order embedding fails cofinality into the full marker chart. -/
theorem notCofinal : ¬ Capability.Notation.MapCofinal chart.before address := by
  intro h
  obtain ⟨x, hx⟩ := h 2
  have ne : address x ≠ 2 := by
    simp [address, liftCode, encodePath, liftWord, KB.unpack, KB.pack]
  rcases hx with eq | gt
  · exact ne eq.symm
  · have bad := beforeCode_trans interface 0 2 (address x) 2 gt (topGreatest _ ne)
    rw [beforeCode_irrefl] at bad
    contradiction

end OrdinalAnalysisAdapters.LaverTransfer

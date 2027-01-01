import OrdinalAnalysisAdapters436.VerifiedClockNotation
import PaidScripts.Graph.Numeric

/-!
Search terms · physical graph clock | chronological KB order | rootless history
codec | primitive recursive descent | cofinal reply sequence | padded initial segment

The union clock has two presentations here. Its nonempty histories correspond
exactly to *legal* literal codes. At a physical query the children are even
cofinal among *all* smaller literal codes, including the invalid prefix.
Neither comparison computes the rank of the clock.
-/
set_option autoImplicit false

namespace OrdinalAnalysisAdapters436.ClockTransfer
open OrdinalAnalysis
open OrdinalAnalysisAdapters.GradedClocks
open OrdinalAnalysisAdapters436.VerifiedClocks
open OrdinalAnalysisAdaptersArithmetic436.PrimitiveRecursive
open Aperture.KB (Word valid pack unpack pack_unpack unpack_pack earlierExtension)
open Aperture.Graded (capOmega)
open Aperture.Graded.Wide (literalOrder)
open Aperture.Bridge (PR test)
open Aperture.Code (unary pred runPred inc two runTwo constant runConstant)
open Aperture.Graded.PrimitiveDescent.Index (serialFast)
open StockSponsor.Graph (Port index gate gateWord)
open StockSponsor.Graph.Numeric (answer answer_exact)

/-- Chronological words from the physical graph, excluding the empty top.
The comparison here sees the words directly. -/
noncomputable def words : Order Word where
  legal w := w ≠ [] ∧ valid (capOmega true) w = true
  before u v := Aperture.KB.before u v = true

def number (w : Word) := pack w - 1

theorem read_number (w : Word) (h : w ≠ []) : unpack (number w + 1) = w := by
  have pos : 1 ≤ pack w := by cases w <;> simp_all [pack]
  rw [number, Nat.sub_add_cancel pos, unpack_pack]

def physical : Capability.Notation.OrderEmbedding words literalHistories where
  map := number
  legal w hw := by
    change valid (capOmega true) (unpack (number w + 1)) = true
    rw [read_number w hw.1]
    exact hw.2
  injective u v hu hv e := by
    have h := congrArg (fun i => unpack (i + 1)) e
    exact (read_number u hu.1).symm.trans (h.trans (read_number v hv.1))
  exact u v hu hv := by
    change Aperture.KB.before u v = true ↔
      Aperture.KB.earlier (capOmega true) (number u + 1) (number v + 1) = true
    simp [Aperture.KB.earlier, read_number u hu.1, read_number v hv.1,
          show valid (capOmega true) u = true from hu.2, show valid (capOmega true) v = true from hv.2]

def strict : Capability.Notation.StrictEmbedding words.lt literalHistories.lt where
  embed w := ⟨number w.val, physical.legal _ w.property⟩
  injective u v e := Subtype.ext (physical.injective _ _ u.property v.property (congrArg Subtype.val e))
  exact u v := (physical.exact _ _ u.property v.property).symm

def iso : Capability.Notation.OrderIsomorphism words literalHistories where
  forward := strict
  inverse x := ⟨unpack (x.val + 1), by simp [unpack], x.property⟩
  leftInverse w := Subtype.ext (read_number w.val w.property.1)
  rightInverse x := by
    apply Subtype.ext
    change number (unpack (x.val + 1)) = x.val
    simp [number, pack_unpack]

theorem preserves : Capability.Notation.ComparisonPreserved words.lt literalHistories.lt strict.embed :=
  Capability.Notation.preservation_ofStrictEmbedding strict
theorem reflects : Capability.Notation.ComparisonReflected words.lt literalHistories.lt strict.embed :=
  Capability.Notation.reflection_ofStrictEmbedding strict
theorem injective : Capability.Notation.MapInjective strict.embed := strict.injective
theorem existsEmbedding : Capability.Notation.HostEmbeddingExists words.lt literalHistories.lt := ⟨strict⟩
def cofinal : Capability.Notation.CofinalEmbedding words.lt literalHistories.lt :=
  ⟨strict,(Capability.Notation.cofinal_ofOrderIsomorphism iso).cofinal⟩
theorem covers : Capability.Notation.MapCofinal literalHistories.lt strict.embed := cofinal.cofinal

/-- One chronological digit, with legality of both endpoints required by
the descent contract. This includes the width selection and private steps. -/
def nextDigit (v w : Word) : Prop := ∃ i, v = w ++ [i]

def descent : Capability.Reduction.DescentSpec words.legal nextDigit literalHistories where
  quote := number
  legal := physical.legal
  strict := by
    rintro w v hw hv ⟨i, rfl⟩
    exact (physical.exact _ _ hv hw).mp (earlierExtension w i)

theorem legal : Capability.Reduction.DescentLegal words.legal literalHistories number := descent.legal
theorem decreases : Capability.Reduction.DescentStrict words.legal nextDigit literalHistories number :=
  descent.strict
theorem existsDescent : Capability.Reduction.HostDescentLabelExists words.legal nextDigit literalHistories :=
  ⟨descent⟩

/-- The published packing is total on words. Validity and nonemptiness
remain premises of strict descent. The numerical map is total even at []. -/
def wordCodec : CodeEncoding Word where
  encode := pack
  decode n := some (unpack n)
  decodeEncode w := congrArg some (unpack_pack w)
  canonical n _ h := (congrArg pack (Option.some.inj h)).symm.trans (pack_unpack n)

theorem roundTrip : Capability.Realization.CodecRoundTrip wordCodec.encode wordCodec.decode :=
  wordCodec.decodeEncode
theorem canonical : Capability.Realization.CodecCanonical wordCodec.encode wordCodec.decode :=
  wordCodec.canonical

def numericLabel : Capability.Realization.NumericalDescentLabel descent abi wordCodec naturalEncoding where
  index := serialFast pred
  checked := check_fastSerial _
  exact w := (denote_fastSerial pred (pack w)).trans (runPred _)

def rawLabel : Capability.Realization.RawNumericalDescentLabel descent abi wordCodec Examples.optionalEncoding where
  index := serialFast (inc pred)
  checked := check_fastSerial _
  exact n := by
    rw [denote_fastSerial]
    change unary pred n + 1 = number (unpack n) + 1
    rw [runPred, number, pack_unpack]

def computation := abi.asComputation "Aperture serialized PR"
theorem deterministic : Capability.Realization.ComputationDeterministic computation :=
  abi.asComputation_deterministic _
def effectiveLabel : Capability.Realization.EffectiveDescentLabel descent computation wordCodec naturalEncoding :=
  Capability.Realization.GraphFunctionRealization.ofNumerical (abi.asComputationTranslation _) numericLabel

theorem numericalLegal :
    Capability.Realization.NumericalLegality literalHistories naturalEncoding abi historyRawDecision.legalIndex :=
  historyRawDecision.toArithmeticDecision.legalPR
theorem numericalComparison :
    Capability.Realization.NumericalComparison literalHistories naturalEncoding abi historyRawDecision.compareIndex :=
  historyRawDecision.toArithmeticDecision.comparePR
def predicate : Capability.Realization.PredicateRealization abi naturalEncoding.encode literalHistories.legal :=
  ⟨historyRawDecision.legalIndex, numericalLegal⟩
theorem compareMeaning :
    Capability.Realization.NumericalCompareMeaning literalAll literalAllDecisions.lessCheck :=
  fun a b => literalAllDecisions.lessExact a b trivial trivial
def pairs : Capability.Realization.PairDecoding abi := pairDecode

/-- At a query in the given physical clock, take precisely the child
selected by the actual PR answer program. The limit predicate only covers
such ports. No assertion about arbitrary limit codes is needed. -/
def atPort (a : literalAll.Carrier) : Prop :=
  ∃ g d h, a.val = index g d h ∧ Nonempty (Port g d h)

theorem inhabitedPort (g d : Nat) : atPort ⟨index g (d+1) gateWord, trivial⟩ :=
  ⟨g, d+1, gateWord, rfl, ⟨gate g d⟩⟩

def child (a : literalAll.Carrier) (n : Nat) : literalAll.Carrier :=
  ⟨test answer a.val n, trivial⟩

theorem below : Capability.Notation.FundamentalBelow literalAll atPort child := by
  rintro a n ⟨g,d,h,e,⟨p⟩⟩
  change literalAll.before (test answer a.val n) a.val
  rw [e, answer_exact]
  exact p.smaller n

theorem increasing : Capability.Notation.FundamentalIncreasing literalAll atPort child := by
  rintro a n m ⟨g,d,h,e,⟨p⟩⟩ lt
  change literalAll.before (test answer a.val n) (test answer a.val m)
  rw [e, answer_exact, answer_exact]
  exact (p.increasing n m).mpr lt

theorem cofinalReplies : Capability.Notation.FundamentalCofinal literalAll atPort child := by
  rintro a b ⟨g,d,h,e,⟨p⟩⟩ lt
  refine ⟨b.val + 1, Or.inr ?_⟩
  change literalAll.before b.val a.val at lt
  change literalAll.before b.val (test answer a.val (b.val + 1))
  rw [e] at lt
  rw [e, answer_exact]
  exact p.cofinal lt

def fundamental : Capability.Notation.FundamentalSequence literalAll atPort :=
  ⟨child, below, increasing, cofinalReplies⟩

/-- All replies use a single serialized binary program via the public pairing.
This keeps even a very large history code on the input side. -/
def answerProgram :
    Capability.Realization.FunctionRealization abi
      (fun p : Nat × Nat => abi.pairInput p.1 p.2) id (fun p => test answer p.1 p.2) where
  index := serialFast (unaryPair answer)
  exact := ⟨check_fastSerial _, by
    rintro ⟨i,n⟩
    rw [unaryPair_denote]
    have e : Aperture.Batch.decodeFast (abi.pairInput i n) = (i,n) :=
      Option.some.inj (pairDecode.roundTrip i n)
    change test answer (Aperture.Batch.decodeFast (abi.pairInput i n)).1
      (Aperture.Batch.decodeFast (abi.pairInput i n)).2 = test answer i n
    rw [e]⟩

/-- The fixed-port specialization into the literal padded order. Its image
lies strictly below the port, hence is not cofinal in the entire order. -/
def replyEmbedding (a : literalAll.Carrier) (ha : atPort a) :
    Capability.Notation.StrictEmbedding Nat.lt literalAll.before where
  embed n := (child a n).val
  injective n m e := by
    have ir := literalOrder.irrefl (child a m).val
    rcases Nat.lt_trichotomy n m with h | h | h
    · have bad : literalAll.before (child a n).val (child a m).val := increasing a n m ha h
      rw [e] at bad
      exact False.elim (ir bad)
    · exact h
    · have bad : literalAll.before (child a m).val (child a n).val := increasing a m n ha h
      rw [e] at bad
      exact False.elim (ir bad)
  exact n m := by
    obtain ⟨g,d,h,e,⟨p⟩⟩ := ha
    change literalAll.before (test answer a.val n) (test answer a.val m) ↔ _
    rw [e, answer_exact, answer_exact]
    exact p.increasing n m

/-- Specializing uses the literal unary numeral. For execution prefer
`answerProgram` when this would make the term large. -/
def specialize (i : Nat) : PR 1 := two answer (constant i) (.proj 0)

theorem specialize_exact (i n : Nat) : unary (specialize i) n = test answer i n := by
  unfold unary specialize
  rw [runTwo, runConstant]
  rfl

variable (a : literalAll.Carrier) (ha : atPort a)

def numericEmbedding :
    Capability.Realization.NumericalEmbedding (replyEmbedding a ha) abi naturalEncoding naturalEncoding where
  index := serialFast (specialize a.val)
  checked := check_fastSerial _
  exact n := (denote_fastSerial (specialize a.val) n).trans (specialize_exact _ _)

def rawEmbedding :
    Capability.Realization.RawNumericalEmbedding (replyEmbedding a ha) abi naturalEncoding
      Examples.optionalEncoding where
  index := serialFast (inc (specialize a.val))
  checked := check_fastSerial _
  exact n := by
    rw [denote_fastSerial]
    change unary (specialize a.val) n + 1 = test answer a.val n + 1
    rw [specialize_exact]

def effectiveEmbedding :
    Capability.Realization.EffectiveEmbedding (replyEmbedding a ha) computation naturalEncoding
      naturalEncoding :=
  Capability.Realization.GraphFunctionRealization.ofNumerical (abi.asComputationTranslation _)
    (numericEmbedding a ha)

def typed : Capability.Realization.TypedNumericalRealization abi naturalEncoding naturalEncoding
    (replyEmbedding a ha).embed := numericEmbedding a ha
def graph : Capability.Realization.GraphFunctionRealization computation naturalEncoding naturalEncoding
    (replyEmbedding a ha).embed := effectiveEmbedding a ha
def raw : Capability.Realization.RawFunctionRealization abi naturalEncoding Examples.optionalEncoding
    (replyEmbedding a ha).embed := rawEmbedding a ha

open Aperture.Tier

/-- A source-only upper bound on the emitted clock program width, across
all closed ground typing derivations of grade at most g. The resource is
the authored height, measured before specialization or any query. -/
theorem staticWidth (g : Nat) :
    Capability.Resource.StaticWidth
      (fun p : Σ m, Deriv [] m .ground => Factor.used p.2 ≤ g)
      (fun p => Scan.Tower.authored p.2)
      (fun p => (Factor.program p.2).width)
      (preGuard g) :=
  ⟨fun p hg => admits p.2 (guardPre p.2 hg (Nat.le_refl _))⟩

end OrdinalAnalysisAdapters436.ClockTransfer

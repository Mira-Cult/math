import GentzenCompilerRealizationSpec

/-! An ordinal analyzer receives its representation, not a hardcoded
notation. Well-founded measures, semantic ordinal interpretations, linear
comparison and effective encodings are separate layers. -/
set_option autoImplicit false

namespace Gentzen.AnalysisSpec.Capability

structure MeasureOrder (Code : Type) where
  legal : Code → Prop
  before : Code → Code → Prop
  wf : WellFounded (fun a b : {x : Code // legal x} => before a.val b.val)

/-- Interpret valid termination-measure codes semantically. Meaning may be
noncomputable; it need not be a constructor in the input syntax. -/
structure OrdinalMeaning {Code : Type} (O : MeasureOrder Code) where
  rank : Code → Aperture.Tree Nat
  sound : ∀ a b, O.legal a → O.legal b → O.before a b →
    RankStrict (rank a) (rank b)

/-- Stronger optional comparison capability. Semantically equal codes may
be different syntax; do not demand syntactic uniqueness. -/
structure LinearOrdinalMeaning {Code : Type} (O : MeasureOrder Code)
    (D : OrdinalMeaning O) where
  reflects : ∀ a b, O.legal a → O.legal b →
    RankStrict (D.rank a) (D.rank b) → O.before a b
  totalRanks : ∀ a b, O.legal a → O.legal b →
    RankSame (D.rank a) (D.rank b) ∨ O.before a b ∨ O.before b a

/-- Optional executable operations. A particular implementation has to
be computationally transparent if it is to support #eval. -/
structure DecisionOps {Code : Type} (O : MeasureOrder Code) where
  legalCheck : Code → Bool
  lessCheck : Code → Code → Bool
  legalExact : ∀ a, legalCheck a = true ↔ O.legal a
  lessExact : ∀ a b, O.legal a → O.legal b →
    (lessCheck a b = true ↔ O.before a b)

/-- Optional faithful arithmetic encoding, distinct from ordinal meaning.
decode recognizes canonical serialized codes, not their well-foundedness. -/
structure CodeEncoding (Code : Type) where
  encode : Code → Nat
  decode : Nat → Option Code
  decodeEncode : ∀ a, decode (encode a) = some a
  canonical : ∀ n a, decode n = some a → encode a = n

structure ArithmeticDecision {Code : Type} (O : MeasureOrder Code)
    (E : CodeEncoding Code) (N : NumericABI) where
  legalIndex : Nat
  compareIndex : Nat
  legalPR : N.prCheck legalIndex = true ∧
    ∀ a, N.prDenote legalIndex (E.encode a) = 1 ↔ O.legal a
  comparePR : N.prCheck compareIndex = true ∧
    ∀ a b, O.legal a → O.legal b →
      (N.prDenote compareIndex (N.abi.compareInput (E.encode a) (E.encode b)) = 1 ↔
        O.before a b)

/-- Actual calculus/machine and independently selected rank-code system,
provided to the same generic test runner. No result is required merely
to specify these inputs. -/
structure AnalysisInputs where
  target : Target
  machine : Machine
  Code : Type
  order : MeasureOrder Code
  certificate : Nat → Code

structure BudgetSound (I : AnalysisInputs) : Prop where
  legal : ∀ s, I.machine.valid s → I.order.legal (I.certificate s)
  strict : ∀ p s l t, I.machine.invariant p s →
    I.machine.update s l = some t →
    I.order.before (I.certificate t) (I.certificate s)

def AnalysisInputs.numberABI (I : AnalysisInputs)
    (enc : CodeEncoding I.Code) (decide : DecisionOps I.order) : RankABI where
  domain n := ∃ a, enc.decode n = some a ∧ I.order.legal a
  quote s := enc.encode (I.certificate s)
  less a b :=
    match enc.decode a, enc.decode b with
    | some x, some y => decide.lessCheck x y
    | _, _ => false

/-- Exact comparison transfer on encoded admitted values; no reliance on
which ordinal syntax was plugged in. -/
theorem encodedLess {I : AnalysisInputs} (enc : CodeEncoding I.Code)
    (decide : DecisionOps I.order) {a b : I.Code}
    (ha : I.order.legal a) (hb : I.order.legal b) :
    (I.numberABI enc decide).less (enc.encode a) (enc.encode b) = true ↔ I.order.before a b := by
  change (match enc.decode (enc.encode a), enc.decode (enc.encode b) with
    | some x, some y => decide.lessCheck x y
    | _, _ => false) = true ↔ I.order.before a b
  rw [enc.decodeEncode,enc.decodeEncode]
  exact decide.lessExact a b ha hb

#print axioms encodedLess
end Gentzen.AnalysisSpec.Capability

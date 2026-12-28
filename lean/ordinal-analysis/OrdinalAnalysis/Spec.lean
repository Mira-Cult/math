import Init

set_option autoImplicit false

/-! Theory-independent capability witnesses.  The validity predicate and
comparison are fixed before any theorem of well-foundedness is attached.
Neither an encoding nor a comparison is evidence of a decrease theorem,
object-theory proof, or sharp ordinal calibration. -/
namespace OrdinalAnalysis

universe u v

structure Order (Code : Type u) where
  legal : Code → Prop
  before : Code → Code → Prop

def Order.Carrier {Code : Type u} (O : Order Code) := {a : Code // O.legal a}

def Order.lt {Code : Type u} (O : Order Code) (a b : O.Carrier) : Prop :=
  O.before a.val b.val

structure WellFoundedSpec {Code : Type u} (O : Order Code) : Prop where
  wf : WellFounded O.lt

structure DecisionOps {Code : Type u} (O : Order Code) where
  legalCheck : Code → Bool
  lessCheck : Code → Code → Bool
  legalExact : ∀ a, legalCheck a = true ↔ O.legal a
  lessExact : ∀ a b, O.legal a → O.legal b →
    (lessCheck a b = true ↔ O.before a b)

structure CodeEncoding (Code : Type u) where
  encode : Code → Nat
  decode : Nat → Option Code
  decodeEncode : ∀ a, decode (encode a) = some a
  canonical : ∀ n a, decode n = some a → encode a = n

structure ProofTransformation (I : Type u) (J : Type v)
    (accepted : I → Prop) (result : J → Prop) where
  transform : I → J
  sound : ∀ i, accepted i → result (transform i)

/-- An existential proof transformation, not an executable extractor. -/
structure ProofExistence (I : Type u) (J : Type v)
    (accepted : I → Prop) (result : I → J → Prop) : Prop where
  sound : ∀ i, accepted i → ∃ j, result i j

structure StrictEmbedding {A : Type u} {B : Type v}
    (r : A → A → Prop) (s : B → B → Prop) where
  embed : A → B
  injective : ∀ a b, embed a = embed b → a = b
  exact : ∀ a b, s (embed a) (embed b) ↔ r a b

/-- Numerical program syntax and its interpretation are fixed independently
of the analysis. In particular, total host functions need not be representable. -/
structure NumericABI where
  check : Nat → Bool
  denote : Nat → Nat → Nat
  pairInput : Nat → Nat → Nat

structure ArithmeticDecision {Code : Type u} (O : Order Code)
    (E : CodeEncoding Code) (N : NumericABI) where
  legalIndex : Nat
  compareIndex : Nat
  legalPR : N.check legalIndex = true ∧
    ∀ a, N.denote legalIndex (E.encode a) = 1 ↔ O.legal a
  comparePR : N.check compareIndex = true ∧
    ∀ a b, O.legal a → O.legal b →
      (N.denote compareIndex (N.pairInput (E.encode a) (E.encode b)) = 1 ↔
       O.before a b)

/-- A checked literal weak-base derivation of an independently specified
formula. The checker/type of the formula must be supplied by that base. -/
structure ObjectProof {Formula : Type u} {Proof : Type v}
    (checks : Proof → Formula → Bool) (claim : Formula) where
  proof : Proof
  accepted : checks proof claim = true

/-- Cofinality relative to a specified target relation, not by itself
an ordinal-identification theorem (which also needs order hypotheses). -/
structure CofinalEmbedding {A : Type u} {B : Type v}
    (r : A → A → Prop) (s : B → B → Prop) where
  strictEmbedding : StrictEmbedding r s
  cofinal : ∀ b, ∃ a, b = strictEmbedding.embed a ∨ s b (strictEmbedding.embed a)

/-- Mathematical witness bound, with explicit input theory, domain,
witness semantics and bound family. No primitive-recursive code is implied. -/
structure WitnessBound {Sentence : Type u} {Parameter : Type v}
    (accepted : Sentence → Prop) (holds : Sentence → Nat → Nat → Prop)
    (bound : Parameter → Nat → Nat → Prop) : Prop where
  sound : ∀ s, accepted s → ∃ p, ∀ n, ∃ w, bound p n w ∧ holds s n w

/-- Independence of an exact sentence in a fixed calculus with its specified
model semantics. A counterexample model is not implicit in this witness. -/
structure IndependenceSpec {Formula : Type u}
    (provable : Formula → Prop) (neg : Formula → Formula)
    (trueInFixedModel : Formula → Prop) (p : Formula) : Prop where
  trueSentence : trueInFixedModel p
  notProved : ¬ provable p
  notRefuted : ¬ provable (neg p)

/-- Exact local descent for a fixed state relation and fixed legal order.
This does not itself require that the order is well-founded. -/
structure DescentSpec {State : Type u} {Code : Type v}
    (valid : State → Prop) (step : State → State → Prop) (O : Order Code) where
  quote : State → Code
  legal : ∀ s, valid s → O.legal (quote s)
  strict : ∀ s t, valid s → valid t → step t s → O.before (quote t) (quote s)

theorem WellFoundedSpec.ofAmbient {Code : Type u} {O : Order Code}
    (h : WellFounded O.before) : WellFoundedSpec O :=
  ⟨InvImage.wf Subtype.val h⟩

end OrdinalAnalysis

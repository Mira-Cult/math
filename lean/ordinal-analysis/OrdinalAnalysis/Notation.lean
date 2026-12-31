import OrdinalAnalysis.Calibration
import OrdinalAnalysis.Compilation

set_option autoImplicit false
namespace OrdinalAnalysis

universe u v w

/-- A particular ordinal-notation presentation, independent of the theory
    being analyzed. The raw syntax may contain malformed codes. The name
    type below contains exactly its legal codes; well-foundedness and
    computability are intentionally separate capabilities. -/
structure OrdinalNotation where
  Code : Type u
  order : Order Code

/-- Legal expressions of a chosen notation, not semantic ordinals in a
    particular host set theory. Different notations can be related by
    explicit order embeddings or isomorphisms. -/
abbrev OrdinalExpr (N : OrdinalNotation.{u}) := N.order.Carrier

def OrdinalNotation.ofOrder {Code : Type u} (O : Order Code) : OrdinalNotation.{u} :=
  ⟨Code, O⟩

def OrdinalExpr.before {N : OrdinalNotation.{u}} (a b : OrdinalExpr N) : Prop :=
  N.order.lt a b

/-- The common typing of ordinal assignments. To require executable,
    primitive-recursive, or decreasing assignments, supply the corresponding
    realization and descent capabilities separately. -/
abbrev OrdinalAssignment (Input : Type v) (N : OrdinalNotation.{u}) :=
  Input → OrdinalExpr N

abbrev PartialOrdinalAssignment (Input : Type v) (N : OrdinalNotation.{u}) :=
  Input → Option (OrdinalExpr N)


/-- Traditional notation fundamental sequences, independent of a runtime
or dialogue. Both the comparison and the limit predicate are fixed inputs. -/
structure Capability.Notation.FundamentalSequence {Code : Type u} (O : Order Code)
    (isLimit : O.Carrier → Prop) where
  sequence : O.Carrier → Nat → O.Carrier
  below : ∀ a n, isLimit a → O.lt (sequence a n) a
  increasing : ∀ a m n, isLimit a → m < n → O.lt (sequence a m) (sequence a n)
  cofinal : ∀ a b, isLimit a → O.lt b a → ∃ n, b = sequence a n ∨ O.lt b (sequence a n)

/-- A conventional operation (successor, addition, exponentiation,
collapse, etc.) realized by a notation. Specify the argument type,
meaning and domain separately; a restricted cut need not be closed under
the operation. No ordinal interpretation is inferred from its name. -/
structure Capability.Notation.NotationOperation {Input : Type u} {Code : Type v} {Value : Type w}
    (O : Order Code) (denote : O.Carrier → Value)
    (meaning : Input → Value) (domain : Input → Prop) where
  compute : Input → Option O.Carrier
  exactDomain : ∀ x, (compute x).isSome = true ↔ domain x
  exactValue : ∀ x a, compute x = some a → denote a = meaning x

/-- Local optimality of the actual rank at each node. If the independently
fixed rank structure is ordinal-valued and successor is genuine ordinal
successor, this is the usual recursive tree-rank equation. With a mere
preorder it only specifies the stated upper-bound cut. -/
structure Capability.Calibration.RankRecursion {State : Type u} {Rank : Type v}
    (step : State → State → Prop) (le : Rank → Rank → Prop)
    (succ : Rank → Rank) (rank : State → Rank) : Prop where
  exact : ∀ s upper, le (rank s) upper ↔ ∀ t, step t s → le (succ (rank t)) upper

/-- Exact pointwise rank equality across two fixed representations of
states, not merely equality of the suprema of their rank families. -/
structure Capability.Calibration.ExactRankMap {A : Type u} {B : Type v} {Rank : Type w}
    (le : Rank → Rank → Prop) (left : A → Rank) (right : B → Rank)
    (map : A → B) : Prop where
  exact : ∀ a, RankEquivalence le (left a) (right (map a))

/-- The usual uniqueness argument for rank cuts, separately declaring
the order facts used. In an ordinal rank structure with monotone
successor, a well-founded transition relation determines rank uniquely
up to rank equivalence. -/
theorem Capability.Calibration.RankRecursion.unique {State : Type u} {Rank : Type v}
    {step : State → State → Prop} {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {left right : State → Rank} (L : Capability.Calibration.RankRecursion step le succ left)
    (R : Capability.Calibration.RankRecursion step le succ right) (wf : WellFounded step)
    (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b)) :
    ∀ s, RankEquivalence le (left s) (right s) := by
  intro s
  induction s using wf.induction with
  | h s ih =>
      constructor
      · apply (L.exact s (right s)).mpr
        intro t child
        exact trans _ _ _ (mono _ _ (ih t child).forward)
          ((R.exact s (right s)).mp (refl _) t child)
      · apply (R.exact s (left s)).mpr
        intro t child
        exact trans _ _ _ (mono _ _ (ih t child).backward)
          ((L.exact s (left s)).mp (refl _) t child)

/-- Exact order comparison and coverage of all legal codes, using
carrier types. Unlike a cofinal embedding, this asserts an isomorphism. -/
structure Capability.Notation.OrderIsomorphism {A : Type u} {B : Type v}
    (O : Order A) (P : Order B) where
  forward : StrictEmbedding O.lt P.lt
  inverse : P.Carrier → O.Carrier
  leftInverse : ∀ a, inverse (forward.embed a) = a
  rightInverse : ∀ b, forward.embed (inverse b) = b

theorem Capability.Notation.OrderIsomorphism.inverseExact {A : Type u} {B : Type v}
    {O : Order A} {P : Order B} (I : Capability.Notation.OrderIsomorphism O P) (a b : P.Carrier) :
    O.lt (I.inverse a) (I.inverse b) ↔ P.lt a b := by
  have h := I.forward.exact (I.inverse a) (I.inverse b)
  rw [I.rightInverse, I.rightInverse] at h
  exact h.symm

theorem WellFoundedSpec.ofIsomorphism {A : Type u} {B : Type v}
    {O : Order A} {P : Order B} (I : Capability.Notation.OrderIsomorphism O P)
    (wf : WellFoundedSpec P) : WellFoundedSpec O := by
  constructor
  exact Subrelation.wf (fun {a b} h => (I.forward.exact a b).mpr h)
    (InvImage.wf I.forward.embed wf.wf)

theorem Capability.Notation.OrderIsomorphism.pullbackRank {A : Type u} {B : Type v} {Rank : Type w}
    {O : Order A} {P : Order B} (I : Capability.Notation.OrderIsomorphism O P)
    {le : Rank → Rank → Prop} {succ : Rank → Rank} {rank : P.Carrier → Rank}
    (R : Capability.Calibration.RankRecursion P.lt le succ rank) :
    Capability.Calibration.RankRecursion O.lt le succ (rank ∘ I.forward.embed) := by
  constructor
  intro s upper
  constructor
  · intro h t child
    exact (R.exact (I.forward.embed s) upper).mp h _ ((I.forward.exact t s).mpr child)
  · intro h
    apply (R.exact (I.forward.embed s) upper).mpr
    intro b child
    have hc : O.lt (I.inverse b) s := by
      apply (I.forward.exact (I.inverse b) s).mp
      simpa [I.rightInverse] using child
    have ht := h (I.inverse b) hc
    change le (succ (rank (I.forward.embed (I.inverse b)))) upper at ht
    simpa [I.rightInverse] using ht

theorem Capability.Notation.OrderIsomorphism.exactRanks {A : Type u} {B : Type v} {Rank : Type w}
    {O : Order A} {P : Order B} (I : Capability.Notation.OrderIsomorphism O P)
    {le : Rank → Rank → Prop} {succ : Rank → Rank}
    {left : O.Carrier → Rank} {right : P.Carrier → Rank}
    (L : Capability.Calibration.RankRecursion O.lt le succ left) (R : Capability.Calibration.RankRecursion P.lt le succ right)
    (wf : WellFoundedSpec P) (refl : ∀ a, le a a)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (mono : ∀ a b, le a b → le (succ a) (succ b)) :
    Capability.Calibration.ExactRankMap le left right I.forward.embed :=
  ⟨L.unique (I.pullbackRank R) (WellFoundedSpec.ofIsomorphism I wf).wf refl trans mono⟩

end OrdinalAnalysis

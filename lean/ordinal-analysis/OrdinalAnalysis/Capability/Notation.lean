import OrdinalAnalysis.Notation
import OrdinalAnalysis.EffectiveComparison

set_option autoImplicit false
namespace OrdinalAnalysis

open Operational
universe u v w

/-! Canonical notation capability contracts. The individual obligations are independently instantiable. -/

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Notation.WellFoundedSpec := @OrdinalAnalysis.WellFoundedSpec

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Notation.StrictEmbedding := @OrdinalAnalysis.StrictEmbedding

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Notation.CofinalEmbedding := @OrdinalAnalysis.CofinalEmbedding

/-- Canonical name for the previously published contract; the old type remains for existing consumers. -/
abbrev Capability.Notation.OrderEmbedding := @OrdinalAnalysis.Operational.OrderEmbedding

abbrev Capability.Notation.LegalCheckExact {Code : Type u} (O : Order Code) (check : Code → Bool) : Prop :=
  ∀ a, check a = true ↔ O.legal a

theorem Capability.Notation.legalCheck_ofDecisionOps {Code : Type u} {O : Order Code} (D : DecisionOps O) : Capability.Notation.LegalCheckExact O D.legalCheck :=
  D.legalExact

abbrev Capability.Notation.ComparisonCheckExact {Code : Type u} (O : Order Code) (check : Code → Code → Bool) : Prop :=
  ∀ a b, O.legal a → O.legal b → (check a b = true ↔ O.before a b)

theorem Capability.Notation.compareCheck_ofDecisionOps {Code : Type u} {O : Order Code} (D : DecisionOps O) : Capability.Notation.ComparisonCheckExact O D.lessCheck :=
  D.lessExact

abbrev Capability.Notation.OrderIrreflexive {Code : Type u} (O : Order Code) : Prop :=
  ∀ a, O.legal a → ¬ O.before a a

abbrev Capability.Notation.OrderTransitive {Code : Type u} (O : Order Code) : Prop :=
  ∀ a b c, O.legal a → O.legal b → O.legal c → O.before a b → O.before b c → O.before a c

theorem Capability.Notation.trans_ofLinearSpec {Code : Type} {O : Order Code} (H : LinearSpec O) :
    Capability.Notation.OrderTransitive O := H.trans

abbrev Capability.Notation.OrderComparable {Code : Type u} (O : Order Code) : Prop :=
  ∀ a b, O.legal a → O.legal b → a = b ∨ O.before a b ∨ O.before b a

theorem Capability.Notation.comparable_ofLinearSpec {Code : Type} {O : Order Code} (H : LinearSpec O) :
    Capability.Notation.OrderComparable O := H.comparable

theorem Capability.Notation.irrefl_ofWellFounded {Code : Type u} {O : Order Code} (H : WellFoundedSpec O) :
    Capability.Notation.OrderIrreflexive O := by
  intro a ha lt
  let x : O.Carrier := ⟨a,ha⟩
  have h : O.lt x x := lt
  have nonself : ∀ y : O.Carrier, ¬ O.lt y y := by
    intro y
    induction y using H.wf.induction with
    | h y ih => intro edge; exact ih y edge edge
  exact nonself x h

abbrev Capability.Notation.MapInjective {A : Type u} {B : Type v} (map : A → B) : Prop :=
  ∀ a b, map a = map b → a = b

theorem Capability.Notation.injective_ofStrictEmbedding {A : Type u} {B : Type v} {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s) : Capability.Notation.MapInjective E.embed :=
  E.injective

abbrev Capability.Notation.ComparisonPreserved {A : Type u} {B : Type v} (r : A → A → Prop) (s : B → B → Prop) (map : A → B) : Prop :=
  ∀ a b, r a b → s (map a) (map b)

theorem Capability.Notation.preservation_ofStrictEmbedding {A : Type u} {B : Type v} {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s) : Capability.Notation.ComparisonPreserved r s E.embed :=
  fun a b => (E.exact a b).mpr

abbrev Capability.Notation.ComparisonReflected {A : Type u} {B : Type v} (r : A → A → Prop) (s : B → B → Prop) (map : A → B) : Prop :=
  ∀ a b, s (map a) (map b) → r a b

theorem Capability.Notation.reflection_ofStrictEmbedding {A : Type u} {B : Type v} {r : A → A → Prop} {s : B → B → Prop} (E : StrictEmbedding r s) : Capability.Notation.ComparisonReflected r s E.embed :=
  fun a b => (E.exact a b).mp

abbrev Capability.Notation.MapCofinal {A : Type u} {B : Type v} (s : B → B → Prop) (map : A → B) : Prop :=
  ∀ b, ∃ a, b = map a ∨ s b (map a)

theorem Capability.Notation.cofinal_ofCofinalEmbedding {A : Type u} {B : Type v} {r : A → A → Prop} {s : B → B → Prop} (E : CofinalEmbedding r s) : Capability.Notation.MapCofinal s E.strictEmbedding.embed :=
  E.cofinal

abbrev Capability.Notation.FundamentalBelow {Code : Type u} (O : Order Code) (isLimit : O.Carrier → Prop) (seq : O.Carrier → Nat → O.Carrier) : Prop :=
  ∀ a n, isLimit a → O.lt (seq a n) a

theorem Capability.Notation.below_ofFundamentalSequence {Code : Type u} {O : Order Code} {isLimit : O.Carrier → Prop} (F : Capability.Notation.FundamentalSequence O isLimit) : Capability.Notation.FundamentalBelow O isLimit F.sequence :=
  F.below

abbrev Capability.Notation.FundamentalIncreasing {Code : Type u} (O : Order Code) (isLimit : O.Carrier → Prop) (seq : O.Carrier → Nat → O.Carrier) : Prop :=
  ∀ a m n, isLimit a → m < n → O.lt (seq a m) (seq a n)

theorem Capability.Notation.increasing_ofFundamentalSequence {Code : Type u} {O : Order Code} {isLimit : O.Carrier → Prop} (F : Capability.Notation.FundamentalSequence O isLimit) : Capability.Notation.FundamentalIncreasing O isLimit F.sequence :=
  F.increasing

abbrev Capability.Notation.FundamentalCofinal {Code : Type u} (O : Order Code) (isLimit : O.Carrier → Prop) (seq : O.Carrier → Nat → O.Carrier) : Prop :=
  ∀ a b, isLimit a → O.lt b a → ∃ n, b = seq a n ∨ O.lt b (seq a n)

theorem Capability.Notation.cofinal_ofFundamentalSequence {Code : Type u} {O : Order Code} {isLimit : O.Carrier → Prop} (F : Capability.Notation.FundamentalSequence O isLimit) : Capability.Notation.FundamentalCofinal O isLimit F.sequence :=
  F.cofinal

abbrev Capability.Notation.NotationOperationDomain {Input : Type u} {Out : Type v}
    (compute : Input → Option Out) (domain : Input → Prop) :=
  ∀ x, (compute x).isSome = true ↔ domain x

abbrev Capability.Notation.NotationOperationValue {Input : Type u} {Out : Type v} {Value : Type w}
    (compute : Input → Option Out) (denote : Out → Value) (meaning : Input → Value) :=
  ∀ x a, compute x = some a → denote a = meaning x

theorem Capability.Notation.domain_ofNotationOperation {Input : Type u} {Code : Type v} {Value : Type w}
    {O : Order Code} {denote : O.Carrier → Value} {meaning : Input → Value}
    {domain : Input → Prop} (N : Capability.Notation.NotationOperation O denote meaning domain) :
    Capability.Notation.NotationOperationDomain N.compute domain :=
  N.exactDomain

theorem Capability.Notation.value_ofNotationOperation {Input : Type u} {Code : Type v} {Value : Type w}
    {O : Order Code} {denote : O.Carrier → Value} {meaning : Input → Value}
    {domain : Input → Prop} (N : Capability.Notation.NotationOperation O denote meaning domain) :
    Capability.Notation.NotationOperationValue N.compute denote meaning :=
  N.exactValue

/-- Aggregate adapters are simple reassembly of independently supplied
obligations. Every field can also be instantiated without the aggregate. -/

def Capability.Notation.decisionOps_ofSeparate {Code : Type u} {O : Order Code}
    (legal : Code → Bool) (less : Code → Code → Bool)
    (L : Capability.Notation.LegalCheckExact O legal) (C : Capability.Notation.ComparisonCheckExact O less) : DecisionOps O :=
  ⟨legal,less,L,C⟩

def Capability.Notation.fundamental_ofSeparate {Code : Type u} {O : Order Code} {isLimit : O.Carrier → Prop}
    (seq : O.Carrier → Nat → O.Carrier) (below : Capability.Notation.FundamentalBelow O isLimit seq)
    (increasing : Capability.Notation.FundamentalIncreasing O isLimit seq) (cofinal : Capability.Notation.FundamentalCofinal O isLimit seq) :
    Capability.Notation.FundamentalSequence O isLimit :=
  ⟨seq,below,increasing,cofinal⟩

/-- An actual order isomorphism supplies a cofinal embedding on the very
same two carriers: no distinct effective map, rank function, or calibration
claim is introduced. -/
def Capability.Notation.cofinal_ofOrderIsomorphism {A : Type u} {B : Type v}
    {O : Order A} {P : Order B} (I : Capability.Notation.OrderIsomorphism O P) :
    Capability.Notation.CofinalEmbedding O.lt P.lt :=
  ⟨I.forward, fun b => ⟨I.inverse b, Or.inl (I.rightInverse b).symm⟩⟩

theorem Capability.Notation.hostExists_ofOrderIsomorphism {A : Type u} {B : Type v}
    {O : Order A} {P : Order B} (I : Capability.Notation.OrderIsomorphism O P) :
    Capability.Notation.HostEmbeddingExists O.lt P.lt := ⟨I.forward⟩

end OrdinalAnalysis

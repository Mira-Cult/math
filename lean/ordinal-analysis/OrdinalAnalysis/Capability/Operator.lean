import OrdinalAnalysis.Operators

set_option autoImplicit false
namespace OrdinalAnalysis

open Operational
universe u v w

/-! Canonical operator capability contracts. The individual obligations are independently instantiable. -/

abbrev Capability.Operator.OperatorSupportNatural (F : OrderFunctor.{u}) (support : (A : RelationalOrder.{u}) → (F.obj A).Carrier → List A.Carrier) : Prop :=
  ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) x b,
    b ∈ support B ((F.map f).embed x) ↔ ∃ a, a ∈ support A x ∧ f.embed a = b

theorem Capability.Operator.natural_ofFiniteSupport {F : OrderFunctor.{u}} (H : Capability.Operator.FiniteSupport F) : Capability.Operator.OperatorSupportNatural F H.support :=
  H.natural

abbrev Capability.Operator.OperatorSupportExactRange (F : OrderFunctor.{u}) (support : (A : RelationalOrder.{u}) → (F.obj A).Carrier → List A.Carrier) : Prop :=
  ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) y,
    (∃ x, (F.map f).embed x = y) ↔ ∀ b, b ∈ support B y → ∃ a, f.embed a = b

theorem Capability.Operator.range_ofFiniteSupport {F : OrderFunctor.{u}} (H : Capability.Operator.FiniteSupport F) : Capability.Operator.OperatorSupportExactRange F H.support :=
  H.range

abbrev Capability.Operator.OperatorIdentityLaw (F : OrderFunctor.{u}) : Prop :=
  ∀ A x, (F.map (RelationalEmbedding.id A)).embed x = x

theorem Capability.Operator.identity_ofOrderFunctor (F : OrderFunctor.{u}) : Capability.Operator.OperatorIdentityLaw F :=
  F.identity

abbrev Capability.Operator.OperatorCompositionLaw (F : OrderFunctor.{u}) : Prop :=
  ∀ {A B C : RelationalOrder.{u}} (f : RelationalEmbedding A B) (g : RelationalEmbedding B C) x,
    (F.map (RelationalEmbedding.comp f g)).embed x = (F.map g).embed ((F.map f).embed x)

theorem Capability.Operator.composition_ofOrderFunctor (F : OrderFunctor.{u}) : Capability.Operator.OperatorCompositionLaw F :=
  F.composition

abbrev Capability.Operator.HigherOperatorIdentityLaw (P : HigherOperator.{u}) : Prop :=
  ∀ F A x, ((P.map (Capability.Operator.FunctorEmbedding.id F)).component A).embed x = x

theorem Capability.Operator.higherIdentity_ofOperator (P : HigherOperator.{u}) : Capability.Operator.HigherOperatorIdentityLaw P :=
  P.identity

abbrev Capability.Operator.HigherOperatorCompositionLaw (P : HigherOperator.{u}) : Prop :=
  ∀ {F G H : OrderFunctor.{u}} (f : Capability.Operator.FunctorEmbedding F G) (g : Capability.Operator.FunctorEmbedding G H) A x,
    ((P.map (Capability.Operator.FunctorEmbedding.comp f g)).component A).embed x = ((P.map g).component A).embed (((P.map f).component A).embed x)

theorem Capability.Operator.higherComposition_ofOperator (P : HigherOperator.{u}) : Capability.Operator.HigherOperatorCompositionLaw P :=
  P.composition

abbrev Capability.Operator.NaturalFunctorEmbedding {F G : OrderFunctor.{u}} (component : (A : RelationalOrder.{u}) → RelationalEmbedding (F.obj A) (G.obj A)) : Prop :=
  ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) x,
    (component B).embed ((F.map f).embed x) = (G.map f).embed ((component A).embed x)

theorem Capability.Operator.natural_ofFunctorEmbedding {F G : OrderFunctor.{u}} (E : Capability.Operator.FunctorEmbedding F G) : Capability.Operator.NaturalFunctorEmbedding E.component :=
  E.natural

abbrev Capability.Operator.HigherSupportNatural (P : HigherOperator.{u}) (probe : Nat → RelationalOrder.{u}) (support : (F : OrderFunctor.{u}) → (A : RelationalOrder.{u}) → ((P.obj F).obj A).Carrier → List (OperatorSupportTerm probe F)) : Prop :=
  ∀ {F G : OrderFunctor.{u}} (e : Capability.Operator.FunctorEmbedding F G) A x y,
    y ∈ support G A (((P.map e).component A).embed x) ↔ ∃ t, t ∈ support F A x ∧ OperatorSupportTerm.transport e t = y

theorem Capability.Operator.natural_ofHigherFiniteSupport {P : HigherOperator.{u}} {probe : Nat → RelationalOrder.{u}} (H : Capability.Operator.HigherFiniteSupport P probe) : Capability.Operator.HigherSupportNatural P probe H.support :=
  H.natural

abbrev Capability.Operator.HigherSupportExactRange (P : HigherOperator.{u}) (probe : Nat → RelationalOrder.{u}) (support : (F : OrderFunctor.{u}) → (A : RelationalOrder.{u}) → ((P.obj F).obj A).Carrier → List (OperatorSupportTerm probe F)) : Prop :=
  ∀ {F G : OrderFunctor.{u}} (e : Capability.Operator.FunctorEmbedding F G) A y,
    (∃ x, ((P.map e).component A).embed x = y) ↔ ∀ t, t ∈ support G A y → ∃ s, OperatorSupportTerm.transport e s = t

theorem Capability.Operator.range_ofHigherFiniteSupport {P : HigherOperator.{u}} {probe : Nat → RelationalOrder.{u}} (H : Capability.Operator.HigherFiniteSupport P probe) : Capability.Operator.HigherSupportExactRange P probe H.support :=
  H.range

end OrdinalAnalysis

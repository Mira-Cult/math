import OrdinalAnalysis.Justification

set_option autoImplicit false
namespace OrdinalAnalysis

universe u

/-- A strict linear order on an independently given carrier.
Well-foundedness is a separate hypothesis, not assumed for the category. -/
structure RelationalOrder where
  Carrier : Type u
  lt : Carrier → Carrier → Prop
  irrefl : ∀ a, ¬ lt a a
  trans : ∀ a b c, lt a b → lt b c → lt a c
  total : ∀ a b, a = b ∨ lt a b ∨ lt b a

abbrev RelationalEmbedding (A B : RelationalOrder.{u}) :=
  StrictEmbedding A.lt B.lt

def RelationalEmbedding.id (A : RelationalOrder.{u}) :
    RelationalEmbedding A A where
  embed := fun x => x
  injective := fun _ _ h => h
  exact := fun _ _ => Iff.rfl

def RelationalEmbedding.comp {A B C : RelationalOrder.{u}}
    (f : RelationalEmbedding A B) (g : RelationalEmbedding B C) :
    RelationalEmbedding A C where
  embed := fun a => g.embed (f.embed a)
  injective := fun a b h => f.injective a b (g.injective _ _ h)
  exact := fun a b => (g.exact (f.embed a) (f.embed b)).trans (f.exact a b)

/-- A functor on independently specified relational orders and their
strict order embeddings. The identity and composition laws concern the
actual maps. Objects carry strict linearity. This alone is not a dilator. -/
structure OrderFunctor where
  obj : RelationalOrder.{u} → RelationalOrder.{u}
  map : {A B : RelationalOrder.{u}} → RelationalEmbedding A B →
    RelationalEmbedding (obj A) (obj B)
  identity : ∀ A x, (map (RelationalEmbedding.id A)).embed x = x
  composition : ∀ {A B C : RelationalOrder.{u}}
    (f : RelationalEmbedding A B) (g : RelationalEmbedding B C) x,
    (map (RelationalEmbedding.comp f g)).embed x = (map g).embed ((map f).embed x)

/-- Finite supports, natural on embeddings and detecting exact range.
Support lists are used only through membership, not their order or duplicates. -/
structure Capability.Operator.FiniteSupport (F : OrderFunctor.{u}) where
  support : (A : RelationalOrder.{u}) → (F.obj A).Carrier → List A.Carrier
  natural : ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) x b,
    b ∈ support B ((F.map f).embed x) ↔
      ∃ a, a ∈ support A x ∧ f.embed a = b
  range : ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) y,
    (∃ x, (F.map f).embed x = y) ↔
      ∀ b, b ∈ support B y → ∃ a, f.embed a = b

/-- The mathematical well-ordering principle for the chosen order
operator; this is independent of any object-theory proof of that principle. -/
structure Capability.Operator.WellOrderPreservation (F : OrderFunctor.{u}) : Prop where
  wf : ∀ A, WellFounded A.lt → WellFounded (F.obj A).lt

/-- A finite-support order operator preserving linear well-orders.
No additional primitiveness, effectiveness or particular formalization of
dilators is inferred; adapters may restrict the input category. -/
structure Capability.Operator.DilatorSpec (F : OrderFunctor.{u}) where
  support : Capability.Operator.FiniteSupport F
  preserves : Capability.Operator.WellOrderPreservation F

/-- A natural embedding between order functors. -/
structure Capability.Operator.FunctorEmbedding (F G : OrderFunctor.{u}) where
  component : (A : RelationalOrder.{u}) → RelationalEmbedding (F.obj A) (G.obj A)
  natural : ∀ {A B : RelationalOrder.{u}} (f : RelationalEmbedding A B) x,
    (component B).embed ((F.map f).embed x) =
      (G.map f).embed ((component A).embed x)

def Capability.Operator.FunctorEmbedding.id (F : OrderFunctor.{u}) : Capability.Operator.FunctorEmbedding F F where
  component := fun A => RelationalEmbedding.id (F.obj A)
  natural := fun _ _ => rfl

def Capability.Operator.FunctorEmbedding.comp {F G H : OrderFunctor.{u}}
    (f : Capability.Operator.FunctorEmbedding F G) (g : Capability.Operator.FunctorEmbedding G H) : Capability.Operator.FunctorEmbedding F H where
  component := fun A => RelationalEmbedding.comp (f.component A) (g.component A)
  natural := by
    intro A B e x
    change (g.component B).embed ((f.component B).embed ((F.map e).embed x)) = _
    rw [f.natural, g.natural]
    rfl

/-- Higher-type operator on order functors. This is the categorical
operator layer relevant to ptykes, not a claim of a particular ptyx
formalization or of a recursion/well-ordering theorem for it. -/
structure HigherOperator where
  obj : OrderFunctor.{u} → OrderFunctor.{u}
  map : {F G : OrderFunctor.{u}} → Capability.Operator.FunctorEmbedding F G →
    Capability.Operator.FunctorEmbedding (obj F) (obj G)
  identity : ∀ F A x, ((map (Capability.Operator.FunctorEmbedding.id F)).component A).embed x = x
  composition : ∀ {F G H : OrderFunctor.{u}}
    (f : Capability.Operator.FunctorEmbedding F G) (g : Capability.Operator.FunctorEmbedding G H) A x,
      ((map (Capability.Operator.FunctorEmbedding.comp f g)).component A).embed x =
      ((map g).component A).embed (((map f).component A).embed x)

/-- A finite test object and an element of the input operator on it.
A chosen family of test objects is supplied separately (e.g. finite
linear orders); this does not define a particular ptyx trace convention. -/
abbrev OperatorSupportTerm (probe : Nat → RelationalOrder.{u}) (F : OrderFunctor.{u}) :=
  (n : Nat) × (F.obj (probe n)).Carrier

def OperatorSupportTerm.transport {probe : Nat → RelationalOrder.{u}} {F G : OrderFunctor.{u}}
    (e : Capability.Operator.FunctorEmbedding F G) (x : OperatorSupportTerm probe F) :
    OperatorSupportTerm probe G :=
  ⟨x.1, (e.component (probe x.1)).embed x.2⟩

/-- An optional higher-type finite-support law on the action of the
operator. Natural transformations transport the finite support, and
support membership detects the range of their image. A particular
ptyx definition may in addition require canonical full-support terms. -/
structure Capability.Operator.HigherFiniteSupport (P : HigherOperator.{u}) (probe : Nat → RelationalOrder.{u}) where
  support : (F : OrderFunctor.{u}) → (A : RelationalOrder.{u}) →
    ((P.obj F).obj A).Carrier → List (OperatorSupportTerm probe F)
  natural : ∀ {F G : OrderFunctor.{u}} (e : Capability.Operator.FunctorEmbedding F G) A x y,
    y ∈ support G A (((P.map e).component A).embed x) ↔
      ∃ t, t ∈ support F A x ∧ OperatorSupportTerm.transport e t = y
  range : ∀ {F G : OrderFunctor.{u}} (e : Capability.Operator.FunctorEmbedding F G) A y,
    (∃ x, ((P.map e).component A).embed x = y) ↔
      ∀ t, t ∈ support G A y → ∃ s, OperatorSupportTerm.transport e s = t

/-- Preservation of dilators by the exact higher operator; separate from
an object derivation and from finite-support conditions on the higher
operator's own action. -/
structure Capability.Operator.HigherWellOrderPreservation (P : HigherOperator.{u}) : Prop where
  preserve : ∀ D, Nonempty (Capability.Operator.DilatorSpec D) → Nonempty (Capability.Operator.DilatorSpec (P.obj D))

/-- A literal object-theoretic implication for this fixed higher
operator acting on this fixed input order functor. Both formulas and
their semantics are nominated before a derivation is supplied. -/
structure Capability.Justification.ObjectDilatorPreservation (B : NamedBase) (P : HigherOperator.{u})
    (D : OrderFunctor.{u}) (truth : B.presentation.Formula → Prop)
    (premise conclusion : B.presentation.Formula) where
  premiseMeaning : Capability.Justification.FormulaMeaning truth premise (Nonempty (Capability.Operator.DilatorSpec D))
  conclusionMeaning : Capability.Justification.FormulaMeaning truth conclusion (Nonempty (Capability.Operator.DilatorSpec (P.obj D)))
  derivation : Capability.Justification.BaseImplication B premise conclusion

/-- If a named base proves the separately fixed formulas for the
higher operator's preservation, their specified semantics yields the
host preservation implication. No proof of the input dilator principle
is smuggled into this certificate. -/
theorem HigherOperator.relativePreservation {P : HigherOperator.{u}}
    {D : OrderFunctor.{u}} {B : NamedBase}
    {truth : B.presentation.Formula → Prop}
    (sound : Capability.Justification.BaseSoundness B truth) {p q : B.presentation.Formula}
    (proof : Capability.Justification.BaseImplication B p q)
    (premise : Capability.Justification.FormulaMeaning truth p (Nonempty (Capability.Operator.DilatorSpec D)))
    (conclusion : Capability.Justification.FormulaMeaning truth q (Nonempty (Capability.Operator.DilatorSpec (P.obj D)))) :
    Nonempty (Capability.Operator.DilatorSpec D) → Nonempty (Capability.Operator.DilatorSpec (P.obj D)) :=
  proof.transfer sound premise conclusion

theorem Capability.Justification.ObjectDilatorPreservation.toHost {B : NamedBase} {P : HigherOperator.{u}}
    {D : OrderFunctor.{u}} {truth : B.presentation.Formula → Prop}
    {premise conclusion : B.presentation.Formula}
    (W : Capability.Justification.ObjectDilatorPreservation B P D truth premise conclusion)
    (sound : Capability.Justification.BaseSoundness B truth) :
    Nonempty (Capability.Operator.DilatorSpec D) → Nonempty (Capability.Operator.DilatorSpec (P.obj D)) :=
  W.derivation.transfer sound W.premiseMeaning W.conclusionMeaning

end OrdinalAnalysis

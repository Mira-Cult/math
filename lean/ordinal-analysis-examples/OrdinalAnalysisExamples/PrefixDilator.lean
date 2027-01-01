import OrdinalAnalysis.NormalOperators

/-! # A negative control for finite-support operator criteria

The left summand of a perfectly genuine dilator can carry any order.
The right summand has the usual finite-support exponent words. Thus finite
support, naturality, and well-order preservation do not by themselves
certify that the constant content was obtained independently of proofs.
-/

set_option autoImplicit false
namespace OrdinalAnalysis.PrefixDilator

universe u

open Capability.Operator

def withPrefix (R : RelationalOrder.{u}) : OrderFunctor.{u} :=
  (OrderFunctor.constant R).binarySum OrderFunctor.exponentWords

def spec (R : RelationalOrder.{u}) (hR : WellFounded R.lt) :
    DilatorSpec (withPrefix R) :=
  (DilatorSpec.constant hR).binarySum exponentDilator

def leftPart (R A : RelationalOrder.{u}) :
    RelationalEmbedding R ((withPrefix R).obj A) :=
  { embed := fun x => ⟨⟨false⟩,x⟩
    injective := fun _ _ e => eq_of_heq (PSigma.mk.inj e).2
    exact := by
      intro a b
      constructor
      · intro h
        cases h with
        | left _ _ h => exact False.elim (RelationalOrder.two.irrefl _ h)
        | right _ h => exact h
      · exact fun h => PSigma.Lex.right _ h }

def suffix (R A : RelationalOrder.{u}) :
    RelationalEmbedding A.exponentWords ((withPrefix R).obj A) :=
  { embed := fun x => ⟨⟨true⟩,x⟩
    injective := fun _ _ e => eq_of_heq (PSigma.mk.inj e).2
    exact := by
      intro a b
      constructor
      · intro h
        cases h with
        | left _ _ h => exact False.elim (RelationalOrder.two.irrefl _ h)
        | right _ h => exact h
      · exact fun h => PSigma.Lex.right _ h }

theorem prefixNatural (R : RelationalOrder.{u}) {A B : RelationalOrder.{u}}
    (f : RelationalEmbedding A B) (r : R.Carrier) :
    ((withPrefix R).map f).embed ((leftPart R A).embed r) =
      (leftPart R B).embed r := rfl

theorem suffixNatural (R : RelationalOrder.{u}) {A B : RelationalOrder.{u}}
    (f : RelationalEmbedding A B) (x : A.exponentWords.Carrier) :
    ((withPrefix R).map f).embed ((suffix R A).embed x) =
      (suffix R B).embed ( (RelationalOrder.exponentMap f).embed x) := rfl

theorem prefixSupport (R A : RelationalOrder.{u}) (hR : WellFounded R.lt)
    (r : R.Carrier) :
    (spec R hR).support.support A ((leftPart R A).embed r) = [] := rfl

theorem suffixSupport (R A : RelationalOrder.{u}) (hR : WellFounded R.lt)
    (x : A.exponentWords.Carrier) :
    (spec R hR).support.support A ((suffix R A).embed x) = x.val := rfl

theorem prefixBeforeSuffix (R A : RelationalOrder.{u}) (r : R.Carrier)
    (x : A.exponentWords.Carrier) :
    ((withPrefix R).obj A).lt ((leftPart R A).embed r) ((suffix R A).embed x) :=
  PSigma.Lex.left _ _ (by trivial)

theorem prefixInitial (R A : RelationalOrder.{u}) (r : R.Carrier)
    (y : ((withPrefix R).obj A).Carrier)
    (h : ((withPrefix R).obj A).lt y ((leftPart R A).embed r)) :
    ∃ s, (leftPart R A).embed s = y := by
  obtain ⟨⟨b⟩,z⟩ := y
  cases b
  · exact ⟨z,rfl⟩
  · have h' := prefixBeforeSuffix R A r z
    exact False.elim (((withPrefix R).obj A).irrefl _
      (((withPrefix R).obj A).trans _ _ _ h h'))

/-- The dilator condition puts exactly the well-foundedness demand of
the hidden prefix on its constructor, not a separate origin constraint. -/
theorem preservesIff (R : RelationalOrder.{u}) :
    Nonempty (DilatorSpec (withPrefix R)) ↔ WellFounded R.lt := by
  constructor
  · rintro ⟨d⟩
    let A := RelationalOrder.singleton.{u}
    have h := d.preserves.wf A RelationalOrder.singleton_wf
    exact Subrelation.wf (fun hlt => ((leftPart R A).exact _ _).mpr hlt)
      (InvImage.wf (leftPart R A).embed h)
  · intro h
    exact ⟨spec R h⟩


/-- The hidden parameter may itself vary along an arbitrary coherent
chain of strict order embeddings, without spoiling naturality. -/
def changePrefix {R S : RelationalOrder.{u}}
    (e : RelationalEmbedding R S) :
    FunctorEmbedding (withPrefix R) (withPrefix S) where
  component A := RelationalOrder.indexedMap (fun i => by
    cases i with
    | up b =>
      cases b
      · exact e
      · exact RelationalEmbedding.id A.exponentWords)
  natural := by
    intro A B f x
    obtain ⟨⟨b⟩, z⟩ := x
    cases b <;> rfl

theorem changePrefixLeft {R S : RelationalOrder.{u}}
    (e : RelationalEmbedding R S) (A : RelationalOrder.{u}) (r : R.Carrier) :
    ((changePrefix e).component A).embed ((leftPart R A).embed r) =
      (leftPart S A).embed (e.embed r) := rfl

theorem changePrefixRight {R S : RelationalOrder.{u}}
    (e : RelationalEmbedding R S) (A : RelationalOrder.{u})
    (z : A.exponentWords.Carrier) :
    ((changePrefix e).component A).embed ((suffix R A).embed z) =
      (suffix S A).embed z := rfl

theorem changePrefixCompose {R S T : RelationalOrder.{u}}
    (e : RelationalEmbedding R S) (f : RelationalEmbedding S T)
    (A : RelationalOrder.{u}) (z : ((withPrefix R).obj A).Carrier) :
    ((changePrefix (RelationalEmbedding.comp e f)).component A).embed z =
      ((changePrefix f).component A).embed (((changePrefix e).component A).embed z) := by
  obtain ⟨⟨b⟩, w⟩ := z
  cases b <;> rfl


/-- This is normal also in the stronger support-cut sense, not merely
a normal function on order types. The marker is the ordinary exponent
word in the second summand. -/
def supportMarker (R : RelationalOrder.{u}) :
    FunctorEmbedding OrderFunctor.idFunctor (withPrefix R) where
  component A := (A.exponentMarker).comp (suffix R A)
  natural := fun _ _ => rfl

theorem supportNormal (R : RelationalOrder.{u}) (hR : WellFounded R.lt) :
    NormalSupportCut (withPrefix R) (spec R hR).support (supportMarker R) where
  exactCut A t x := by
    obtain ⟨⟨b⟩,w⟩ := t
    cases b
    · change R.Carrier at w
      change ((withPrefix R).obj A).lt ((leftPart R A).embed w)
        ((suffix R A).embed ((A.exponentMarker).embed x)) ↔
        ∀ a, a ∈ (spec R hR).support.support A ((leftPart R A).embed w) → A.lt a x
      rw [prefixSupport]
      exact ⟨fun _ a h => False.elim (List.not_mem_nil h),
        fun _ => prefixBeforeSuffix R A w ((A.exponentMarker).embed x)⟩
    · change A.ExponentWord at w
      change ((withPrefix R).obj A).lt ((suffix R A).embed w)
        ((suffix R A).embed ((A.exponentMarker).embed x)) ↔
        ∀ a, a ∈ (spec R hR).support.support A ((suffix R A).embed w) → A.lt a x
      change ((withPrefix R).obj A).lt ((suffix R A).embed w) ((suffix R A).embed ((A.exponentMarker).embed x)) ↔ ∀ a, a ∈ w.val → A.lt a x
      exact ((suffix R A).exact w ((A.exponentMarker).embed x)).trans (A.exponentMarkerCut w x)

theorem preservesInitial (R : RelationalOrder.{u}) (hR : WellFounded R.lt) :
    InitialEmbeddingPreservation (withPrefix R) :=
  (supportNormal R hR).initialPreservation

end OrdinalAnalysis.PrefixDilator

#print axioms OrdinalAnalysis.PrefixDilator.spec
#print axioms OrdinalAnalysis.PrefixDilator.prefixNatural
#print axioms OrdinalAnalysis.PrefixDilator.suffixNatural
#print axioms OrdinalAnalysis.PrefixDilator.prefixSupport
#print axioms OrdinalAnalysis.PrefixDilator.suffixSupport
#print axioms OrdinalAnalysis.PrefixDilator.prefixInitial
#print axioms OrdinalAnalysis.PrefixDilator.preservesIff

#print axioms OrdinalAnalysis.PrefixDilator.changePrefix
#print axioms OrdinalAnalysis.PrefixDilator.changePrefixCompose

#print axioms OrdinalAnalysis.PrefixDilator.supportNormal
#print axioms OrdinalAnalysis.PrefixDilator.preservesInitial

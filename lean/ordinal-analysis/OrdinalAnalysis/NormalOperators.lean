import OrdinalAnalysis.IndexedReindex
import OrdinalAnalysis.OperatorArithmetic

/-! # Support-defined normality of order functors

A normal dilator in the support-cut sense is stronger than an arbitrary
operator which preserves well-orders; its natural marker locates the
elements with support entirely below any given input. The individual
cut property and preservation of initial embeddings are separate laws.
-/
set_option autoImplicit false
namespace OrdinalAnalysis
universe u

namespace OrderFunctor

def idFunctor : OrderFunctor.{u} where
  obj A := A
  map f := f
  identity _ _ := rfl
  composition _ _ _ := rfl

end OrderFunctor

/-- For a nominated support dictionary and natural marker, the strict
initial cut at the marked point consists exactly of terms supported below
the input. This is the normality condition, not a claim of well-foundedness
or of independent provenance of the zero-support trace. -/
structure Capability.Operator.NormalSupportCut (F : OrderFunctor.{u})
    (S : Capability.Operator.FiniteSupport F)
    (marker : Capability.Operator.FunctorEmbedding OrderFunctor.idFunctor F) : Prop where
  exactCut : ∀ A (t : (F.obj A).Carrier) (x : A.Carrier),
    (F.obj A).lt t ((marker.component A).embed x) ↔
      ∀ a, a ∈ S.support A t → A.lt a x

/-- The actual map on every initial-segment embedding is initial. -/
abbrev Capability.Operator.InitialEmbeddingPreservation (F : OrderFunctor.{u}) : Prop :=
  ∀ {A B : RelationalOrder.{u}} (e : RelationalEmbedding A B),
    e.InitialImage → (F.map e).InitialImage

namespace Capability.Operator

/-- A support-cut normal functor sends initial embeddings to initial
embeddings, even for not-necessarily-well-ordered inputs. -/
theorem NormalSupportCut.initialPreservation {F : OrderFunctor.{u}}
    {S : FiniteSupport F} {marker : FunctorEmbedding OrderFunctor.idFunctor F}
    (N : NormalSupportCut F S marker) : InitialEmbeddingPreservation F := by
  intro A B e he t y h
  apply (S.range e y).mpr
  intro b hb
  classical
  by_cases present : ∃ a, e.embed a = b
  · exact present
  · exfalso
    have low : ∀ a, a ∈ S.support B ((F.map e).embed t) → B.lt a b := by
      intro a ha
      obtain ⟨x, _, rfl⟩ := (S.natural e t a).mp ha
      rcases B.total (e.embed x) b with eq | lt | gt
      · exact False.elim (present ⟨x,eq⟩)
      · exact lt
      · exact False.elim (present (he x b gt))
    have upper := (N.exactCut B ((F.map e).embed t) b).mpr low
    have below := (F.obj B).trans _ _ _ h upper
    exact (B.irrefl b) ((N.exactCut B y b).mp below b hb)

end Capability.Operator

namespace RelationalOrder

def exponentMarker (A : RelationalOrder.{u}) :
    RelationalEmbedding A A.exponentWords where
  embed x := ⟨[x],by simp⟩
  injective _ _ e := by simpa using congrArg Subtype.val e
  exact := by
    intro a b
    constructor
    · intro h
      change List.Lex A.lt [a] [b] at h
      cases h with
      | rel ht => exact ht
      | cons ht => exact False.elim (List.not_lex_nil ht)
    · exact fun h => List.Lex.rel h

/-- The singleton exponent word is a strict cut precisely determined
by the exponents of the comparison word. -/
theorem exponentMarkerCut (A : RelationalOrder.{u}) (t : A.ExponentWord)
    (x : A.Carrier) :
    A.exponentWords.lt t ((A.exponentMarker).embed x) ↔
      ∀ a, a ∈ t.val → A.lt a x := by
  obtain ⟨ys, hy⟩ := t
  cases ys with
  | nil => exact ⟨fun _ a hm => False.elim (List.not_mem_nil hm), fun _ => List.Lex.nil⟩
  | cons y ys =>
    constructor
    · intro h
      change List.Lex A.lt (y::ys) [x] at h
      have r : A.lt y x := by
        cases h with
        | rel h => exact h
        | cons h => exact False.elim (List.not_lex_nil h)
      intro a hm
      rcases List.mem_cons.mp hm with eq | mem
      · subst a; exact r
      · rcases A.total a y with eq | lt | gt
        · subst a; exact r
        · exact A.trans _ _ _ lt r
        · exact False.elim ((List.pairwise_cons.mp hy).1 a mem gt)
    · intro h
      exact List.Lex.rel (h y (by simp))

end RelationalOrder

namespace Capability.Operator

def exponentNaturalMarker : FunctorEmbedding OrderFunctor.idFunctor
    OrderFunctor.exponentWords.{u} where
  component := RelationalOrder.exponentMarker
  natural := fun _ _ => rfl

theorem exponentNormal : NormalSupportCut OrderFunctor.exponentWords.{u}
    exponentSupports exponentNaturalMarker where
  exactCut := RelationalOrder.exponentMarkerCut

theorem exponentInitial : InitialEmbeddingPreservation
    OrderFunctor.exponentWords.{u} := exponentNormal.initialPreservation

end Capability.Operator
end OrdinalAnalysis

#print axioms OrdinalAnalysis.Capability.Operator.NormalSupportCut.initialPreservation
#print axioms OrdinalAnalysis.Capability.Operator.exponentNormal
#print axioms OrdinalAnalysis.Capability.Operator.exponentInitial

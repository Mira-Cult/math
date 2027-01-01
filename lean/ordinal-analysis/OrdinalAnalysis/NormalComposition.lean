-- Search terms · normal support cut | composition of normal functors
import OrdinalAnalysis.NormalOperators
import OrdinalAnalysis.OperatorClosure

/-! Support cuts for composites of normal order functors.
The marker first inserts the input into the inner functor, then marks
the resulting element in the outer one. The composed support is the
existing flattened support from `OperatorClosure`. -/
set_option autoImplicit false
namespace OrdinalAnalysis.Capability.Operator
universe u
variable {F G : OrderFunctor.{u}}

def FunctorEmbedding.composeMarkers
    (outer : FunctorEmbedding OrderFunctor.idFunctor F)
    (inner : FunctorEmbedding OrderFunctor.idFunctor G) :
    FunctorEmbedding OrderFunctor.idFunctor (F.compose G) where
  component A := RelationalEmbedding.comp (inner.component A) (outer.component (G.obj A))
  natural := by
    intro A B f x
    change (outer.component (G.obj B)).embed ((inner.component B).embed
      ((OrderFunctor.idFunctor.map f).embed x)) = _
    rw [inner.natural]
    exact outer.natural (G.map f) ((inner.component A).embed x)

theorem NormalSupportCut.compose {S : FiniteSupport F} {T : FiniteSupport G}
    {m : FunctorEmbedding OrderFunctor.idFunctor F}
    {n : FunctorEmbedding OrderFunctor.idFunctor G}
    (outer : NormalSupportCut F S m) (inner : NormalSupportCut G T n) :
    NormalSupportCut (F.compose G) (S.compose T) (m.composeMarkers n) where
  exactCut := by
    intro A t x
    refine (outer.exactCut (G.obj A) t ((n.component A).embed x)).trans ?_
    constructor
    · intro h a ha
      obtain ⟨b, hb, hab⟩ := List.mem_flatMap.mp ha
      exact (inner.exactCut A b x).mp (h b hb) a hab
    · intro h b hb
      apply (inner.exactCut A b x).mpr
      exact fun a ha => h a (List.mem_flatMap.mpr ⟨b, hb, ha⟩)

end OrdinalAnalysis.Capability.Operator

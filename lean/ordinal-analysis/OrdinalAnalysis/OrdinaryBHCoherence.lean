import OrdinalAnalysis.OrdinaryBHEmbedding
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryBH
universe u
open Capability.Operator
variable {F G H : OrderFunctor.{u}} {SF : FiniteSupport F} {SG : FiniteSupport G} {SH : FiniteSupport H}

theorem embeddingExt {I J : FunctorEmbedding F G}
    (h : ∀ A x,(I.component A).embed x=(J.component A).embed x) : I=J := by
  have hc : I.component=J.component := funext (fun A=>RelationalEmbedding.extensional (h A))
  cases I;cases J;cases hc;rfl

theorem supportComp (I : FunctorEmbedding F G) (J : FunctorEmbedding G H)
    (hi : PreservesSupport I SF SG) (hj : PreservesSupport J SG SH) :
    PreservesSupport (I.comp J) SF SH := by
  intro A x
  change SH.support A ((J.component A).embed ((I.component A).embed x))=_
  rw [hj,hi]

namespace Syntax
variable {A B C : RelationalOrder.{u}}
variable (T : Syntax SF A) (U : Syntax SG B) (V : Syntax SH C)
variable (I : FunctorEmbedding F G) (J : FunctorEmbedding G H)
variable (hi : PreservesSupport I SF SG) (hj : PreservesSupport J SG SH)
variable (ontoU : Function.Surjective U.label) (ontoV : Function.Surjective V.label)

/-- Induced collapse maps are coherent for compositions of actual
operator embeddings. No argument-rank comparison is assumed. -/
theorem inducedCompose :
    (T.induced U I hi ontoU).comp (U.induced V J hj ontoV)=
    T.induced V (I.comp J) (supportComp I J hi hj) ontoV := by
  apply T.inducedUnique V (I.comp J) (supportComp I J hi hj) ontoV
  intro a
  let e:=T.induced U I hi ontoU
  let f:=U.induced V J hj ontoV
  change V.label (f.embed (e.embed a))=(J.component C).embed
    ((I.component C).embed ((F.map (e.comp f)).embed (T.label a)))
  rw [show V.label (f.embed (e.embed a))=
    (J.component C).embed ((G.map f).embed (U.label (e.embed a))) from U.inducedLabel V J hj ontoV _]
  rw [show U.label (e.embed a)=(I.component B).embed ((F.map e).embed (T.label a)) from T.inducedLabel U I hi ontoU a]
  rw [←I.natural f,←F.composition]

#print axioms inducedCompose
end Syntax
end OrdinalAnalysis.OrdinaryBH

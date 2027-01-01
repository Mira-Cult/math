import FiniteOrderAnalysis.BHOrderInsertion
import FiniteOrderAnalysis.HenkinDefinableOrders

/-! Internal least-number selections discharge the support-decrease
obligation of one BH order insertion, in any source Henkin model. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinBHInsertion
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderClosure
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.BHOrderInsertion
noncomputable section
variable {B : Base}

theorem cutFailureVisible (C : Context (Q B))
    (oldSeen : UnaryVisible B C.old) (ltSeen : BinaryVisible B C.lt) :
    BinaryVisible B C.CutFailure := by
  intro Y a x y hr tx ty
  have tt:=Term.fixed hr C.t
  exact Form.conj (oldSeen hr tx) (Form.conj (oldSeen hr ty)
    (Form.conj (ltSeen hr tt tx) (Form.conj (ltSeen hr tx ty) (ltSeen hr tt ty).neg)))

theorem noCutFailure (C : Context (Q B))
    (oldSeen : UnaryVisible B C.old) (ltSeen : BinaryVisible B C.lt)
    (decrease : ∀ {x y},C.support x y→C.old y→x<y) :
    ∀ u v,¬C.CutFailure u v := by
  intro a b h
  let U (u : Q B) := ∃ v,C.CutFailure u v
  have uv : UnaryVisible B U := by
    intro Y a x hr tx
    apply someQ
    exact cutFailureVisible C oldSeen ltSeen (hr.next .nat) tx.old (Term.here B a)
  obtain ⟨u,hu,minu⟩:=leastQ (unaryPredicate uv) (show ∃ u,U u from ⟨a,b,h⟩)
  have vv : UnaryVisible B (C.CutFailure u) := fun hr t=>cutFailureVisible C oldSeen ltSeen hr (Term.fixed hr u) t
  obtain ⟨v,hv,minv⟩:=leastQ (unaryPredicate vv) hu
  rcases C.reduceCutFailure (fun _ h=>C.pairGood h) hv with ⟨x,hx,hf⟩|⟨y,hy,hf⟩
  · exact minu x (decrease hx hv.1) ⟨v,hf⟩
  · exact minv y (decrease hy hv.2.1) hf

theorem sourceInsertion (C : Context (Q B))
    (oldSeen : UnaryVisible B C.old) (ltSeen : BinaryVisible B C.lt)
    (decrease : ∀ {x y},C.support x y→C.old y→x<y) :
    (∀ a,C.domain a→¬C.lt a a)∧
    (∀ a b,C.domain a→C.domain b→(C.lt a b∨a=b∨C.lt b a)∧¬(C.lt a b∧C.lt b a))∧
    ∀ a b c,C.domain a→C.domain b→C.domain c→C.lt a b→C.lt b c→C.lt a c :=
  ⟨fun _=>C.domainIrrefl,fun _ _=>C.domainTri,
    fun _ _ _=>C.domainTrans (noCutFailure C oldSeen ltSeen decrease)⟩

#print axioms sourceInsertion
end
end FiniteOrderAnalysis.HenkinBHInsertion

import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapCongruence
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- An additive source-family extension can reuse the actual local
proof of an old selected point when its old admitted cap values
are unchanged. Every nonterminal child's exact old proper
admission is transported; no new local law is assumed. -/
theorem localPointCongrOnProper (oldLeaf newLeaf oldCap newCap grow:PR 1)
    (mono:∀ p:M, properCore oldLeaf p → properCore newLeaf p)
    (src:∀ q:M, at1 oldLeaf q=O → at1 oldCap q=at1 newCap q)
    (q j res res0:M)(hq:properCore oldLeaf q)
    (h:localPoint oldLeaf oldCap grow q j res res0):
    localPoint newLeaf newCap grow q j res res0 := by
  have eq:=coreCapCongrOnProper oldLeaf oldCap newCap src q hq
  have cm:capMax oldCap q j=capMax newCap q j:=by unfold capMax;rw [eq]
  have ca:capAfter oldCap grow q j (getRule res)=capAfter newCap grow q j (getRule res):=by unfold capAfter;rw [cm]
  have rb:receiptBoundAt oldCap grow q j (getRule res)=receiptBoundAt newCap grow q j (getRule res):=by
    unfold receiptBoundAt receiptBound
    rw [cm,ca]
  refine ⟨h.1,h.2.1,?_,?_⟩
  · have e:=h.2.2.1
    unfold resourceRule at e ⊢
    rw [←eq]
    exact e
  · intro t
    have d:=pointSelected oldLeaf oldCap grow q j res res0 h t
    have childEq:=coreCapCongrOnProper oldLeaf oldCap newCap src _ d.1
    refine ⟨mono _ d.1,d.2.1,d.2.2.1,d.2.2.2.1,?_,?_,d.2.2.2.2.2.2⟩
    · rw [←rb]
      exact d.2.2.2.2.1
    · rw [←ca,←childEq]
      exact d.2.2.2.2.2.1
#print axioms localPointCongrOnProper
end PALogic.Spec.PA.Signed.Preproof

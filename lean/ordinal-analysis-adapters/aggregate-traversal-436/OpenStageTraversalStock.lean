import OrdinalAnalysisAdaptersAggregate436.OpenAggregateTraversal
import StageTraversalStock

/-! The actual open aggregate's tag-6 typed traversal at the original
grade. Its literal object receipt-order proof is independent of the
open order parameter. The X-relative structural order transfer is a
separate theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk.FinitePlan.Numeric
open NativeQuery.GradeTypingBridge NativeQuery.RawSourceOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.MarkerAddress
noncomputable section

theorem openStageTraversalComp {g b : Nat} {t : NativeLongAsk.Term} (h : openStageTraversal g b=some t)
    (M : Henkin (g+2)) : ∃ C, CComp (B:=modelBase M) C (Aperture.PRA.lit (tmCode t)) := by
  have ht := openStageTraversalG h
  obtain ⟨A,_,ha⟩ := rootAnnotation M ht
  exact hRootRelated (modelBase M) _ A ha (typedScoped ht)

theorem openStageTraversalStock {g b : Nat} {t : NativeLongAsk.Term} (h : openStageTraversal g b=some t) :
    ∃ q : Pf, infer (Ctx.empty (g+2)) q=some ⟨[],[WO
      (formula (beforeCodePR sourceI (tmCode t)))]⟩ := by
  apply (iffStock _ (by omega)).mpr
  intro M
  let B := modelBase M
  obtain ⟨C,hC⟩ := openStageTraversalComp h M
  apply internalKB (B:=B)
  rintro ⟨A,hA⟩
  exact ccompNoPrune _ _ hC (sourcePrune _ _ hA)

#print axioms openStageTraversalComp
#print axioms openStageTraversalStock
end
end NativeLongAsk.OrderSemantic.OpenAggregate

import OrdinalAnalysisAdaptersAggregate436.GradedStage
import NativeGradeTypingBridge
import NativeDependencyWellFounded
import RawSourceOrder

/-! Same-sort normalization of the actual auxiliary traversal of a
fixed ordinary pure aggregate stage. The stage is the existing
independent semantic synthesis, not reconstructed by a source proof. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.OrderSemantic
open NativeLongAsk.FinitePlan.Numeric
open NativeQuery.GradeTypingBridge NativeQuery.RawSourceOrder
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.MarkerAddress
noncomputable section

theorem stageTraversalComp {g b : Nat} {t : Term} (h : ordinarySemanticStage g b=some t)
    (M : Henkin (g+2)) : ∃ C, CComp (B:=modelBase M) C (Aperture.PRA.lit (tmCode (OrderTraversal.traversal t))) := by
  have ht := stageTraversalG h
  obtain ⟨A,_,ha⟩ := rootAnnotation M ht
  exact hRootRelated (modelBase M) _ A ha (typedScoped ht)

/-- Literal object-Z_(g+2) proof of the all-step receipt order of the
auxiliary traversal of the exact fixed stage. This is not yet the
structural order-address comparator. -/
theorem stageTraversalStock {g b : Nat} {t : Term} (h : ordinarySemanticStage g b=some t) :
    ∃ q : Pf, infer (Ctx.empty (g+2)) q=some ⟨[],[WO
      (formula (beforeCodePR sourceI (tmCode (OrderTraversal.traversal t))))]⟩ := by
  apply (iffStock _ (by omega)).mpr
  intro M
  let B := modelBase M
  obtain ⟨C,hC⟩ := stageTraversalComp h M
  apply internalKB (B:=B)
  rintro ⟨A,hA⟩
  exact ccompNoPrune _ _ hC (sourcePrune _ _ hA)

#print axioms stageTraversalComp
#print axioms stageTraversalStock
end
end NativeLongAsk.OrderSemantic

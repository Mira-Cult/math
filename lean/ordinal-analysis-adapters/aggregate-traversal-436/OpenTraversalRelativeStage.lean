import OpenTraversalRelativeExponentActual
import OpenStageTraversalStock

/-! Actual source-internal relative well-ordering of every open-stage
position order, for any source-visible well-ordered atom relation.
Transport is along the real typed traversal receipt computation. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal
open NativeLongAsk.OrderSemantic.OpenAggregate.ModelBH
open NativeLongAsk.OrderSemantic.TraversalPosition NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeLongAsk.FinitePlan.Numeric NativeQuery.RawSourceOrder NativeQuery.DependencyWellFounded
open Aperture.Bridge Aperture.Code Aperture.PRA
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

theorem relBadChild {A : Q B→Prop} (av : UnaryVisible B A)
    (atr : AtomTrans A) (air : AtomIrrefl A)
    (awf : NoBad B (fun a b=>A a∧A b∧lessM a b=O))
    (q : Q B) (h : Bad B (RelFamily A q)) :
    ∃ t,Dependency q t∧Bad B (RelFamily A t) := by
  apply Classical.byContradiction
  intro no
  apply localRelNoBad av atr air awf q _ h
  intro arity n p hp hb
  exact no ⟨childTarget q p,⟨arity,n,p,hp,rfl⟩,hb⟩

def relTransport {A : Q B→Prop} (av : UnaryVisible B A) (atr : AtomTrans A)
    (air : AtomIrrefl A) (awf : NoBad B (fun a b=>A a∧A b∧lessM a b=O)) : Transport B where
  order := RelFamily A
  orderSeen := relFamilyVisible av
  child := Dependency
  state q t := q=t
  stateSeen _ a b := same a b
  badChild := relBadChild av atr air awf
  childRun := by
    intro q m t e h
    rcases h with ⟨arity,n,p,hp,rfl⟩
    subst t
    exact ⟨childTarget q p,rfl,NativeLongAsk.OrderSemantic.TraversalPath.childRun hp⟩

theorem relativeStageNoBad {g b : Nat} {t : NativeLongAsk.Term} (h : openStageTraversal g b=some t)
    (M : Henkin (g+2)) (A : Q (NativeQuery.GradeTypingBridge.modelBase M)→Prop)
    (av : UnaryVisible (NativeQuery.GradeTypingBridge.modelBase M) A)
    (atr : AtomTrans A) (air : AtomIrrefl A)
    (awf : NoBad (NativeQuery.GradeTypingBridge.modelBase M) (fun a b=>A a∧A b∧lessM a b=O)) :
    NoBad (NativeQuery.GradeTypingBridge.modelBase M)
      (RelFamily A (Aperture.PRA.lit (tmCode t))) := by
  obtain ⟨c,hc⟩:=openStageTraversalComp h M
  exact (relTransport av atr air awf).noBadAt c hc rfl

#print axioms relativeStageNoBad
end
end NativeLongAsk.OrderSemantic.OpenAggregate.ModelTraversal

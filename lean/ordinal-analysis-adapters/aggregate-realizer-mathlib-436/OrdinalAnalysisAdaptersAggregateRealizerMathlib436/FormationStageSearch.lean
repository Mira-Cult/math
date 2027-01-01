import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationTermRosterComputable
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.FormationShapeCoding
import OrdinalAnalysisAdaptersAggregateClock436.ClockStageSelection
import ArithmeticCodingMathlib.CertifiedSearchComputability

/-! Actual first-stage placement of a given shape in the finite
grammar. This is source placement, not the target notation generator. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrdinalAnalysis OrderFormation
open NativeQuery.NativeAnnotationErasure
open Aperture.Code Aperture.ComputabilityBridge
open scoped NativeQuery.NativeSyntaxPrimcodable

def shapeHitGuard (p : Nat×Term) (b : Nat) : Bool :=
  (termRoster p.1 b b root).any (fun a=>decide (shape a=shape p.2))

theorem shapeHitGuardExact (g b : Nat) (t : Term) :
    shapeHitGuard (g,t) b=(boundedShapeHit g b (shape t)).isSome := by
  unfold shapeHitGuard boundedShapeHit
  rw [termRosterExact,derivTerms,List.any_map,List.isSome_find?]
  rfl

theorem shapeHitGuardComputable : Computable₂ shapeHitGuard := by
  let T := (Nat×Term)×Nat
  have H : Computable (fun p:T=>termRoster p.1.1 p.2 p.2 root) :=
    termRosterComputable.comp ((Computable.fst.comp Computable.fst).pair
      (Computable.snd.pair (Computable.snd.pair (Computable.const root))))
  have hf : Computable (fun p:T×Bool×Term=>decide (shape p.2.2=shape p.1.1.2)) :=
    skeletonMatchComputable.comp (Computable.snd.comp Computable.snd)
      (Computable.snd.comp (Computable.fst.comp Computable.fst))
  have J := Computable.listFoldl (fun p:T=>termRoster p.1.1 p.2 p.2 root) (fun _=>false)
    (fun p b a=>b || decide (shape a=shape p.1.2)) H (Computable.const false)
    (Primrec.or.to_comp.comp (Computable.fst.comp Computable.snd) hf)
  exact J.of_eq fun p=>by
    unfold shapeHitGuard
    have E : ∀ (xs : List Term) (c : Bool),
        xs.foldl (fun b a=>b || decide (shape a=shape p.1.2)) c =
          (c || xs.any (fun a=>decide (shape a=shape p.1.2))) := by
      intro xs; induction xs with
      | nil=>intro c; simp
      | cons a as ih=>intro c; rw [List.foldl_cons,ih,List.any_cons,Bool.or_assoc]
    simpa using E (termRoster p.1.1 p.2 p.2 root) false

theorem shapeStageComputable {B : Type} [Primcodable B] (g : B→Nat) (t : B→Term)
    (hg : Computable g) (ht : Computable t)
    (h : ∀ a,∃ tree : Aggregate.Tree (formation (g a)) root,shape (treeTerm tree)=shape (t a)) :
    Computable (fun a=>selectShapeStage (g a) (shape (t a)) (h a)) := by
  have H : Computable₂ (fun a b=>shapeHitGuard (g a,t a) b) :=
    shapeHitGuardComputable.comp (Computable.pair (hg.comp Computable.fst) (ht.comp Computable.fst)) Computable.snd
  have ex : ∀ a,∃ b,shapeHitGuard (g a,t a) b=true := by
    intro a; obtain ⟨b,hb⟩:=shapeHitComplete (h a); exact ⟨b,(shapeHitGuardExact _ _ _).trans hb⟩
  have J := leastSearchComputable H ex
  exact J.of_eq fun a=>by
    unfold selectShapeStage
    have E : shapeHitGuard (g a,t a) = fun b=>(boundedShapeHit (g a) b (shape (t a))).isSome :=
      funext fun b=>shapeHitGuardExact _ _ _
    congr 1

#print axioms shapeStageComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis

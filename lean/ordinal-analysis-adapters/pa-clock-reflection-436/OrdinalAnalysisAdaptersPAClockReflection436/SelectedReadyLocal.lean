import OrdinalAnalysisAdaptersPAClockReflection436.SelectedSourceLocal
import OrdinalAnalysisAdaptersPAClockReflection436.QuadraticSourceGrow
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M][Model M]

/-- Same literal guard in PaidSourceCode's state-first argument order. -/
def readyMarkerGuard (leaf leafCap keyOf:PR 1):PR 2:=two (markerStateGuardPR leaf leafCap keyOf) (.proj 1) (.proj 0)
theorem readyMarkerGuardExact (leaf leafCap keyOf:PR 1)(s q:M):
    at2 (readyMarkerGuard leaf leafCap keyOf) s q=O↔MarkerStateOK leaf leafCap keyOf q s:=by
  unfold readyMarkerGuard at2
  rw [twoE,Equations.proj,Equations.proj]
  exact markerStateGuardExact _ _ _ _ _

#print axioms readyMarkerGuardExact
def actualMarkerCode (L:CoreLeafOps)(leaf leafCap keyOf seed base weight:PR 1):ReadySourceCode:=
  markerReadyCode L leafCap seed (readyMarkerGuard leaf leafCap keyOf) base weight

/-- Source-specific proof reduction now uses precisely the actual checked
dispatcher local-point theorem, not a member of a hypothetical proof model.
The original finite source seed and its weight are the remaining inputs. -/
theorem actualMarkerLocal (L:CoreLeafOps)(leaf leafCap keyOf seed base weight:PR 1)(q:M)
    (law:DispatcherLocalLaw (M:=M) L leaf leafCap quadraticGrowPR)
    (seedGuard:MarkerStateOK leaf leafCap keyOf q (at1 seed q))
    (seedRank:validM (inflationRank (at1 stateRankPR (at1 seed q)))=O)
    (B4:lit 4≤ₚat1 weight q)(weightBound:lit (formWeight goalGraph)≤ₚat1 weight q):
    ReadySourceLocal (actualMarkerCode L leaf leafCap keyOf seed base weight) q:=by
  constructor
  · exact (readyMarkerGuardExact _ _ _ _ _).mpr seedGuard
  · exact seedRank
  · intro s c guard ns ready
    change at2 (readyMarkerGuard leaf leafCap keyOf) s q=O at guard
    have hg:MarkerStateOK leaf leafCap keyOf q s:=(readyMarkerGuardExact _ _ _ _ _).mp guard
    change lit 4≤ₚc∧at1 base q≤ₚc∧at1 weight q≤ₚc∧at1 stateCap s≤ₚc∧
      _ at ready
    have kBound:stateCapM s≤ₚc:=by rw [stateCapExact] at ready;exact ready.2.2.2.1
    have reserve:markerReserve (at1 weight q) (stateCapM s)≤ₚc:=by
      have rr:=ready.2.2.2.2
      change markerReserve (at1 weight q) (at1 stateCap s)≤ₚc at rr
      rw [stateCapExact] at rr
      exact rr
    have gp:=quadraticGrowPayment (stateCapM s) (at1 weight q) c hg.2.2.2.1 B4 reserve
    have H:=selectedSourceLocalFromLaw L leaf leafCap quadraticGrowPR keyOf quadraticGrowLaw law q s (at1 weight q) c hg ns
      kBound B4 weightBound reserve ready.1 gp
    dsimp only at H
    change at2 (readyMarkerGuard leaf leafCap keyOf) (at2 (stateNextPR L leafCap) s c) q=O∧_
    refine ⟨(readyMarkerGuardExact _ _ _ _ _).mpr H.1,?_⟩
    intro _
    change at1 stateRankPR (at2 (stateNextPR L leafCap) s c)≠Z∧at1 stateCap (at2 (stateNextPR L leafCap) s c)≤ₚc∧
      stepAccept (at2 (stateReceiptPR L) s c)∧topM (at2 (stateReceiptPR L) s c)=inflationRank (at1 stateRankPR s)∧
      bottomM (at2 (stateReceiptPR L) s c)=inflationLimit (at1 stateRankPR (at2 (stateNextPR L leafCap) s c))∧baseM (at2 (stateReceiptPR L) s c)≤ₚc
    simp only [stateRankExact,stateCapExact]
    exact H.2
#print axioms actualMarkerLocal
attribute [local irreducible] goalGraph formWeight
abbrev fixedGoalWeightPR : PR 1:=constant (formWeight goalGraph+4)
#print axioms fixedGoalWeightPR
private theorem constantWeightBounds (n:Nat)(q:M):lit 4≤ₚat1 (constant (n+4)) q∧lit n≤ₚat1 (constant (n+4)) q:=by
  have ce:at1 (constant (n+4)) q=lit (n+4):=constE _ _
  rw [ce]
  change S (S (S (S (Z:M))))≤ₚS (S (S (S (lit n:M))))∧lit n≤ₚS (S (S (S (lit n:M))))
  exact ⟨leSucc (leSucc (leSucc (leSucc (leZ _)))),leTrans (leStep _) (leTrans (leStep _) (leTrans (leStep _) (leStep _)))⟩
#print axioms constantWeightBounds
set_option linter.defProp false in
def fixedGoalWeightBounds (q:M) := constantWeightBounds (formWeight goalGraph) q
#print axioms fixedGoalWeightBounds
set_option linter.defProp false in
def actualMarkerLocalFixed (L:CoreLeafOps)(leaf leafCap keyOf seed base:PR 1)(q:M)
    (law:DispatcherLocalLaw (M:=M) L leaf leafCap quadraticGrowPR)
    (seedGuard:MarkerStateOK leaf leafCap keyOf q (at1 seed q))
    (seedRank:validM (inflationRank (at1 stateRankPR (at1 seed q)))=O) :=
  actualMarkerLocal L leaf leafCap keyOf seed base fixedGoalWeightPR q law seedGuard seedRank (fixedGoalWeightBounds q).1 (fixedGoalWeightBounds q).2
#print axioms actualMarkerLocalFixed
#print axioms actualMarkerLocal
end PALogic.Spec.PA.Signed.FalsePlan

import SourceProofTransport.Indexed.StockIndexedUnifiedPRTable
import SourceProofTransport.Lazy.StockLazyLogicalPlan

/-! Numeric ordered ThinMap selectors, not first signed formula match. -/
set_option autoImplicit false
set_option warningAsError true
namespace StockCutViewSlots
open Aperture.Bridge (PR)
open Aperture.Code (unary)
open StockIndexedUnifiedFiniteWords (thinWord readWord)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (field matchTag fieldRun matchTagRun inspectNode)
open StockIndexedUnifiedPRPaint (pushPR runPush)
open StockIndexedUnifiedPRTable (priorPR priorEval OnTable appendPR courseCorrect inNodeStrict)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree (Frame ThinMap)

def step : PR 2 :=
  let w := PR.proj 0
  let t := PR.proj 1
  matchTag w 21 (pushPR (field (field w 1) 1) (priorPR w (field w 2) t)) .zero

def slotsPR : PR 1 := appendPR step

def Agrees (w b : Nat) : Prop :=
  ∀ {F G : Frame} (t : ThinMap F G), thinWord t = w → b = vec (routeIndices t)

theorem local_step (w table : Nat) (prev : OnTable Agrees w table) :
    Agrees w (Aperture.Bridge.test step w table) := by
  intro F G t eq
  subst w
  let v := Aperture.Bridge.cons (thinWord t) (Aperture.Bridge.cons table Fin.elim0)
  have v0 : v 0 = thinWord t := rfl
  have v1 : v 1 = table := rfl
  change step.eval v = _
  unfold step
  rw [matchTagRun]
  simp only [PR.eval,v0]
  cases t with
  | nil =>
    have z : StockIndexedUnifiedPRArithmetic.inspectWord 0 0 = 0 := by
      change StockIndexedUnifiedPRArithmetic.inspectWord (vec []) 0 = 0
      rw [StockIndexedUnifiedPRArithmetic.inspectVec]
      rfl
    rw [thinWord,z,ite_eq_right (by decide : (0 : Nat) ≠ 21)]
    rfl
  | cons p m =>
    rw [thinWord,inspectNode]
    change (if (21 : Nat) = 21 then _ else 0) = _
    rw [ite_eq_left rfl,runPush,fieldRun,fieldRun,priorEval,fieldRun]
    simp only [PR.eval,v0,v1,thinWord,readWord,inspectNode,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
    have below : thinWord m < thinWord (.cons p m) := inNodeStrict 21 _ _ (by simp)
    have q := prev (thinWord m) below m rfl
    exact congrArg (fun y => Aperture.Batch.encode p.slot y + 1) q

theorem exact {F G : Frame} (m : ThinMap F G) :
    unary slotsPR (thinWord m) = vec (routeIndices m) :=
  courseCorrect step Agrees local_step (thinWord m) m rfl

#print axioms exact
end StockCutViewSlots

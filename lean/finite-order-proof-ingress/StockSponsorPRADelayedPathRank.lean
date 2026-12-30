import StockSponsorPRADelayedPathHeight
/-!
**Search terms** · EqSubst | historical Relate | descriptor height | move and ask bounds
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
namespace StockSponsor.PRA.Delayed.Paths
open Aperture.PRA
open StockD4NominalSourceLegal (nominalScope cons_iff)
open StockModelOrderedCat (size size_cons size_zero)
open StockPairRaw (cons_eta)
open Numeric
variable {M : Type} [Ops M] [Model M]

open Aperture.Bridge (PR)
open StockIndexedSourcePRScope (formPR formStep natPR termPR testTag compareCoord)
open StockIndexedSourcePRWell (wfPR depthTest depthTestStep)
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
open StockLegacyInitGate (equalEval)
open StockWordFields (const_model)
open StockStackGo (lit_eq)
attribute [local instance] Classical.propDecidable


open StockIndexedUnifiedPRTable (priorPR)
open StockIndexedSourcePRScope (srcField)
open StockIndexedUnifiedPRRawRoles (big)
open Aperture.Code (inc)

open ReadLinear (scale askLimit)
def askCost (h : M) := S (timesM (lit 3) h)
def moveCost (h k : M) := S (S (timesM (lit 7) h ⊕ₚ timesM (lit 3) k))
def askRank (s d : M) := timesM (scale s) (askCost (ht d))
def moveRank (s d q : M) := timesM (scale s) (moveCost (ht d) (ht q))
def moveLimit (s d q : M) :=
  timesM (scale s) ((timesM (lit 7) d ⊕ₚ timesM (lit 3) q) ⊕ₚ lit 2)

theorem budget_ask (s d : M) : askRank s d ≤ₚ askLimit s d := by
  unfold askRank askCost askLimit
  apply timesM_mono_right
  rw [lit_succ 1,lit_one,O,addS,addS,addZ]
  exact leSucc (leTrans (timesM_mono_right _ (ht_le _)) (leStep _))

theorem budget_move (s d q : M) : moveRank s d q ≤ₚ moveLimit s d q := by
  unfold moveRank moveCost moveLimit
  apply timesM_mono_right
  rw [lit_succ 1,lit_one,O,addS,addS,addZ]
  exact leSucc (leSucc (add_le_add_M (timesM_mono_right _ (ht_le _))
    (timesM_mono_right _ (ht_le _))))

theorem strict_scale (s : M) {x y : M} (lt : x <ₚ y) :
    timesM (scale s) x <ₚ timesM (scale s) y := by
  have h := timesM_mono_right (scale s) lt
  change timesM _ (S _) ≤ₚ _ at h
  rw [timesM_S_right,scale,addS] at h
  exact leTrans (leSucc (leParts _ _)) h

theorem ask_to_read (s d q : M) :
    askRank s q <ₚ moveRank s d q := by
  apply strict_scale
  exact leSucc (leSucc (leParts' _ _))

theorem shift_cost {h k a b : M} (small : h <ₚ a) (raised : k ≤ₚ S (S b)) :
    moveCost h k <ₚ moveCost a b := by
  refine leTrans ?_ (leSucc (leSucc (add_le_add_M (timesM_mono_right (lit 7) small)
    (leR (timesM (lit 3) b)))))
  change S (S (S (_ ⊕ₚ _))) ≤ₚ S (S (timesM _ (S h) ⊕ₚ _))
  refine leTrans (leSucc (leSucc (leSucc (add_le_add_M (leR _) (timesM_mono_right _ raised))))) ?_
  rw [timesM_S_right,timesM_S_right,timesM_S_right]
  simp only [lit_succ,lit_zero,addS,addZ,addSucc]
  exact leR _

theorem scale_three (a b : M) :
    timesM (timesM (lit 3) a) b = timesM a (timesM (lit 3) b) := by
  refine Model.induction (fun x => timesM (timesM (lit 3) a) x = timesM a (timesM (lit 3) x))
    (by unfold timesM; pra_matrix) ?_ ?_ b
  · rw [timesM_Z_right,timesM_Z_right,timesM_Z_right]
  intro x ih
  rw [timesM_S_right,ih,timesM_S_right]
  simp only [lit_succ,lit_zero,timesM_S_left,timesM_Z_left,addS,addZ,timesM_S_right,addAssoc]

theorem move_to_set (s d x y : M) :
    moveRank s d (node2M 0 x y) <ₚ askRank (S s) d := by
  unfold askRank moveRank
  rw [ht_read]
  have e : timesM (lit 3) (scale s) ≤ₚ scale (S s) := by
    unfold scale
    rw [periodM_S]
    exact leTrans (leStep _) (leStep _)
  refine leTrans ?_ (timesM_mono_left e _)
  rw [scale_three]
  apply strict_scale
  unfold moveCost askCost
  rw [timesM_Z_right,addZ]
  simp only [lit_succ,lit_zero,timesM_S_left,timesM_Z_left,addS,addZ,addSucc,addAssoc]
  iterate 3 apply leSucc
  exact leTrans (leParts' _ _) (leParts' _ _)

theorem sub_move (s : M) {d e q r : M} (lt : ht e <ₚ ht d) (le : ht r ≤ₚ S (S (ht q))) :
    moveRank s e r <ₚ moveRank s d q := strict_scale _ (shift_cost lt le)

#print axioms budget_ask
#print axioms budget_move
#print axioms move_to_set
#print axioms ask_to_read
#print axioms sub_move
end StockSponsor.PRA.Delayed.Paths

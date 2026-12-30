import StockSponsorPRADelayedRequests

/-!
**Search terms** · start delivery | pending carry | recursive arithmetic branch
-/
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.PRA.Delayed.Linked
open Aperture.Bridge (PR)
open Aperture.Code (one two pair)
open Aperture.PRA
open StockIndexedUnifiedPRTableAt (appendAt tableAt)
attribute [local instance] Classical.propDecidable
variable {M : Type} [Ops M] [Model M]
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000


open Static (Rep)
open Static.Numerals (Gauge)
open RichGentzen (Br E Line)
variable {a b c d e : M → M}

variable {P Q : M → Prop} {D n : M}

open NumberRank (runc)
variable {p t v H T : M}
noncomputable section


theorem layerTag (i : Nat) (a p : M) : fieldM (layer i a p) 0 = lit i := fieldM_node4_0 ..
theorem layerData (i : Nat) (a p : M) : fieldM (layer i a p) 3 = a := fieldM_node4_3 ..
theorem layerTail (i : Nat) (a p : M) : fieldM (layer i a p) 4 = p := fieldM_node4_4 ..
theorem holdTag (a p : M) : fieldM (hold a p) 0 = lit 3 := fieldM_node4_0 ..
theorem holdData (a p : M) : fieldM (hold a p) 3 = a := fieldM_node4_3 ..
theorem holdTail (a p : M) : fieldM (hold a p) 4 = p := fieldM_node4_4 ..

theorem plusLoad (a p : M) : load (layer 1 a p) = NumberRank.plus (load p) a := by
  rw [load_plus _ (layerTag ..),layerTail,layerData]
theorem timesLoad (a p : M) : load (layer 2 a p) = NumberRank.mul (load p) a := by
  rw [load_mul _ (layerTag ..),layerTail,layerData]
theorem carryLoad (a p : M) : load (hold a p) = NumberRank.carry (load p) := by
  rw [load_carry _ (holdTag ..),holdTail]

theorem groundView (w x : M) : view (gauge w) x = eApM w x := by
  rw [view,top,arg,col,gauge,fieldM_node2_1,fieldM_node2_2,fold_zero]

theorem Setup.starting (u : Setup D n P Q) (p H T : M)
    (l : Ticket D n P Q (load p) (addBase p H T))
    (r : Ticket D n P Q (load p) (mulBase p H T)) :
    Start D n Q p H T := by
  intro g root pend
  rcases ((u.gauges p).mp g).2 with h | ⟨q,⟨h|h,t⟩|⟨h,t⟩⟩
  · rw [h,start_ground,groundView]
    exact idle _ _ _ root.2.2.2
  · rw [h,result_startPlus _ _ (layerTag ..),layerTail,layerData,view_plus]
    rw [h,plusLoad,addBase] at l
    rw [layerTail,layerData,afterMove,ticket] at l
    rw [h,pending_layer _ _ _ _ (by decide) (by decide)] at pend
    have x := u.terms.safe t
    exact u.join q root x (x.add Numeric.stable_zero.1) (followAdd_line ..)
      (l.working (NumberRank.start_plus ..) t q root pend)
  · rw [h,result_startTimes _ _ (layerTag ..),layerTail,layerData,view_times]
    rw [h,timesLoad,mulBase] at r
    rw [layerTail,layerData,afterMove,ticket] at r
    rw [h,pending_layer _ _ _ _ (by decide) (by decide)] at pend
    have z := Numeric.stable_zero (M:=M)
    exact u.join q root z.1 ((u.terms.safe t).mul z.1) (followMul_line ..)
      (r.starting (NumberRank.start_times ..) q root pend)
  rw [h,result_startCarry _ _ (holdTag ..),holdTail,holdData,view_hold]
  rw [h,pending_hold] at pend
  exact u.motion q root t (t.add Numeric.stable_zero.1) pend (followAdd_line ..)

#print axioms Setup.starting
end
end StockSponsor.PRA.Delayed.Linked

import StockSponsorPRADelayedStartSound

/-!
**Search terms** · advance delivery | fresh carry | positive predicate preservation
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

theorem Setup.advancing (u : Setup D n P Q) (p v H T : M)
    (l : Ticket D n P Q (load p)
      (addNext (fieldM p 4) (fieldM (fieldM p 3) 1) v H T))
    (r : Ticket D n P Q (load p) (mulNext p v H T))
    (c : Ticket D n P Q (load p) (addNext (fieldM p 4) (fieldM p 3) v H T)) :
    Advance D n Q p v H T := by
  intro g root hv mem
  rcases ((u.gauges p).mp g).2 with h | ⟨q,⟨h|h,t⟩|⟨h,t⟩⟩
  · rw [h,step_ground,groundView]
    rw [h,groundView] at mem
    exact step_ok _ _ _ _ (ShiftMode.stable hv) root.2.2.1 mem
  · rw [h,result_stepPlus _ _ _ (layerTag ..),layerTail,layerData,view_plus]
    rw [h,plusLoad,layerTail,layerData,addNext,afterMove,ticket] at l
    rw [h,view_plus] at mem
    have x := u.terms.safe t
    exact u.join q root (x.add hv).succ (x.add hv.succ) (stepAdd_line ..)
      (l.advancing (NumberRank.step_plus ..) q root (x.add hv) mem)
  · rw [h,result_stepTimes _ _ _ (layerTag ..),layerTail,layerData,view_times]
    rw [h,timesLoad,mulNext,layerTail,layerData,afterMove,ticket] at r
    rw [h,view_times] at mem
    have x := u.terms.safe t
    have cv := x.mul hv
    have call := r.working (by rw [carryLoad]; exact NumberRank.step_times ..) t
      (u.gauges.carry q cv) root ((pending_hold ..).mpr mem)
    rw [view_hold] at call
    exact u.join q root (cv.add x) (x.mul hv.succ) (stepMul_line ..) call
  rw [h,result_stepCarry _ _ _ (holdTag ..),holdTail,holdData,view_hold]
  rw [h,carryLoad,holdTail,holdData,addNext,afterMove,ticket] at c
  rw [h,view_hold] at mem
  exact u.join q root (t.add hv).succ (t.add hv.succ) (stepAdd_line ..)
    (c.advancing (NumberRank.step_carry _) q root (t.add hv) mem)

#print axioms Setup.advancing
end
end StockSponsor.PRA.Delayed.Linked

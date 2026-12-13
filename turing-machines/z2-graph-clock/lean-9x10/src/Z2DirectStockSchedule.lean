import Z2DonorPredecessor93
import Z2DirectStockDonorCopies
import Z2DirectStockDonorHeader
import Z2DirectStockDonorCredit
namespace Z2DirectStockSchedule
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DirectStockDonorPaint (encode)
open Z2DirectStockDonorCopies (encodePatch copyX copyR)
open Z2DirectStockDonorHeader (headerExact)
open Z2DirectStockDonorCredit (creditExact)
open Z2DonorPredecessor93
open Z2DonorSchedule93Exact Z2HeaderCaller93Exact

private theorem noMarkSkip {t : Tape} {h : Int} (ink : t h=31) (prev : t (h-1)≠1) :
    Trace (C 7 h (encode t)) 1 (C 7 (h+1) (encode (patch t h 3))) [] := by
  have col : encode t h=6 := by simp [encode,ink,Z2DirectStockStock.color]
  have eq := encodePatch t h 3 3 (.inl (by simp [ink]))
    (by simp [encode,patch,show h-1≠h by omega,prev,Z2DirectStockStock.color])
  rw [eq]
  exact Z2DirectStockCommit.suppressedR (encode t) h col

theorem run {last h E E' : Int} {t v : Tape}
    (sched : Schedule last h E t E' v) (owners : Owned last h E t) :
    ∃ k, Trace (C 7 h (encode t)) k (C 7 last (encode v)) [] := by
  induction sched with
  | ready => exact ⟨0,⟨rfl,rfl⟩⟩
  | @skipR h E E' t result behind ink _ ih =>
    obtain ⟨s,r⟩ := ih (suppressOwned owners behind)
    exact ⟨1+s,(noMarkSkip ink owners.headPred).comp r⟩
  | @copyX h E' t result n behind ink blank safe _ ih =>
    have only := appendOwned owners behind ink (by decide) (by decide : (2:Nat)≠1)
    rw [show h+(n:Int)+1+1=h+(n:Int)+2 by omega] at only
    obtain ⟨s,r⟩ := ih only
    exact ⟨_,(copyX t h n ink blank safe).comp r⟩
  | @copyR h E' t result n behind ink blank safe _ ih =>
    have pred : t (h+(n:Int))≠1 := by
      simpa only [show h+(n:Int)+1-1=h+(n:Int) by omega] using owners.endPred
    have only := appendOwned owners behind ink (by decide) (by decide : (3:Nat)≠1)
    rw [show h+(n:Int)+1+1=h+(n:Int)+2 by omega] at only
    obtain ⟨s,r⟩ := ih only
    exact ⟨_,(copyR t h n ink owners.headPred blank pred safe).comp r⟩
  | @credit h E' t result n behind ink blank safe _ ih =>
    obtain ⟨k,p⟩ := creditExact t h n ink blank safe
    obtain ⟨s,r⟩ := ih (creditedOwned owners behind)
    exact ⟨k+s,p.comp r⟩
  | @header h w out E' t result f tailLen atLast ink lastInk roster reading op right blank _ ih =>
    have len : out.length=w.length := (Z2HeaderWave93Exact.passExact t (h+1) .first (modeOf f) w out reading op).1
    have pos : 0<w.length := by
      cases roster with
      | last b => cases b <;> simp
      | more b _ => cases b <;> simp
    have safeAfter := strictOwned owners atLast len pos
    rw [show last+(tailLen:Int)+1+2=last+(tailLen:Int)+3 by omega] at safeAfter
    obtain ⟨p,r⟩ := ih safeAfter
    have last := lastInk
    rw [atLast] at last right blank
    have noTag (x : Int) (lo : h+1+(w.length:Int)<x)
        (hi : x<h+1+(w.length:Int)+(tailLen:Int)+1) (ink : t x=3) : t (x-1)≠1 :=
      owners.rods x (by omega) (by omega) ink
    have leg := headerExact false t h w out tailLen roster reading ink f op last right noTag blank
    rw [←atLast] at leg
    exact ⟨_,leg.comp r⟩

/-- A nonwarm refund may leave every 1 in [h,last) outstanding.
    Its first active donor is necessarily X or header. -/
theorem runHot {last h E E' : Int} {t v : Tape}
    (sched : Schedule last h E t E' v) (owners : Owned last h E t)
    (first : t h=1 ∨ t h=2) :
    ∃ k, Trace (C 7 h (strip (encode t) h last due)) k (C 7 last (encode v)) [] := by
  cases sched with
  | ready =>
    rw [show strip (encode t) last last due=encode t from Z2DirectStockHot.empty true (encode t) last]
    exact ⟨0,⟨rfl,rfl⟩⟩
  | skipR _ ink _ => omega
  | copyR _ ink _ _ _ => omega
  | credit _ ink _ _ _ => omega
  | @copyX h E' t result n behind ink blank safe rest =>
    have only := appendOwned owners behind ink (by decide) (by decide : (2:Nat)≠1)
    rw [show h+(n:Int)+1+1=h+(n:Int)+2 by omega] at only
    obtain ⟨s,r⟩ := run rest only
    exact ⟨_,(Z2DirectStockDonorCopies.startX t h last n behind (le_of_lt owners.extent)
               ink blank safe).comp r⟩
  | @header h w out E' t result f tailLen atLast ink lastInk roster reading op right blank rest =>
    have len : out.length=w.length := (Z2HeaderWave93Exact.passExact t (h+1) .first (modeOf f) w out reading op).1
    have pos : 0<w.length := by
      cases roster with
      | last b => cases b <;> simp
      | more b _ => cases b <;> simp
    have safeAfter := strictOwned owners atLast len pos
    rw [show last+(tailLen:Int)+1+2=last+(tailLen:Int)+3 by omega] at safeAfter
    obtain ⟨p,r⟩ := run rest safeAfter
    have last := lastInk
    rw [atLast] at last right blank
    have noTag (x : Int) (lo : h+1+(w.length:Int)<x)
        (hi : x<h+1+(w.length:Int)+(tailLen:Int)+1) (ink : t x=3) : t (x-1)≠1 :=
      owners.rods x (by omega) (by omega) ink
    have leg := headerExact true t h w out tailLen roster reading ink f op last right noTag blank
    rw [←atLast] at leg
    exact ⟨_,leg.comp r⟩

end Z2DirectStockSchedule
#print axioms Z2DirectStockSchedule.run

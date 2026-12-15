import Z2DirectStockFence
import Z2DirectStockInstall
namespace Z2DirectStockRestart
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DirectStockFence Z2DirectStockWarm Z2DirectStockInstall

theorem fenceToNext (r s : Nat) (d : Int → Nat)
    (own : ∀ x, (r:Int)+3≤x → x<(r:Int)+(s:Int)+3 → d x=1 ∨ d x=7) :
    Trace (C 11 ((r:Int)+(s:Int)+3) (before r s d)) (2*r*r+21*r+s+54)
      (C 11 (2*(r:Int)+9) (restarted r)) [0] := by
  have a := (cleanupSafe r s d own).comp (warmSafe r)
  have b := a.comp (installSafe r)
  rw [show r+s+4+(2*r+11)+(2*r*r+18*r+39)=2*r*r+21*r+s+54 by omega] at b
  exact b

end Z2DirectStockRestart
#print axioms Z2DirectStockRestart.fenceToNext

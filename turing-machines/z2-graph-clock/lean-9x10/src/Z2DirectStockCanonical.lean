import Z2DirectStockRestart
import Z2PackedRecurrence
namespace Z2DirectStockCanonical
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2PackedRestart Z2ExactPackedGrowth NearPackedCut NearPackedReassembly
open Z2PackedRecurrence (Fence)
open NearWarmLink

def color (a : Nat) : Nat := if a=6 then 7 else if a=2 then 1 else if a=3 then 3 else a
def paint (t : Int→Nat) (x : Int) : Nat := color (t x)

theorem fencePaint (r s : Nat) (t : Int → Nat) :
    paint (Z2Fence93Exact.before r s t)=Z2DirectStockFence.before r s (paint t) := by
  funext x
  simp only [paint,Z2Fence93Exact.before,Z2DirectStockFence.before]
  split_ifs <;> rfl

theorem restartPaint (r : Nat) :
    Z2DirectStockInstall.restarted r=paint (install (r+2)) := by
  funext x
  rw [Z2DirectStockInstall.restartWord]
  simp only [paint,install,show ((r+2:Nat):Int)=r+2 by omega]
  rw [show (r:Int)+2+2=(r:Int)+4 by omega,show (r:Int)+2+3=(r:Int)+5 by omega,
      show (r:Int)+2+4=(r:Int)+6 by omega,show (r:Int)+2+5=(r:Int)+7 by omega,
      show 2*((r:Int)+2)+5=2*(r:Int)+9 by omega]
  split_ifs <;> rfl

theorem register {H : Nat} {q : Config} (F : Fence H q) :
    ∃ n E t, 0<n ∧ Trace (C 11 q.head (paint q.tape)) n (C 11 E (paint t)) [0] ∧
      Graph (H+1) (restart (H+1)) (C 19 E t) := by
  obtain ⟨r,s,a,Hval,e,own⟩ := F
  have h := Z2DirectStockRestart.fenceToNext r s (paint a) (by
    intro x lo hi
    rcases own x lo hi with p|p <;> simp [paint,p,color])
  rw [restartPaint] at h
  have pose : H+1=r+2 := by omega
  have loc : 2*(r:Int)+9=2*((r+2:Nat):Int)+5 := by omega
  rw [loc] at h
  refine ⟨2*r*r+21*r+s+54,2*((r+2:Nat):Int)+5,install (r+2),by omega,?_,?_⟩
  · rw [e]
    change Trace (C 11 ((r:Int)+(s:Int)+3) (paint (Z2Fence93Exact.before r s a))) _
      (C 11 (2*((r+2:Nat):Int)+5) (paint (install (r+2)))) [0]
    rw [fencePaint]
    exact h
  · rw [pose]
    exact graphInstalled (r+2) (by omega)

end Z2DirectStockCanonical
#print axioms Z2DirectStockCanonical.register

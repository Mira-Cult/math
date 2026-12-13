import Z2DirectStockWarm
import Z2DirectStockAppend
namespace Z2DirectStockInstall
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold Z2DirectStockAppend Z2DirectStockWarm
local notation "scan" => Z2WarmExact.scan Z2DirectStockCold.raw
set_option linter.unusedSimpArgs false
def pre (r : Nat) := patch (warmG r) 0 7
def copied (r j : Nat) (x : Int) : Nat :=
  if (r:Int)+7≤x ∧ x<(r:Int)+7+(j:Int) then 3
  else if x=(r:Int)+6 then 1 else pre r x
def restarted (r : Nat) := patch (copied r (r+2)) ((r:Int)+4) 7

theorem preDef (r : Nat) (x : Int) :
    pre r x = if x= -1 then 7 else if x=0 then 7 else if x=1 then 1
      else if 2≤x ∧ x<(r:Int)+4 then 3 else if x=(r:Int)+4 then 5
      else if x=(r:Int)+5 then 1 else 0 := by
  unfold pre patch
  by_cases e : x=0
  · subst x; simp
  · rw [Z2DirectStockWarm.warmExitTape]
    simp [e]

theorem restartWord (r : Nat) (x : Int) :
    restarted r x = if x= -1 ∨ x=0 ∨ x=(r:Int)+4 then 7
      else if x=1 ∨ x=(r:Int)+5 ∨ x=(r:Int)+6 then 1
      else if (2≤x ∧ x<(r:Int)+4) ∨ ((r:Int)+7≤x ∧ x<2*(r:Int)+9) then 3 else 0 := by
  rw [show 2*(r:Int)+9=(r:Int)+7+((r+2:Nat):Int) by omega]
  by_cases a:x= -1
  · subst x; simp [restarted,copied,preDef,patch,show (-1:Int)≠(r:Int)+4 by omega,
      show (-1:Int)≠(r:Int)+6 by omega,show ¬ (r:Int)+7≤(-1:Int) by omega]
  by_cases b:x=0
  · subst x; simp [restarted,copied,preDef,patch,show (0:Int)≠(r:Int)+4 by omega,
      show (0:Int)≠(r:Int)+6 by omega,show ¬ (r:Int)+7≤(0:Int) by omega]
  by_cases c:x=(r:Int)+4
  · simp [restarted,patch,c]
  by_cases d:x=1
  · subst x; simp [restarted,copied,preDef,patch,show (1:Int)≠(r:Int)+4 by omega,
      show (1:Int)≠(r:Int)+6 by omega,show ¬ (r:Int)+7≤(1:Int) by omega]
  by_cases e:x=(r:Int)+5
  · have off : ¬ ((r:Int)+7≤x) := by omega
    simp [restarted,copied,preDef,patch,a,b,c,d,e,off,show x≠(r:Int)+6 by omega,show (r:Int)+5≠ -1 by omega,show (r:Int)+5≠0 by omega]
  by_cases f:x=(r:Int)+6
  · have off : ¬ ((r:Int)+7≤x) := by omega
    simp [restarted,copied,patch,a,b,c,d,e,f,off,show (r:Int)+6≠ -1 by omega,show (r:Int)+6≠0 by omega]
  by_cases hit : (r:Int)+7≤x ∧ x<(r:Int)+7+((r+2:Nat):Int)
  · have z : (2≤x ∧ x<(r:Int)+4) ∨ ((r:Int)+7≤x ∧ x<(r:Int)+7+((r+2:Nat):Int)) := Or.inr hit
    simp only [restarted,patch,copied,if_neg c,if_pos hit,if_neg (show ¬ (x= -1 ∨ x=0 ∨ x=(r:Int)+4) by omega),
      if_neg (show ¬ (x=1 ∨ x=(r:Int)+5 ∨ x=(r:Int)+6) by omega),if_pos z]
  · have z : ((2≤x ∧ x<(r:Int)+4) ∨ ((r:Int)+7≤x ∧ x<(r:Int)+7+((r+2:Nat):Int))) ↔
        (2≤x ∧ x<(r:Int)+4) := or_iff_left hit
    simp only [restarted,patch,copied,if_neg c,if_neg hit,if_neg f,preDef,if_neg a,if_neg b,if_neg d,if_neg e,
      if_neg (show ¬ (x= -1 ∨ x=0 ∨ x=(r:Int)+4) by omega),
      if_neg (show ¬ (x=1 ∨ x=(r:Int)+5 ∨ x=(r:Int)+6) by omega),z]

private theorem preSub (r : Nat) (x : Int) (high : 2≤x) :
    pre r x = if x<(r:Int)+4 then 3 else if x=(r:Int)+4 then 5
      else if x=(r:Int)+5 then 1 else 0 := by
  simp [preDef,high,show x≠ -1 by omega,show x≠0 by omega,show x≠1 by omega]

private theorem preAlphabet (r : Nat) (x : Int) (lo : 2≤x) (hi : x<(r:Int)+6) :
    pre r x=3 ∨ pre r x=1 ∨ pre r x=5 := by
  rw [preSub r x lo]
  by_cases a:x<(r:Int)+4
  · simp [a]
  by_cases b:x=(r:Int)+4
  · simp [a,b]
  have e : x=(r:Int)+5 := by omega
  simp [a,b,e]

private theorem copiedAlphabet (r j : Nat) (x : Int)
    (lo : 2≤x) (hi : x<(r:Int)+7+(j:Int)) :
    copied r j x=3 ∨ copied r j x=1 ∨ copied r j x=5 := by
  by_cases a : (r:Int)+7≤x
  · simp [copied,a,hi]
  by_cases b : x=(r:Int)+6
  · simp [copied,a,b]
  simpa [copied,a,b] using preAlphabet r x lo (by omega)

private theorem firstX (r : Nat) :
    Trace (C 6 0 (hotG r)) (2*r+12) (C 7 2 (copied r 0)) [] := by
  have boot : Trace (C 6 0 (hotG r)) 1 (C 7 1 (strip (pre r) 1 2 due)) [] := by
    have z := one (T:=Z2DirectStockCold.raw)
      (show hotG r 0=8 by simp [hotG,warmG,warmF,warmE,warmD,patch,show (0:Int)≠(r:Int)+3 by omega,
         show (0:Int)≠(r:Int)+4 by omega,show (0:Int)≠(r:Int)+5 by omega])
      (show Z2DirectStockCold.raw 6 8=some ⟨7,.right,.work 7,none⟩ by decide)
    have e : patch (hotG r) 0 7=strip (pre r) 1 2 due := by
      funext x
      by_cases e:x=1
      · simp [patch,hotG,e,strip,preDef,due]
      · simp [patch,pre,hotG,e,strip,show ¬(1≤x ∧ x<2) by omega]
    rw [e] at z
    exact z
  have ea : (1:Int)+((r+4:Nat):Int)+1=(r:Int)+6 := by omega
  have ve : pre r ((1:Int)+((r+4:Nat):Int)+1)=0 := by
    rw [ea,preSub r ((r:Int)+6) (by omega)]
    simp [show ¬ (r:Int)+6<(r:Int)+4 by omega,show (r:Int)+6≠(r:Int)+4 by omega,
      show (r:Int)+6≠(r:Int)+5 by omega]
  have cp := Z2DirectStockAppend.taggedX (pre r) 1 2 (r+4) (by omega) (by omega) (by simp [preDef]) ve (by
      intro x lo hi
      rcases preAlphabet r x (by omega) (by omega) with p|p|p <;> simp [p])
  have hp : patch (pre r) (1+((r+4:Nat):Int)+1) 1 = copied r 0 := by
    funext x
    rw [ea]
    simp [patch,copied,show ¬ ((r:Int)+7≤x ∧ x<(r:Int)+7) by omega]
  rw [hp] at cp
  have h := boot.comp cp
  rw [show 1+(2*(r+4)+3)=2*r+12 by omega] at h
  exact h

private theorem rAppend (r j : Nat) (live : j<r+2) :
    Trace (C 7 ((j:Int)+2) (copied r j)) (2*r+11)
      (C 7 (((j+1:Nat):Int)+2) (copied r (j+1))) [] := by
  have rd : copied r j ((j:Int)+2)=3 := by
    have hh : (j:Int)+2<(r:Int)+4 := by omega
    simp [copied,preSub r ((j:Int)+2) (by omega),hh,show ¬ (r:Int)+7≤(j:Int)+2 by omega,
      show (j:Int)+2≠(r:Int)+6 by omega]
  have vz : copied r j ((j:Int)+2+((r+4:Nat):Int)+1)=0 := by
    have a : (j:Int)+2+((r+4:Nat):Int)+1=(r:Int)+7+(j:Int) := by omega
    rw [a]
    simp [copied,preSub r ((r:Int)+7+(j:Int)) (by omega),show ¬ (r:Int)+7+(j:Int)<(r:Int)+4 by omega,
      show (r:Int)+7+(j:Int)≠(r:Int)+4 by omega,
      show (r:Int)+7+(j:Int)≠(r:Int)+5 by omega,
      show (r:Int)+7+(j:Int)≠(r:Int)+6 by omega]
  have cp := ordinaryR (copied r j) ((j:Int)+2) (r+4) rd vz (by
      intro x lo hi
      rcases copiedAlphabet r j x (by omega) (by omega) with p|p|p <;> simp [p])
  have tape : patch (copied r j) ((j:Int)+2+((r+4:Nat):Int)+1) 3 = copied r (j+1) := by
    funext x
    have e : (j:Int)+2+((r+4:Nat):Int)+1=(r:Int)+7+(j:Int) := by omega
    rw [e]
    by_cases xnew:x=(r:Int)+7+(j:Int)
    · have atPos : (r:Int)+7≤x ∧ x<(r:Int)+7+((j+1:Nat):Int) := by omega
      rw [patch,if_pos xnew,copied,if_pos atPos]
    · have same : ((r:Int)+7≤x ∧ x<(r:Int)+7+(j:Int)) ↔
                  ((r:Int)+7≤x ∧ x<(r:Int)+7+((j+1:Nat):Int)) := by omega
      simp [patch,copied,xnew,same]
  rw [tape,show (j:Int)+2+1=(((j+1:Nat):Int)+2) by omega,
    show 2*(r+4)+3=2*r+11 by omega] at cp
  exact cp

private theorem allR (r j : Nat) (cap : j≤r+2) :
    Trace (C 7 2 (copied r 0)) (j*(2*r+11))
      (C 7 ((j:Int)+2) (copied r j)) [] := by
  induction j with
  | zero =>
    simp only [Nat.zero_mul,Int.ofNat_zero,Int.zero_add]
    exact ⟨rfl,rfl⟩
  | succ j ih =>
    have a := (ih (by omega)).comp (rAppend r j (by omega))
    simpa only [Nat.succ_mul,List.nil_append] using a


theorem installSafe (r : Nat) :
    Trace (C 6 0 (hotG r)) (2*r*r+18*r+39) (C 11 (2*(r:Int)+9) (restarted r)) [] := by
  have first := firstX r
  have rest := allR r (r+2) (by omega)
  rw [show ((r+2:Nat):Int)+2=(r:Int)+4 by omega] at rest
  have header : Trace (C 7 ((r:Int)+4) (copied r (r+2))) 1
        (C 11 ((r:Int)+5) (restarted r)) [] := by
    have read : copied r (r+2) ((r:Int)+4)=5 := by
      simp [copied,preSub r ((r:Int)+4) (by omega),show ¬ (r:Int)+7≤(r:Int)+4 by omega,show (r:Int)+4≠(r:Int)+6 by omega]
    have j := one (T:=Z2DirectStockCold.raw) (h:=(r:Int)+4) (t:=copied r (r+2)) read
      (show Z2DirectStockCold.raw 7 5=some ⟨7,.right,.work 11,none⟩ by decide)
    exact j
  have endScan : Trace (C 11 ((r:Int)+5) (restarted r)) (r+4)
      (C 11 (2*(r:Int)+9) (restarted r)) [] := by
    have j := scan 11 ((r:Int)+5) (restarted r) .right (r+4) (by
      intro i hi
      let x := atHead .right ((r:Int)+5) i
      have hx : (r:Int)+5≤x ∧ x<2*(r:Int)+9 := by dsimp [x,atHead]; omega
      change Z2DirectStockCold.raw 11 (restarted r x)=some ⟨restarted r x,.right,.work 11,none⟩
      have j : restarted r x = 1 ∨ restarted r x = 3 := by
        rw [restartWord]
        have out : ¬ (x= -1 ∨ x=0 ∨ x=(r:Int)+4) := by omega
        rw [if_neg out]
        split
        · exact Or.inl rfl
        · have rightR : (r:Int)+7≤x ∧ x<2*(r:Int)+9 := by omega
          simp [rightR]
      rcases j with rd|rd <;> rw [rd] <;> decide)
    rw [show atHead .right ((r:Int)+5) (r+4)=2*(r:Int)+9 by simp [atHead]; omega] at j
    exact j
  have w := (((first.comp rest).comp header).comp endScan)
  rw [show 2*r+12+(r+2)*(2*r+11)+1+(r+4)=2*r*r+18*r+39 by
    simp only [Nat.add_mul,Nat.mul_add]
    rw [show r*(2*r)=2*r*r by rw [←Nat.mul_assoc,Nat.mul_comm r 2]]
    omega] at w
  exact w


end Z2DirectStockInstall
#print axioms Z2DirectStockInstall.installSafe

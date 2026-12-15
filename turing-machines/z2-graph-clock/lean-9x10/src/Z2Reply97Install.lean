import Z2Reply97Warm
import Z2Reply97Detour
import Z2Restart93Exact
set_option linter.unusedSimpArgs false

namespace Z2Reply97Install
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Normal Z2Reply97Ownership
open Z2Reply97DonorBinding Z2Reply97Detour
open Z2Restart93Exact (pre copied preDef restarted restartWord)
private theorem preSub (r : Nat) (x : Int) (high : 2≤x) :
    pre r x = if x<(r:Int)+4 then 3 else if x=(r:Int)+4 then 5
      else if x=(r:Int)+5 then 2 else 0 := by
  simp [preDef,high,show x≠ -1 by omega,show x≠0 by omega,show x≠1 by omega]

private theorem preAlphabet (r : Nat) (x : Int) (lo : 2≤x) (hi : x<(r:Int)+6) :
    pre r x=2 ∨ pre r x=3 ∨ pre r x=5 := by
  rw [preSub r x lo]
  by_cases a:x<(r:Int)+4
  · simp [a]
  by_cases b:x=(r:Int)+4
  · simp [a,b]
  have e : x=(r:Int)+5 := by omega
  simp [a,b,e]

private theorem copiedAlphabet (r j : Nat) (x : Int)
    (lo : 2≤x) (hi : x<(r:Int)+7+(j:Int)) :
    copied r j x=2 ∨ copied r j x=3 ∨ copied r j x=5 := by
  by_cases a : (r:Int)+7≤x
  · simp [copied,a,hi]
  by_cases b : x=(r:Int)+6
  · simp [copied,a,b]
  simpa [copied,a,b] using preAlphabet r x lo (by omega)

private theorem firstX (r : Nat) :
    Bound (cut 1 0 (tG r)) (2*r+12) (cut 23 2 (copied r 0)) := by
  have boot : Bound (cut 1 0 (tG r)) 1 (cut 42 1 (pre r)) :=
    enterDetour (show tG r 0=27 by rw [warmExitTape]; simp)
  have ea : (1:Int)+((r+4:Nat):Int)+1=(r:Int)+6 := by omega
  have ve : pre r ((1:Int)+((r+4:Nat):Int)+1)=0 := by
    rw [ea,preSub r ((r:Int)+6) (by omega)]
    simp [show ¬ (r:Int)+6<(r:Int)+4 by omega,show (r:Int)+6≠(r:Int)+4 by omega,
      show (r:Int)+6≠(r:Int)+5 by omega]
  have cp := ordinaryX (pre r) 1 (r+4) (by simp [preDef]) ve (by
      intro x lo hi
      rcases preAlphabet r x (by omega) (by omega) with p|p|p <;> simp [p])
  have cp := detourFirst (Or.inr (show pre r 1=2 by simp [preDef])) (by omega) cp
  have hp : patch (pre r) (1+((r+4:Nat):Int)+1) 2 = copied r 0 := by
    funext x
    rw [ea]
    simp [patch,copied,show ¬ ((r:Int)+7≤x ∧ x<(r:Int)+7) by omega]
  rw [hp] at cp
  have h := boot.comp cp
  rw [show 1+(2*(r+4)+3)=2*r+12 by omega] at h
  exact h

private theorem rAppend (r j : Nat) (live : j<r+2) :
    Bound (cut 23 ((j:Int)+2) (copied r j)) (2*r+11)
      (cut 23 (((j+1:Nat):Int)+2) (copied r (j+1))) := by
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
      rcases copiedAlphabet r j x (by omega) (by omega) with p|p|p <;> simp [p,Z2DonorCredit93Exact.Admitted])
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
    Bound (cut 23 2 (copied r 0)) (j*(2*r+11))
      (cut 23 ((j:Int)+2) (copied r j)) := by
  induction j with
  | zero =>
    simp only [Nat.zero_mul,Int.ofNat_zero,Int.zero_add]
    exact ⟨rfl,by intro i h; omega⟩
  | succ j ih =>
    have a := (ih (by omega)).comp (rAppend r j (by omega))
    simpa only [Nat.succ_mul] using a


theorem installSafe (r : Nat) :
    Bound (cut 1 0 (tG r)) (2*r*r+18*r+39) (cut 19 (2*(r:Int)+9) (restarted r)) := by
  have first := firstX r
  have rest := allR r (r+2) (by omega)
  rw [show ((r+2:Nat):Int)+2=(r:Int)+4 by omega] at rest
  have header : Bound (cut 23 ((r:Int)+4) (copied r (r+2))) 1
        (cut 19 ((r:Int)+5) (restarted r)) := by
    have read : copied r (r+2) ((r:Int)+4)=5 := by
      simp [copied,preSub r ((r:Int)+4) (by omega),show ¬ (r:Int)+7≤(r:Int)+4 by omega,show (r:Int)+4≠(r:Int)+6 by omega]
    have j := safeOne (h:=(r:Int)+4) (t:=copied r (r+2)) read
      (show raw 23 5=some ⟨6,.right,.work 19,none⟩ by decide) (by decide)
    exact j.1
  have endScan : Bound (cut 19 ((r:Int)+5) (restarted r)) (r+4)
      (cut 19 (2*(r:Int)+9) (restarted r)) := by
    have j := scan 19 ((r:Int)+5) (restarted r) .right (r+4) (by
      intro i hi
      let x := atHead .right ((r:Int)+5) i
      have hx : (r:Int)+5≤x ∧ x<2*(r:Int)+9 := by dsimp [x,atHead]; omega
      change raw 19 (restarted r x)=some ⟨restarted r x,.right,.work 19,none⟩
      have j : restarted r x = 2 ∨ restarted r x = 3 := by
        rw [restartWord]
        have out : ¬ (x= -1 ∨ x=0 ∨ x=(r:Int)+4) := by omega
        rw [if_neg out]
        split
        · exact Or.inl rfl
        · have rightR : (r:Int)+7≤x ∧ x<2*(r:Int)+9 := by omega
          simp [rightR]
      rcases j with rd|rd <;> rw [rd] <;> decide)
    rw [show atHead .right ((r:Int)+5) (r+4)=2*(r:Int)+9 by simp [atHead]; omega] at j
    exact j.1
  have w := (((first.comp rest).comp header).comp endScan)
  rw [show 2*r+12+(r+2)*(2*r+11)+1+(r+4)=2*r*r+18*r+39 by
    simp only [Nat.add_mul,Nat.mul_add]
    rw [show r*(2*r)=2*r*r by rw [←Nat.mul_assoc,Nat.mul_comm r 2]]
    omega] at w
  exact w


end Z2Reply97Install
#print axioms Z2Reply97Install.installSafe

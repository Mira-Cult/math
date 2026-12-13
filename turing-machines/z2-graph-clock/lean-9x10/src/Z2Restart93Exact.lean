import Z2Fence93Exact

set_option linter.unusedSimpArgs false

namespace Z2Restart93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact

/-- A silent rightward append/refund literal.  First the source cell is
    borrowed; return scan is strictly between source and virgin EOF, never
    traversing either the new copy or the source loan before refund. -/
theorem appendRefund (T : Table) (q out back : Nat) (t : Int → Nat)
    (p : Int) (n glyph loan : Nat)
    (read : t p=glyph) (left : T q glyph = some ⟨loan,.right,.work out,none⟩)
    (virgin : t (p+(n:Int)+1)=0) (write : T out 0=some ⟨glyph,.left,.work back,none⟩)
    (refund : T back loan=some ⟨glyph,.right,.work q,none⟩)
    (span : ∀ x, p<x → x<p+(n:Int)+1 →
      T out (t x)=some ⟨t x,.right,.work out,none⟩ ∧
      T back (t x)=some ⟨t x,.left,.work back,none⟩) :
    Leg T (C q p t) (2*n+3) (C q (p+1) (patch t (p+(n:Int)+1) glyph)) [] := by
  let e := p+(n:Int)+1
  let a := patch t p loan
  let b := patch a e glyph
  have pe : p<e := by dsimp [e]; omega
  have middle (x : Int) (lo : p<x) (hi : x<e) : a x=t x ∧ b x=t x := by
    simp [a,b,patch,show x≠p by omega,show x≠e by omega]
  have issue : Leg T (C q p t) 1 (C out (p+1) a) [] := one read left
  have forward : Leg T (C out (p+1) a) n (C out e a) [] := by
    have fw := scan T out (p+1) a .right n (by
      intro i hi
      let x := atHead .right (p+1) i
      have lo : p<x := by dsimp [x,atHead]; omega
      have up : x<e := by dsimp [x,atHead,e]; omega
      change T out (a x) = some ⟨a x,.right,.work out,none⟩
      rw [(middle x lo up).1]
      exact (span x lo up).1)
    rw [show atHead .right (p+1) n=e by dsimp [atHead,e]; omega] at fw
    exact fw
  have send : Leg T (C out e a) 1 (C back (e-1) b) [] :=
    one (show a e=0 by simp [a,patch,show e≠p by omega,show t e=0 from virgin]) write
  have backLeg : Leg T (C back (e-1) b) n (C back p b) [] := by
    have bw := scan T back (e-1) b .left n (by
      intro i hi
      let x := atHead .left (e-1) i
      have lo : p<x := by dsimp [x,atHead,e]; omega
      have up : x<e := by dsimp [x,atHead]; omega
      change T back (b x) = some ⟨b x,.left,.work back,none⟩
      rw [(middle x lo up).2]
      exact (span x lo up).2)
    rw [show atHead .left (e-1) n=p by dsimp [atHead,e]; omega] at bw
    exact bw
  have final : patch b p glyph=patch t e glyph := by
    funext x
    by_cases hx:x=p
    · subst x; simp [patch,show p≠e by omega,read]
    by_cases he:x=e
    · simp [b,patch,he]
    · simp [a,b,patch,hx,he]
  have pay : Leg T (C back p b) 1 (C q (p+1) (patch t e glyph)) [] := by
    have hh := one (T:=T) (h:=p) (t:=b)
      (show b p=loan by simp [b,a,patch,show p≠e by omega]) refund
    rw [final] at hh
    exact hh
  have total := (((issue.comp forward).comp send).comp backLeg).comp pay
  rw [show 1+n+1+n+1=2*n+3 by omega] at total
  exact total

def pre (r : Nat) := patch (tG r) 0 6
def copied (r j : Nat) (x : Int) : Nat :=
  if (r:Int)+7≤x ∧ x<(r:Int)+7+(j:Int) then 3
  else if x=(r:Int)+6 then 2 else pre r x

theorem preDef (r : Nat) (x : Int) :
    pre r x = if x= -1 then 6 else if x=0 then 6 else if x=1 then 2
      else if 2≤x ∧ x<(r:Int)+4 then 3 else if x=(r:Int)+4 then 5
      else if x=(r:Int)+5 then 2 else 0 := by
  unfold pre patch
  by_cases e : x=0
  · subst x; simp
  · rw [warmExitTape]
    simp [e]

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
    Leg raw (C 1 0 (tG r)) (2*r+12) (C 23 2 (copied r 0)) [] := by
  have boot : Leg raw (C 1 0 (tG r)) 1 (C 23 1 (pre r)) [] :=
    one (show tG r 0=27 by rw [warmExitTape]; simp)
      (show raw 1 27=some ⟨6,.right,.work 23,none⟩ by decide)
  have ea : (1:Int)+((r+4:Nat):Int)+1=(r:Int)+6 := by omega
  have ve : pre r ((1:Int)+((r+4:Nat):Int)+1)=0 := by
    rw [ea,preSub r ((r:Int)+6) (by omega)]
    simp [show ¬ (r:Int)+6<(r:Int)+4 by omega,show (r:Int)+6≠(r:Int)+4 by omega,
      show (r:Int)+6≠(r:Int)+5 by omega]
  have cp := appendRefund raw 23 28 1 (pre r) 1 (r+4) 2 23
    (by simp [preDef]) (by decide) ve
    (by decide) (by decide) (by
      intro x lo hi
      rcases preAlphabet r x (by omega) (by omega) with p|p|p <;> rw [p] <;> decide)
  have hp : patch (pre r) (1+((r+4:Nat):Int)+1) 2 = copied r 0 := by
    funext x
    rw [ea]
    simp [patch,copied,show ¬ ((r:Int)+7≤x ∧ x<(r:Int)+7) by omega]
  rw [hp] at cp
  have h := boot.comp cp
  rw [show 1+(2*(r+4)+3)=2*r+12 by omega] at h
  exact h

private theorem rAppend (r j : Nat) (live : j<r+2) :
    Leg raw (C 23 ((j:Int)+2) (copied r j)) (2*r+11)
      (C 23 (((j+1:Nat):Int)+2) (copied r (j+1))) [] := by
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
  have cp := appendRefund raw 23 25 1 (copied r j) ((j:Int)+2) (r+4) 3 32
    rd (by decide) vz (by decide) (by decide) (by
      intro x lo hi
      rcases copiedAlphabet r j x (by omega) (by omega) with p|p|p <;> rw [p] <;> decide)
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
    Leg raw (C 23 2 (copied r 0)) (j*(2*r+11))
      (C 23 ((j:Int)+2) (copied r j)) [] := by
  induction j with
  | zero => simp [Leg,WordEventSystem.advance,WordEventSystem.wordFrom]
  | succ j ih =>
    have a := (ih (by omega)).comp (rAppend r j (by omega))
    simpa only [Nat.succ_mul,List.nil_append] using a

def restarted (r : Nat) := patch (copied r (r+2)) ((r:Int)+4) 6

theorem restartWord (r : Nat) (x : Int) :
    restarted r x = if x= -1 ∨ x=0 ∨ x=(r:Int)+4 then 6
      else if x=1 ∨ x=(r:Int)+5 ∨ x=(r:Int)+6 then 2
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

theorem installRestart (r : Nat) :
    Leg raw (C 1 0 (tG r)) (2*r*r+18*r+39) (C 19 (2*(r:Int)+9) (restarted r)) [] := by
  have first := firstX r
  have rest := allR r (r+2) (by omega)
  rw [show ((r+2:Nat):Int)+2=(r:Int)+4 by omega] at rest
  have header : Leg raw (C 23 ((r:Int)+4) (copied r (r+2))) 1
        (C 19 ((r:Int)+5) (restarted r)) [] := by
    have read : copied r (r+2) ((r:Int)+4)=5 := by
      simp [copied,preSub r ((r:Int)+4) (by omega),show ¬ (r:Int)+7≤(r:Int)+4 by omega,show (r:Int)+4≠(r:Int)+6 by omega]
    have j := one (T:=raw) (h:=(r:Int)+4) (t:=copied r (r+2)) read
      (show raw 23 5=some ⟨6,.right,.work 19,none⟩ by decide)
    exact j
  have endScan : Leg raw (C 19 ((r:Int)+5) (restarted r)) (r+4)
      (C 19 (2*(r:Int)+9) (restarted r)) [] := by
    have j := scan raw 19 ((r:Int)+5) (restarted r) .right (r+4) (by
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
    exact j
  have w := (((first.comp rest).comp header).comp endScan)
  rw [show 2*r+12+(r+2)*(2*r+11)+1+(r+4)=2*r*r+18*r+39 by
    simp only [Nat.add_mul,Nat.mul_add]
    rw [show r*(2*r)=2*r*r by rw [←Nat.mul_assoc,Nat.mul_comm r 2]]
    omega] at w
  exact w

theorem installPaid (r i : Nat) (hi : i<2*r*r+18*r+39) :
    Paid raw ((system raw 22).advance (C 1 0 (tG r)) i) :=
  (installRestart r).paid_before rfl hi

/-- Complete width-two registered epoch tail, including omitted-X install
    and full canonical first-successor tape. -/
theorem fenceToNext (r s : Nat) (d : Int → Nat)
    (own : ∀ x, (r:Int)+3≤x → x<(r:Int)+(s:Int)+3 → d x=2 ∨ d x=6) :
    Leg raw (C 19 ((r:Int)+(s:Int)+3) (Z2Fence93Exact.before r s d))
      (2*r*r+23*r+s+58) (C 19 (2*(r:Int)+9) (restarted r)) [0] := by
  have h := (Z2Fence93Exact.cleanupAndWarm r s d own).comp (installRestart r)
  rw [show 5*r+s+19+(2*r*r+18*r+39)=2*r*r+23*r+s+58 by omega] at h
  exact h

theorem fenceToNextPaid (r s : Nat) (d : Int → Nat)
    (own : ∀ x, (r:Int)+3≤x → x<(r:Int)+(s:Int)+3 → d x=2 ∨ d x=6)
    (i : Nat) (hi : i<2*r*r+23*r+s+58) :
    Paid raw ((system raw 22).advance
        (C 19 ((r:Int)+(s:Int)+3) (Z2Fence93Exact.before r s d)) i) :=
  (fenceToNext r s d own).paid_before rfl hi

#print axioms fenceToNext
#print axioms fenceToNextPaid
#print axioms appendRefund
#print axioms restartWord
#print axioms installRestart
#print axioms installPaid
end Z2Restart93Exact

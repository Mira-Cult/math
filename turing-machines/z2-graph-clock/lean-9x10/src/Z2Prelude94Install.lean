import Z2Prelude94Warm
import Z2Restart93Exact
set_option linter.unusedSimpArgs false

namespace Z2Prelude94Install
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Prelude94Trace Z2Prelude94Transport
open Z2Restart93Exact (pre copied preDef restarted restartWord)
theorem appendRefund (q out back : Nat) (t : Int → Nat)
    (p : Int) (n glyph loan : Nat)
    (read : t p=glyph) (left : raw q glyph = some ⟨loan,.right,.work out,none⟩)
    (virgin : t (p+(n:Int)+1)=0) (write : raw out 0=some ⟨glyph,.left,.work back,none⟩)
    (refund : raw back loan=some ⟨glyph,.right,.work q,none⟩)
    (span : ∀ x, p<x → x<p+(n:Int)+1 →
      raw out (t x)=some ⟨t x,.right,.work out,none⟩ ∧
      raw back (t x)=some ⟨t x,.left,.work back,none⟩)
    (qSafe : q≠1) (loanSafe : loan≠27) :
    Trace (C q p t) (2*n+3) (C q (p+1) (patch t (p+(n:Int)+1) glyph)) [] := by
  let e := p+(n:Int)+1
  let a := patch t p loan
  let b := patch a e glyph
  have pe : p<e := by dsimp [e]; omega
  have middle (x : Int) (lo : p<x) (hi : x<e) : a x=t x ∧ b x=t x := by
    simp [a,b,patch,show x≠p by omega,show x≠e by omega]
  have issue : Trace (C q p t) 1 (C out (p+1) a) [] := safeOne read left (fun h _ => (qSafe h).elim)
  have forward : Trace (C out (p+1) a) n (C out e a) [] := by
    have fw := safeScanRows (q:=out) (h:=p+1) (t:=a) (d:=.right) (n:=n) (by
      intro i hi
      let x := atHead .right (p+1) i
      have lo : p<x := by dsimp [x,atHead]; omega
      have up : x<e := by dsimp [x,atHead,e]; omega
      change raw out (a x) = some ⟨a x,.right,.work out,none⟩
      rw [(middle x lo up).1]
      exact (span x lo up).1)
    rw [show atHead .right (p+1) n=e by dsimp [atHead,e]; omega] at fw
    exact fw
  have send : Trace (C out e a) 1 (C back (e-1) b) [] :=
    safeOne (show a e=0 by simp [a,patch,show e≠p by omega,show t e=0 from virgin]) write (by simp)
  have backLeg : Trace (C back (e-1) b) n (C back p b) [] := by
    have bw := safeScanRows (q:=back) (h:=e-1) (t:=b) (d:=.left) (n:=n) (by
      intro i hi
      let x := atHead .left (e-1) i
      have lo : p<x := by dsimp [x,atHead,e]; omega
      have up : x<e := by dsimp [x,atHead]; omega
      change raw back (b x) = some ⟨b x,.left,.work back,none⟩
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
  have pay : Trace (C back p b) 1 (C q (p+1) (patch t e glyph)) [] := by
    have hh := safeOne (h:=p) (t:=b)
      (show b p=loan by simp [b,a,patch,show p≠e by omega]) refund (fun _ h=>(loanSafe h).elim)
    rw [final] at hh
    exact hh
  have total := (((issue.comp forward).comp send).comp backLeg).comp pay
  rw [show 1+n+1+n+1=2*n+3 by omega] at total
  exact total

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
    Trace (C 1 0 (tG r)) (2*r+12) (C 23 2 (copied r 0)) [] := by
  have boot : Trace (C 1 0 (tG r)) 1 (C 23 1 (pre r)) [] :=
    safeOne (show tG r 0=27 by rw [warmExitTape]; simp)
      (show raw 1 27=some ⟨6,.right,.work 23,none⟩ by decide)
      (fun _ _ => Z2Prelude94Warm.warmEndpointSafe r (by simp [phase,warmExitTape,C]))
  have ea : (1:Int)+((r+4:Nat):Int)+1=(r:Int)+6 := by omega
  have ve : pre r ((1:Int)+((r+4:Nat):Int)+1)=0 := by
    rw [ea,preSub r ((r:Int)+6) (by omega)]
    simp [show ¬ (r:Int)+6<(r:Int)+4 by omega,show (r:Int)+6≠(r:Int)+4 by omega,
      show (r:Int)+6≠(r:Int)+5 by omega]
  have cp := appendRefund 23 28 1 (pre r) 1 (r+4) 2 23
    (by simp [preDef]) (by decide) ve
    (by decide) (by decide) (by
      intro x lo hi
      rcases preAlphabet r x (by omega) (by omega) with p|p|p <;> rw [p] <;> decide) (by decide) (by decide)
  have hp : patch (pre r) (1+((r+4:Nat):Int)+1) 2 = copied r 0 := by
    funext x
    rw [ea]
    simp [patch,copied,show ¬ ((r:Int)+7≤x ∧ x<(r:Int)+7) by omega]
  rw [hp] at cp
  have h := boot.comp cp
  rw [show 1+(2*(r+4)+3)=2*r+12 by omega] at h
  exact h

private theorem rAppend (r j : Nat) (live : j<r+2) :
    Trace (C 23 ((j:Int)+2) (copied r j)) (2*r+11)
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
  have cp := appendRefund 23 25 1 (copied r j) ((j:Int)+2) (r+4) 3 32
    rd (by decide) vz (by decide) (by decide) (by
      intro x lo hi
      rcases copiedAlphabet r j x (by omega) (by omega) with p|p|p <;> rw [p] <;> decide) (by decide) (by decide)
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
    Trace (C 23 2 (copied r 0)) (j*(2*r+11))
      (C 23 ((j:Int)+2) (copied r j)) [] := by
  induction j with
  | zero =>
    simp only [Nat.zero_mul,Nat.cast_zero,Int.zero_add,Trace,Leg]
    exact ⟨⟨rfl,rfl⟩,by intro i h; omega⟩
  | succ j ih =>
    have a := (ih (by omega)).comp (rAppend r j (by omega))
    simpa only [Nat.succ_mul,List.nil_append] using a


theorem installSafe (r : Nat) :
    Trace (C 1 0 (tG r)) (2*r*r+18*r+39) (C 19 (2*(r:Int)+9) (restarted r)) [] := by
  have first := firstX r
  have rest := allR r (r+2) (by omega)
  rw [show ((r+2:Nat):Int)+2=(r:Int)+4 by omega] at rest
  have header : Trace (C 23 ((r:Int)+4) (copied r (r+2))) 1
        (C 19 ((r:Int)+5) (restarted r)) [] := by
    have read : copied r (r+2) ((r:Int)+4)=5 := by
      simp [copied,preSub r ((r:Int)+4) (by omega),show ¬ (r:Int)+7≤(r:Int)+4 by omega,show (r:Int)+4≠(r:Int)+6 by omega]
    have j := safeOneElse (h:=(r:Int)+4) (t:=copied r (r+2)) read
      (show raw 23 5=some ⟨6,.right,.work 19,none⟩ by decide) (by decide)
    exact j
  have endScan : Trace (C 19 ((r:Int)+5) (restarted r)) (r+4)
      (C 19 (2*(r:Int)+9) (restarted r)) [] := by
    have j := safeScanRows (q:=19) (h:=(r:Int)+5) (t:=restarted r) (d:=.right) (n:=r+4) (by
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


end Z2Prelude94Install
#print axioms Z2Prelude94Install.installSafe

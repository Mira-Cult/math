import Z2Prelude93WarmExact

namespace Z2Fence93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact

def wiped (t : Int → Nat) (h : Int) (n : Nat) : Int → Nat :=
  fun x => if h-(n:Int)<x ∧ x≤h then 0 else t x

theorem emptiedScan (T : Table) (q : Nat) (h : Int) (t : Int → Nat) (n : Nat)
    (arms : ∀ i<n, T q (t (h-(i:Int))) = some ⟨0,.left,.work q,none⟩) :
    Leg T (C q h t) n (C q (h-(n:Int)) (wiped t h n)) [] := by
  induction n with
  | zero =>
    have te : wiped t h 0 = t := by
      funext x
      simp [wiped,show ¬ (h<x ∧ x≤h) by omega]
    simp [te,Leg,WordEventSystem.advance,WordEventSystem.wordFrom]
  | succ n ih =>
    have a := ih (fun i hi => arms i (by omega))
    have rr : wiped t h n (h-(n:Int)) = t (h-(n:Int)) := by simp [wiped]
    have b := one (T:=T) (h:=h-(n:Int)) (t:=wiped t h n) rr (arms n (by omega))
    have eqHead : Direction.left.move (h-(n:Int)) = h-(n+1:Int) := by
      simp [Direction.move]
      omega
    have eqTape : patch (wiped t h n) (h-(n:Int)) 0 = wiped t h (n+1) := by
      funext x
      by_cases xhere : x=h-(n:Int)
      · simp [patch,wiped,xhere,show h-(n+1:Int) < h-(n:Int) by omega,show h-(n:Int)≤h by omega]
      · have same : (h-(n:Int)<x ∧ x≤h) ↔ (h-(n+1:Int)<x ∧ x≤h) := by omega
        simp [patch,wiped,xhere,same]
    rw [eqHead,eqTape] at b
    exact a.comp b

/-- r is retained R count H-1. There are s remaining occupied cells of the
    no-parent tail, encoded as X2 or heading6, to the right of the final R. -/
def before (r s : Nat) (d : Int → Nat) (x : Int) : Nat :=
  if x = -1 then 6 else if x=0 then 6 else if x=1 then 2
  else if 2≤x ∧ x<(r:Int)+3 then 3
  else if (r:Int)+3≤x ∧ x<(r:Int)+(s:Int)+3 then d x else 0

theorem cleanup (r s : Nat) (d : Int → Nat)
    (own : ∀ x, (r:Int)+3≤x → x<(r:Int)+(s:Int)+3 → d x=2 ∨ d x=6) :
    Leg raw (C 19 ((r:Int)+(s:Int)+3) (before r s d)) (r+s+4)
      (C 25 (-1) (tA r)) [] := by
  let E : Int := (r:Int)+(s:Int)+3
  let a := before r s d
  let b := wiped a (E-1) s
  have readE : a E=0 := by
    have o : (r:Int)+3≤E := by dsimp [E]; omega
    have e1 : E ≠ -1 := by dsimp [E]; omega
    have e2 : E ≠ 0 := by dsimp [E]; omega
    have e3 : E ≠ 1 := by dsimp [E]; omega
    have e4 : ¬ E < (r:Int)+3 := by omega
    simp [a,before,e1,e2,e3,e4,E]
  have headStep : Leg raw (C 19 E a) 1 (C 2 (E-1) a) [] := by
    have h := one (T:=raw) (h:=E) (t:=a) readE
      (show raw 19 0 = some ⟨0,.left,.work 2,none⟩ by decide)
    rw [←readE,patch_self] at h
    simpa [Direction.move] using h
  have tail : Leg raw (C 2 (E-1) a) s (C 2 ((r:Int)+2) b) [] := by
    have h := emptiedScan raw 2 (E-1) a s (by
      intro j hj
      let x := E-1-(j:Int)
      have lo : (r:Int)+3≤x := by dsimp [x,E]; omega
      have hi : x<E := by dsimp [x,E]; omega
      have e1 : x≠-1 := by omega
      have e2 : x≠0 := by omega
      have e3 : x≠1 := by omega
      have e4 : ¬ x<(r:Int)+3 := by omega
      have aa : a x=d x := by simp [a,before,e1,e2,e3,e4,lo,show x<(r:Int)+(s:Int)+3 from hi]
      change raw 2 (a x) = _
      rw [aa]
      rcases own x lo hi with v|v <;> rw [v] <;> decide)
    have hx : E-1-(s:Int)=(r:Int)+2 := by dsimp [E]; omega
    rw [hx] at h
    exact h
  have last : b ((r:Int)+2)=3 := by
    have e : E-1-(s:Int)=(r:Int)+2 := by dsimp [E]; omega
    simp [b,wiped,e,a,before,show (r:Int)+2≠ -1 by omega,show (r:Int)+2≠0 by omega,
          show (r:Int)+2≠1 by omega,show 2≤(r:Int)+2 by omega]
  have repayTape : patch b ((r:Int)+2) 0 = tB r := by
    funext x
    have e : E-1-(s:Int)=(r:Int)+2 := by dsimp [E]; omega
    have hLo : (r:Int)+2 < E := by dsimp [E]; omega
    by_cases e1:x= -1
    · subst x; simp [patch,b,wiped,e,a,before,tB,tA,show (-1:Int)≠(r:Int)+2 by omega] <;> omega
    by_cases e2:x=0
    · subst x; simp [patch,tB,show (0:Int)≠(r:Int)+2 by omega,b,wiped,e,a,before] <;> omega
    by_cases e3:x=1
    · subst x; simp [patch,tB,tA,show (1:Int)≠(r:Int)+2 by omega,b,wiped,e,a,before] <;> omega
    by_cases atLast:x=(r:Int)+2
    · subst x
      simp [patch,tB,tA,show (r:Int)+2≠0 by omega,show (r:Int)+2≠ -1 by omega,show (r:Int)+2≠1 by omega]
    by_cases keep:x<(r:Int)+2
    · have noTail : ¬ (r:Int)+3≤x := by omega
      have same : x<(r:Int)+3 := by omega
      simp [patch,b,wiped,e,a,before,tB,tA,e1,e2,e3,atLast,keep,noTail,same,
            show ¬ (r:Int)+2<x by omega]
    by_cases inside:x<E
    · have erased : (r:Int)+2<x ∧ x≤E-1 := by omega
      simp [patch,b,wiped,e,erased,tB,tA,e1,e2,e3,atLast,keep]
    · have notR : ¬ x<(r:Int)+3 := by simpa [E] using (show ¬ x<(r:Int)+3 by dsimp [E] at inside; omega)
      have notWipe : ¬ x≤E-1 := by omega
      simp [patch,b,wiped,e,notWipe,a,before,tB,tA,e1,e2,e3,atLast,keep,notR,show ¬ x<(r:Int)+(s:Int)+3 from inside]
  have lastLeg : Leg raw (C 2 ((r:Int)+2) b) 1 (C 12 ((r:Int)+1) (tB r)) [] := by
    have j := one (T:=raw) (h:=(r:Int)+2) (t:=b) last (show raw 2 3 = some ⟨0,.left,.work 12,none⟩ by decide)
    rw [repayTape,show Direction.left.move ((r:Int)+2)=(r:Int)+1 by simp [Direction.move]; omega] at j
    exact j
  have prefixLeg : Leg raw (C 12 ((r:Int)+1) (tB r)) (r+1) (C 12 0 (tB r)) [] := by
    have j := scan raw 12 ((r:Int)+1) (tB r) .left (r+1) (by
      intro k hk
      let x := atHead .left ((r:Int)+1) k
      have range : 1≤x ∧ x<(r:Int)+2 := by dsimp [x,atHead]; omega
      change raw 12 (tB r x) = some ⟨tB r x,.left,.work 12,none⟩
      by_cases xx : x=1
      · rw [xx,show tB r 1=2 by simp [tB,patch,tA]]; decide
      · rw [show tB r x=3 by
           simp [tB,patch,tA,xx,show x≠0 by omega,show x≠ -1 by omega,show 2≤x by omega,range.2]]
        decide)
    rw [show atHead .left ((r:Int)+1) (r+1)=0 by simp [atHead]] at j
    exact j
  have finish : Leg raw (C 12 0 (tB r)) 1 (C 25 (-1) (tA r)) [] := by
    have j := one (T:=raw) (h:=0) (t:=tB r) (show tB r 0=6 by simp [tB,patch])
      (show raw 12 6 = some ⟨27,.left,.work 25,none⟩ by decide)
    have e : patch (tB r) 0 27 = tA r := by funext x; by_cases hx:x=0 <;> simp [patch,tB,tA,hx]
    simpa [e,Direction.move] using j
  have whole := (((headStep.comp tail).comp lastLeg).comp prefixLeg).comp finish
  rw [show 1+s+1+(r+1)+1=r+s+4 by omega] at whole
  exact whole

theorem cleanupPaid (r s : Nat) (d : Int → Nat)
    (own : ∀ x, (r:Int)+3≤x → x<(r:Int)+(s:Int)+3 → d x=2 ∨ d x=6)
    (i : Nat) (hi : i<r+s+4) :
    Paid raw ((system raw 22).advance (C 19 ((r:Int)+(s:Int)+3) (before r s d)) i) :=
  (cleanup r s d own).paid_before rfl hi

theorem cleanupAndWarm (r s : Nat) (d : Int → Nat)
    (own : ∀ x, (r:Int)+3≤x → x<(r:Int)+(s:Int)+3 → d x=2 ∨ d x=6) :
    Leg raw (C 19 ((r:Int)+(s:Int)+3) (before r s d)) (5*r+s+19)
      (C 1 0 (tG r)) [0] := by
  have both := (cleanup r s d own).comp (warm r)
  rw [show r+s+4+(4*r+15)=5*r+s+19 by omega] at both
  exact both

theorem cleanupAndWarmPaid (r s : Nat) (d : Int → Nat)
    (own : ∀ x, (r:Int)+3≤x → x<(r:Int)+(s:Int)+3 → d x=2 ∨ d x=6)
    (i : Nat) (hi : i<5*r+s+19) :
    Paid raw ((system raw 22).advance (C 19 ((r:Int)+(s:Int)+3) (before r s d)) i) :=
  (cleanupAndWarm r s d own).paid_before rfl hi

#print axioms cleanupAndWarm
#print axioms cleanupAndWarmPaid
#print axioms cleanup
#print axioms cleanupPaid
end Z2Fence93Exact

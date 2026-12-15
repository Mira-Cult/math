import Z2DirectStockWarm
import Z2Fence93Exact
namespace Z2DirectStockFence
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold Z2DirectStockWarm
open Z2Fence93Exact (wiped)
local notation "scan" => Z2WarmExact.scan Z2DirectStockCold.raw
def before (r s : Nat) (d : Int → Nat) (x : Int) : Nat :=
  if x = -1 then 7 else if x=0 then 7 else if x=1 then 1
  else if 2≤x ∧ x<(r:Int)+3 then 3
  else if (r:Int)+3≤x ∧ x<(r:Int)+(s:Int)+3 then d x else 0

theorem cleanupSafe (r s : Nat) (d : Int → Nat)
    (own : ∀ x, (r:Int)+3≤x → x<(r:Int)+(s:Int)+3 → d x=1 ∨ d x=7) :
    Trace (C 11 ((r:Int)+(s:Int)+3) (before r s d)) (r+s+4)
      (C 18 (-1) (hotTurn r)) [] := by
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
  have headStep : Trace (C 11 E a) 1 (C 12 (E-1) a) [] := by
    have h := one (T:=Z2DirectStockCold.raw) (h:=E) (t:=a) readE
      (show Z2DirectStockCold.raw 11 0 = some ⟨0,.left,.work 12,none⟩ by decide)
    rw [←readE,patch_self] at h
    simpa [Direction.move] using h
  have tail : Trace (C 12 (E-1) a) s (C 12 ((r:Int)+2) b) [] := by
    have h := Z2Fence93Exact.emptiedScan Z2DirectStockCold.raw 12 (E-1) a s (by
      intro j hj
      let x := E-1-(j:Int)
      have lo : (r:Int)+3≤x := by dsimp [x,E]; omega
      have hi : x<E := by dsimp [x,E]; omega
      have e1 : x≠-1 := by omega
      have e2 : x≠0 := by omega
      have e3 : x≠1 := by omega
      have e4 : ¬ x<(r:Int)+3 := by omega
      have aa : a x=d x := by simp [a,before,e1,e2,e3,e4,lo,show x<(r:Int)+(s:Int)+3 from hi]
      change Z2DirectStockCold.raw 12 (a x) = _
      rw [aa]
      rcases own x lo hi with v|v <;> rw [v] <;> decide)
    have hx : E-1-(s:Int)=(r:Int)+2 := by dsimp [E]; omega
    rw [hx] at h
    exact h
  have last : b ((r:Int)+2)=3 := by
    have e : E-1-(s:Int)=(r:Int)+2 := by dsimp [E]; omega
    simp [b,wiped,e,a,before,show (r:Int)+2≠ -1 by omega,show (r:Int)+2≠0 by omega,
          show (r:Int)+2≠1 by omega,show 2≤(r:Int)+2 by omega]
  have repayTape : patch b ((r:Int)+2) 0 = warmB r := by
    funext x
    have e : E-1-(s:Int)=(r:Int)+2 := by dsimp [E]; omega
    have hLo : (r:Int)+2 < E := by dsimp [E]; omega
    by_cases e1:x= -1
    · subst x; simp [patch,b,wiped,e,a,before,warmB,warmA,show (-1:Int)≠(r:Int)+2 by omega]; omega
    by_cases e2:x=0
    · subst x; simp [patch,warmB,show (0:Int)≠(r:Int)+2 by omega,b,wiped,e,a,before]; omega
    by_cases e3:x=1
    · subst x; simp [patch,warmB,warmA,show (1:Int)≠(r:Int)+2 by omega,b,wiped,e,a,before]; omega
    by_cases atLast:x=(r:Int)+2
    · subst x
      simp [patch,warmB,warmA,show (r:Int)+2≠0 by omega,show (r:Int)+2≠ -1 by omega,show (r:Int)+2≠1 by omega]
    by_cases keep:x<(r:Int)+2
    · have noTail : ¬ (r:Int)+3≤x := by omega
      have same : x<(r:Int)+3 := by omega
      simp [patch,b,wiped,e,a,before,warmB,warmA,e1,e2,e3,atLast,keep,noTail,same,
            show ¬ (r:Int)+2<x by omega]
    by_cases inside:x<E
    · have erased : (r:Int)+2<x ∧ x≤E-1 := by omega
      simp [patch,b,wiped,e,erased,warmB,warmA,e1,e2,e3,atLast,keep]
    · have notR : ¬ x<(r:Int)+3 := by simpa [E] using (show ¬ x<(r:Int)+3 by dsimp [E] at inside; omega)
      have notWipe : ¬ x≤E-1 := by omega
      simp [patch,b,wiped,e,notWipe,a,before,warmB,warmA,e1,e2,e3,atLast,keep,notR,show ¬ x<(r:Int)+(s:Int)+3 from inside]
  have lastLeg : Trace (C 12 ((r:Int)+2) b) 1 (C 111 ((r:Int)+1) (hotEnd r)) [] := by
    have j := one (T:=Z2DirectStockCold.raw) (h:=(r:Int)+2) (t:=b) last (show Z2DirectStockCold.raw 12 3 = some ⟨9,.left,.work 111,none⟩ by decide)
    have eq : patch b ((r:Int)+2) 9=hotEnd r := by
      unfold hotEnd
      rw [←repayTape]
      funext x; by_cases e:x=(r:Int)+2 <;> simp [patch,e]
    rw [eq,show Direction.left.move ((r:Int)+2)=(r:Int)+1 by simp [Direction.move]; omega] at j
    exact j
  have prefixLeg : Trace (C 111 ((r:Int)+1) (hotEnd r)) (r+1) (C 111 0 (hotBody r)) [] := by
    have val (x : Int) (lo:1≤x) (hi:x<(r:Int)+2) : hotEnd r x = if x=1 then 1 else 3 := by
      by_cases p:x=1
      · simp [hotEnd,warmB,warmA,patch,p,show (1:Int)≠(r:Int)+2 by omega]
      · simp [hotEnd,warmB,warmA,patch,p,show x≠(r:Int)+2 by omega,
              show x≠0 by omega,show x≠ -1 by omega,show 2≤x by omega,hi]
    have j := sweepL 111 (hotEnd r) 1 ((r:Int)+2) (r+1) due (by omega) (by
      intro x lo hi; rw [val x lo hi]; split <;> decide)
    have eq : strip (hotEnd r) 1 ((r:Int)+2) due=hotBody r := by
      funext x
      by_cases e:x=1
      · subst x
        simp [strip,hotBody,patch,val 1 (by omega) (by omega),due,show (1:Int)<(r:Int)+2 by omega]
      by_cases a:1≤x ∧ x<(r:Int)+2
      · simp [strip,hotBody,patch,val x a.1 a.2,due,a,e]
      · simp [strip,hotBody,patch,a,e]
    rw [eq,show (r:Int)+2-1=(r:Int)+1 by omega] at j
    exact j
  have finish : Trace (C 111 0 (hotBody r)) 1 (C 18 (-1) (hotTurn r)) [] := by
    have j := one (T:=Z2DirectStockCold.raw) (h:=0) (t:=hotBody r)
      (show hotBody r 0=7 by simp [hotBody,hotEnd,warmB,patch,show (0:Int)≠(r:Int)+2 by omega])
      (show Z2DirectStockCold.raw 111 7 = some ⟨11,.left,.work 18,none⟩ by decide)
    exact j
  have whole := (((headStep.comp tail).comp lastLeg).comp prefixLeg).comp finish
  rw [show 1+s+1+(r+1)+1=r+s+4 by omega] at whole
  exact whole



end Z2DirectStockFence
#print axioms Z2DirectStockFence.cleanupSafe

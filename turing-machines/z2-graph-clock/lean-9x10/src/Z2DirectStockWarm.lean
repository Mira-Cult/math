import Z2DirectStockCold
namespace Z2DirectStockWarm
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
local notation "scan" => Z2WarmExact.scan Z2DirectStockCold.raw
def warmA (r : Nat) (x : Int) : Nat :=
  if x = -1 then 7 else if x = 0 then 6 else if x = 1 then 1
  else if 2 ≤ x ∧ x < (r : Int)+2 then 3 else 0
def warmB (r : Nat) := patch (warmA r) 0 7
def warmC (r : Nat) := patch (warmB r) ((r : Int)+2) 3
def warmD (r : Nat) := patch (warmC r) 0 8
def warmE (r : Nat) := patch (warmD r) ((r : Int)+3) 3
def warmF (r : Nat) := patch (warmE r) ((r : Int)+4) 5
def warmG (r : Nat) := patch (warmF r) ((r : Int)+5) 1


def hotEnd (r : Nat) := patch (warmB r) ((r:Int)+2) 9
def hotBody (r : Nat) := patch (hotEnd r) 1 12
def hotTurn (r : Nat) := patch (hotBody r) 0 11
def hotG (r : Nat) := patch (warmG r) 1 12

private theorem B_read (r : Nat) (x : Int) (h : 1 ≤ x) : warmB r x = warmA r x := by
  simp [warmB,patch,show x ≠ 0 by omega]
private theorem C_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    warmC r x = warmA r x := by
  simp [warmC,patch,show x ≠ (r:Int)+2 by omega,B_read r x h.1]
private theorem D_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    warmD r x = warmA r x := by
  simp [warmD,patch,show x ≠ 0 by omega,C_read r x h]
private theorem F_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    warmF r x = warmA r x := by
  simp [warmF,warmE,patch,show x ≠ (r:Int)+4 by omega,show x ≠ (r:Int)+3 by omega,D_read r x h]
private theorem A_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    warmA r x = if x = 1 then 1 else 3 := by
  by_cases e : x = 1
  · subst x; simp [warmA]
  · simp [warmA,e,show x ≠ -1 by omega,show x ≠ 0 by omega, show 2 ≤ x by omega,h.2]

private theorem lscanC (r : Nat) :
    Trace (C 3 ((r:Int)+1) (warmC r)) (r+1) (C 3 0 (warmC r)) [] := by
  have z := scan 3 ((r:Int)+1) (warmC r) .left (r+1) (by
    intro i hi
    have hh : 1 ≤ atHead .left ((r:Int)+1) i ∧ atHead .left ((r:Int)+1) i < (r:Int)+2 := by
      simp [atHead]; omega
    simp only [C_read r _ hh,A_read r _ hh]
    split <;> decide)
  rw [show atHead .left ((r:Int)+1) (r+1) = 0 by simp [atHead]] at z
  exact z
private theorem rscanD (r : Nat) :
    Trace (C 4 1 (warmD r)) (r+2) (C 4 ((r:Int)+3) (warmD r)) [] := by
  have z := scan 4 1 (warmD r) .right (r+2) (by
    intro i hi
    let x := atHead .right 1 i
    have hx : 1 ≤ x ∧ x ≤ (r:Int)+2 := by dsimp [x,atHead]; omega
    change Z2DirectStockCold.raw 4 (warmD r x) = some ⟨warmD r x,.right,.work 4,none⟩
    by_cases e : x = (r:Int)+2
    · have h : warmD r x = 3 := by
        simp [warmD,warmC,patch,e,show (r:Int)+2 ≠ 0 by omega]
      simp only [h]; decide
    · have hh : 1 ≤ x ∧ x < (r:Int)+2 := by omega
      simp only [D_read r _ hh,A_read r _ hh]
      split <;> decide)
  rw [show atHead .right 1 (r+2) = (r:Int)+3 by simp [atHead]; omega] at z
  exact z

private theorem one' {q q' a b : Nat} {h h' : Int} {t : Int → Nat}
    {d : Direction} {p : Option Nat}
    (rr : t h = a) (row : Z2DirectStockCold.raw q a = some ⟨b,d,.work q',p⟩)
    (mv : d.move h = h') :
    Trace (C q h t) 1 (C q' h' (patch t h b)) p.toList := by
  rw [← mv]
  exact one rr row

theorem warmSafe (r : Nat) :
    Trace (C 18 (-1) (hotTurn r)) (2*r+11) (C 6 0 (hotG r)) [0] := by
  let E : Int := (r:Int)+2
  let u := patch (hotTurn r) 0 8
  let v := patch u 1 1
  let tD := patch v E 3
  let tE := patch tD (E+1) 3
  let tF := patch tE (E+2) 15
  let tG := patch tF (E+3) 1
  have ep0 : E≠0 := by dsimp [E]; omega
  have ep1 : E≠1 := by dsimp [E]; omega
  have epm : E≠ -1 := by dsimp [E]; omega
  have old : hotTurn r =
      (fun x => if x=0 then 11 else if x=1 then 12 else if x=E then 9 else warmA r x) := by
    funext x
    by_cases x0:x=0
    · simp [hotTurn,patch,x0]
    by_cases x1:x=1
    · simp [hotTurn,hotBody,patch,x1]
    by_cases xe:x=E
    · simp [hotTurn,hotBody,hotEnd,E,patch,xe]
    · simp [hotTurn,hotBody,hotEnd,warmB,patch,E,x0,x1,show x≠(r:Int)+2 from xe]
  have after : patch tG (E+2) 5 = warmG r := by
    funext x
    have c : E+1=(r:Int)+3 := by dsimp [E]; omega
    have d : E+2=(r:Int)+4 := by dsimp [E]; omega
    have e : E+3=(r:Int)+5 := by dsimp [E]; omega
    simp only [tG,tF,tE,tD,v,u,old,warmG,warmF,warmE,warmD,warmC,warmB,c,d,e,patch]
    split_ifs <;> simp_all [warmA]
  have mark : Trace (C 18 (-1) (hotTurn r)) 1 (C 20 0 (hotTurn r)) [0] := by
    have rd : hotTurn r (-1)=7 := by simp [old,warmA,Ne.symm epm]
    have pr := one' (q:=18) (q':=20) (h:= -1) (h':=0) (d:=.right)
      (p:=some 0) (b:=7) rd (by decide) (by decide)
    rwa [←rd,patch_self] at pr
  have p : Trace (C 20 0 (hotTurn r)) 1 (C 21 1 u) [] :=
    one' (q:=20) (q':=21) (h:=0) (h':=1) (d:=.right) (p:=none) (b:=8)
      (show hotTurn r 0=11 by simp [old]) (by decide) (by decide)
  have q : Trace (C 21 1 u) 1 (C 22 2 v) [] :=
    one' (q:=21) (q':=22) (h:=1) (h':=2) (d:=.right) (p:=none) (b:=1)
      (show u 1=12 by simp [u,old,patch]) (by decide) (by decide)
  have run : Trace (C 22 2 v) r (C 22 E v) [] := by
    have z := scan 22 2 v .right r (by
      intro i hi
      let x := atHead .right 2 i
      have xl : 2≤x := by dsimp [x,atHead]; omega
      have xr : x<E := by dsimp [x,atHead,E]; omega
      have read : v x=3 := by
        simp [v,u,old,patch,warmA,show x≠1 by omega,show x≠0 by omega,
          show x≠ -1 by omega,show x≠E by omega,xl,show x<(r:Int)+2 from xr]
      change Z2DirectStockCold.raw 22 (v x)=_
      rw [read]; decide)
    rw [show atHead .right 2 r=E by simp [atHead,E]; omega] at z
    exact z
  have pD : Trace (C 22 E v) 1 (C 23 (E+1) tD) [] :=
    one' (q:=22) (q':=23) (h:=E) (h':=E+1) (d:=.right) (p:=none) (b:=3)
      (show v E=9 by simp [v,u,old,patch,ep0,ep1]) (by decide) rfl
  have pE : Trace (C 23 (E+1) tD) 1 (C 24 (E+2) tE) [] :=
    one' (q:=23) (q':=24) (h:=E+1) (h':=E+2) (d:=.right) (p:=none) (b:=3)
      (show tD (E+1)=0 by
        simp [tD,v,u,old,patch,warmA,show E+1≠E by omega,show E+1≠0 by dsimp [E]; omega,
          show E+1≠1 by dsimp [E]; omega,show E+1≠ -1 by dsimp [E]; omega,
          show ¬ E+1<(r:Int)+2 by dsimp [E]; omega]) (by decide) (by simp [Direction.move]; omega)
  have pF : Trace (C 24 (E+2) tE) 1 (C 25 (E+3) tF) [] :=
    one' (q:=24) (q':=25) (h:=E+2) (h':=E+3) (d:=.right) (p:=none) (b:=15)
      (show tE (E+2)=0 by
        simp [tE,tD,v,u,old,patch,warmA,show E+2≠E by omega,show E+2≠E+1 by omega,
          show E+2≠0 by dsimp [E]; omega,show E+2≠1 by dsimp [E]; omega,
          show E+2≠ -1 by dsimp [E]; omega,show ¬ E+2<(r:Int)+2 by dsimp [E]; omega])
      (by decide) (by simp [Direction.move]; omega)
  have pG : Trace (C 25 (E+3) tF) 1 (C 26 (E+2) tG) [] :=
    one' (q:=25) (q':=26) (h:=E+3) (h':=E+2) (d:=.left) (p:=none) (b:=1)
      (show tF (E+3)=0 by
        simp [tF,tE,tD,v,u,old,patch,warmA,show E+3≠E by omega,show E+3≠E+1 by omega,
          show E+3≠E+2 by omega,show E+3≠0 by dsimp [E]; omega,show E+3≠1 by dsimp [E]; omega,
          show E+3≠ -1 by dsimp [E]; omega,show ¬ E+3<(r:Int)+2 by dsimp [E]; omega])
      (by decide) (by simp [Direction.move]; omega)
  have back : Trace (C 26 (E+2) tG) (r+3) (C 26 1 (warmG r)) [] := by
    have first := one' (q:=26) (q':=26) (h:=E+2) (h':=E+1) (d:=.left) (p:=none) (b:=5)
      (show tG (E+2)=15 by simp [tG,tF,patch]) (by decide) (by simp [Direction.move]; omega)
    rw [after] at first
    have z := scan 26 (E+1) (warmG r) .left (r+2) (by
      intro i hi
      let x := atHead .left (E+1) i
      have xl : 2≤x := by dsimp [x,atHead,E]; omega
      have xr : x≤E+1 := by dsimp [x,atHead]; omega
      have read : warmG r x=3 := by
        rw [←after,patch,if_neg (show x≠E+2 by omega)]
        by_cases c : x=E+1
        · simp [tG,tF,tE,patch,c]
        · by_cases d : x=E
          · simp [tG,tF,tE,tD,patch,d]
          · simp [tG,tF,tE,tD,v,u,old,warmA,patch,d,c,show x≠E+2 by omega,show x≠E+3 by omega,
              show x≠0 by omega,show x≠1 by omega,show x≠ -1 by omega,xl,
              show x<(r:Int)+2 by dsimp [E] at *; omega]
      change Z2DirectStockCold.raw 26 (warmG r x)=_
      rw [read]; decide)
    rw [show atHead .left (E+1) (r+2)=1 by simp [atHead,E]] at z
    have together := first.comp z
    rw [show 1+(r+2)=r+3 by omega] at together
    exact together
  have done : Trace (C 26 1 (warmG r)) 1 (C 6 0 (hotG r)) [] := by
    have z := one' (q:=26) (q':=6) (h:=1) (h':=0) (d:=.left) (p:=none) (b:=12)
      (show warmG r 1=1 by
        rw [warmG,patch,if_neg (show (1:Int)≠(r:Int)+5 by omega),
          F_read r 1 (by omega),A_read r 1 (by omega)]
        simp) (by decide) (by decide)
    exact z
  have chain := (((((((((mark.comp p).comp q).comp run).comp pD).comp pE).comp pF).comp pG).comp back).comp done)
  rw [show 1+1+1+r+1+1+1+1+(r+3)+1=2*r+11 by omega] at chain
  exact chain

theorem warmExitTape (r : Nat) (x : Int) :
    warmG r x =
      (if x = -1 then 7 else if x = 0 then 8 else if x = 1 then 1
       else if 2 ≤ x ∧ x < (r:Int)+4 then 3
       else if x = (r:Int)+4 then 5 else if x = (r:Int)+5 then 1 else 0) := by
  by_cases a : x = (r:Int)+5
  · simp [warmG,patch,a,show (r:Int)+5 ≠ -1 by omega,show (r:Int)+5 ≠ 0 by omega,
          show (r:Int)+5 ≠ 1 by omega,show (r:Int)+5 ≠ (r:Int)+4 by omega]
  by_cases b : x = (r:Int)+4
  · simp [warmG,warmF,patch,b,show (r:Int)+4 ≠ -1 by omega,
          show (r:Int)+4 ≠ 0 by omega,show (r:Int)+4 ≠ 1 by omega]
  by_cases c : x = (r:Int)+3
  · simp [warmG,warmF,warmE,patch,c,show (r:Int)+3 ≠ -1 by omega,
          show (r:Int)+3 ≠ 0 by omega,show (r:Int)+3 ≠ 1 by omega,
          show 2 ≤ (r:Int)+3 by omega]
  by_cases d : x = (r:Int)+2
  · simp [warmG,warmF,warmE,warmD,warmC,patch,d,show (r:Int)+2 ≠ -1 by omega,
          show (r:Int)+2 ≠ 0 by omega,show (r:Int)+2 ≠ 1 by omega,
          show 2 ≤ (r:Int)+2 by omega]
  by_cases f : x = 0
  · subst x; simp [warmG,warmF,warmE,warmD,patch,a,b,c]
  have e : (2 ≤ x ∧ x < (r:Int)+2) ↔ (2 ≤ x ∧ x < (r:Int)+4) := by omega
  simp [warmG,warmF,warmE,warmD,warmC,warmB,warmA,patch,a,b,c,d,f,e]


end Z2DirectStockWarm
#print axioms Z2DirectStockWarm.warmSafe

import Z2Prelude94Trace

namespace Z2Prelude94Warm
open TMLib.Sparse TMLib.Stream Z2Prelude94Trace Z2WarmExact
open Z2Prelude94Safety Z2Prelude94Transport

private theorem B_read (r : Nat) (x : Int) (h : 1 ≤ x) : tB r x = tA r x := by
  simp [tB,patch,show x ≠ 0 by omega]
private theorem C_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    tC r x = tA r x := by
  simp [tC,patch,show x ≠ (r:Int)+2 by omega,B_read r x h.1]
private theorem D_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    tD r x = tA r x := by
  simp [tD,patch,show x ≠ 0 by omega,C_read r x h]
private theorem F_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    tF r x = tA r x := by
  simp [tF,tE,patch,show x ≠ (r:Int)+4 by omega,show x ≠ (r:Int)+3 by omega,D_read r x h]
private theorem A_read (r : Nat) (x : Int) (h : 1 ≤ x ∧ x < (r:Int)+2) :
    tA r x = if x = 1 then 2 else 3 := by
  by_cases e : x = 1
  · subst x; simp [tA]
  · simp [tA,e,show x ≠ -1 by omega,show x ≠ 0 by omega, show 2 ≤ x by omega,h.2]

private theorem rscanB (r : Nat) :
    Trace (C 25 1 (tB r)) (r+1) (C 25 ((r:Int)+2) (tB r)) [] := by
  have z := safeScanRows (q:=25) (h:=1) (t:=tB r) (d:=.right) (n:=r+1) (by
    intro i hi
    have hh : 1 ≤ atHead .right 1 i ∧ atHead .right 1 i < (r:Int)+2 := by
      simp [atHead]; omega
    simp only [B_read r _ hh.1,A_read r _ hh]
    split <;> decide)
  rw [show atHead .right 1 (r+1) = (r:Int)+2 by simp [atHead]; omega] at z
  exact z
private theorem lscanC (r : Nat) :
    Trace (C 1 ((r:Int)+1) (tC r)) (r+1) (C 1 0 (tC r)) [] := by
  have z := safeScanRows (q:=1) (h:=((r:Int)+1)) (t:=tC r) (d:=.left) (n:=r+1) (by
    intro i hi
    have hh : 1 ≤ atHead .left ((r:Int)+1) i ∧ atHead .left ((r:Int)+1) i < (r:Int)+2 := by
      simp [atHead]; omega
    simp only [C_read r _ hh,A_read r _ hh]
    split <;> decide)
  rw [show atHead .left ((r:Int)+1) (r+1) = 0 by simp [atHead]] at z
  exact z
private theorem rscanD (r : Nat) :
    Trace (C 0 1 (tD r)) (r+2) (C 0 ((r:Int)+3) (tD r)) [] := by
  have z := safeScanRows (q:=0) (h:=1) (t:=tD r) (d:=.right) (n:=r+2) (by
    intro i hi
    let x := atHead .right 1 i
    have hx : 1 ≤ x ∧ x ≤ (r:Int)+2 := by dsimp [x,atHead]; omega
    change raw 0 (tD r x) = some ⟨tD r x,.right,.work 0,none⟩
    by_cases e : x = (r:Int)+2
    · have h : tD r x = 3 := by
        simp [tD,tC,patch,e,show (r:Int)+2 ≠ 0 by omega]
      simp only [h]; decide
    · have hh : 1 ≤ x ∧ x < (r:Int)+2 := by omega
      simp only [D_read r _ hh,A_read r _ hh]
      split <;> decide)
  rw [show atHead .right 1 (r+2) = (r:Int)+3 by simp [atHead]; omega] at z
  exact z

private theorem lscanF (r : Nat) :
    Trace (C 1 ((r:Int)+4) (tG r)) (r+4) (C 1 0 (tG r)) [] := by
  have z := safeScanRows (q:=1) (h:=((r:Int)+4)) (t:=tG r) (d:=.left) (n:=r+4) (by
    intro i hi
    let x := atHead .left ((r:Int)+4) i
    have hx : 1 ≤ x ∧ x ≤ (r:Int)+4 := by dsimp [x,atHead]; omega
    change raw 1 (tG r x) = some ⟨tG r x,.left,.work 1,none⟩
    rw [show tG r x = tF r x by simp [tG,patch,show x ≠ (r:Int)+5 by omega]]
    by_cases e : x = (r:Int)+4
    · simp [tF,e,patch]; decide
    by_cases f : x = (r:Int)+3
    · simp [tF,tE,patch,f,show (r:Int)+3 ≠ (r:Int)+4 by omega]; decide
    by_cases g : x = (r:Int)+2
    · simp [tF,tE,tD,tC,patch,g,show (r:Int)+2 ≠ (r:Int)+4 by omega,
            show (r:Int)+2 ≠ (r:Int)+3 by omega,show (r:Int)+2 ≠ 0 by omega]; decide
    have hh : 1 ≤ x ∧ x < (r:Int)+2 := by omega
    simp only [F_read r _ hh,A_read r _ hh]
    split <;> decide)
  rw [show atHead .left ((r:Int)+4) (r+4) = 0 by simp [atHead]] at z
  exact z
private theorem one' {q q' a b : Nat} {h h' : Int} {t : Int → Nat}
    {d : Direction} {p : Option Nat}
    (rr : t h = a) (row : raw q a = some ⟨b,d,.work q',p⟩)
    (mv : d.move h = h') (other : q' ≠ 23) :
    Trace (C q h t) 1 (C q' h' (patch t h b)) p.toList := by
  rw [← mv]
  exact safeOneElse rr row other

theorem warmSafe (r : Nat) :
    Trace (C 25 (-1) (tA r)) (4*r+15) (C 1 0 (tG r)) [0] := by
  have s0 : Trace (C 25 (-1) (tA r)) 1 (C 0 0 (tA r)) [0] := by
    have z := one' (q:=25) (q':=0) (a:=6) (b:=6) (h:= -1) (h':=0)
      (t:=tA r) (d:=.right) (p:=some 0) (by simp [tA]) (by decide) (by decide) (by decide)
    have ht : patch (tA r) (-1) 6 = tA r := by
      calc
        patch (tA r) (-1) 6 = patch (tA r) (-1) (tA r (-1)) := by simp [tA]
        _ = tA r := patch_self _ _
    rw [ht] at z
    exact z
  have s1 : Trace (C 0 0 (tA r)) 1 (C 25 1 (tB r)) [] :=
    one' (d:=.right) (p:=none) (a:=27) (b:=6) (by simp [tA]) (by decide) (by decide) (by decide)
  have s2 : Trace (C 25 ((r:Int)+2) (tB r)) 1 (C 1 ((r:Int)+1) (tC r)) [] :=
    one' (d:=.left) (p:=none) (a:=0) (b:=3)
      (by simp [tB,tA,patch,show (r:Int)+2 ≠ -1 by omega,show (r:Int)+2 ≠ 0 by omega,
                show (r:Int)+2 ≠ 1 by omega])
      (by decide) (by simp [Direction.move]; omega) (by decide)
  have s3 : Trace (C 1 0 (tC r)) 1 (C 0 1 (tD r)) [] :=
    one' (d:=.right) (p:=none) (a:=6) (b:=27)
      (by simp [tC,tB,patch,show (0:Int) ≠ (r:Int)+2 by omega]) (by decide) (by decide) (by decide)
  have s4 : Trace (C 0 ((r:Int)+3) (tD r)) 1 (C 37 ((r:Int)+4) (tE r)) [] :=
    one' (d:=.right) (p:=none) (a:=0) (b:=3)
      (by simp [tD,tC,tB,tA,patch,show (r:Int)+3 ≠ -1 by omega,
                show (r:Int)+3 ≠ 0 by omega,show (r:Int)+3 ≠ 1 by omega,
                show (r:Int)+3 ≠ (r:Int)+2 by omega,show ¬ (r:Int)+3 < (r:Int)+2 by omega])
      (by decide) (by simp [Direction.move]; omega) (by decide)
  have s5 : Trace (C 37 ((r:Int)+4) (tE r)) 1 (C 28 ((r:Int)+5) (tF r)) [] :=
    one' (d:=.right) (p:=none) (a:=0) (b:=5)
      (by simp [tE,tD,tC,tB,tA,patch,show (r:Int)+4 ≠ -1 by omega,
                show (r:Int)+4 ≠ 0 by omega,show (r:Int)+4 ≠ 1 by omega,
                show (r:Int)+4 ≠ (r:Int)+2 by omega,show (r:Int)+4 ≠ (r:Int)+3 by omega,
                show ¬ (r:Int)+4 < (r:Int)+2 by omega])
      (by decide) (by simp [Direction.move]; omega) (by decide)
  have s6 : Trace (C 28 ((r:Int)+5) (tF r)) 1 (C 1 ((r:Int)+4) (tG r)) [] :=
    one' (d:=.left) (p:=none) (a:=0) (b:=2)
      (by simp [tF,tE,tD,tC,tB,tA,patch,show (r:Int)+5 ≠ -1 by omega,
                show (r:Int)+5 ≠ 0 by omega,show (r:Int)+5 ≠ 1 by omega,
                show (r:Int)+5 ≠ (r:Int)+2 by omega,show (r:Int)+5 ≠ (r:Int)+3 by omega,
                show (r:Int)+5 ≠ (r:Int)+4 by omega,show ¬ (r:Int)+5 < (r:Int)+2 by omega])
      (by decide) (by simp [Direction.move]; omega) (by decide)
  have z := s0.comp s1
  have z := z.comp (rscanB r)
  have z := z.comp s2
  have z := z.comp (lscanC r)
  have z := z.comp s3
  have z := z.comp (rscanD r)
  have z := z.comp s4
  have z := z.comp s5
  have z := z.comp s6
  have z := z.comp (lscanF r)
  rw [show 1+1+(r+1)+1+(r+1)+1+(r+2)+1+1+1+(r+4) = 4*r+15 by omega] at z
  exact z


theorem warmEndpointSafe (r : Nat) : SafeEdge (C 1 0 (tG r)) := by
  apply safeAuthor
  right
  change tG r 1=2
  simp [tG,tF,tE,tD,tC,tB,tA,patch,show (1:Int)≠(r:Int)+5 by omega,
    show (1:Int)≠(r:Int)+4 by omega,show (1:Int)≠(r:Int)+3 by omega,
    show (1:Int)≠(r:Int)+2 by omega]

end Z2Prelude94Warm
#print axioms Z2Prelude94Warm.warmSafe

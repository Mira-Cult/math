import Z2DirectStockHot
import Z2DirectStockCold
import Z2DonorBody93Exact
namespace Z2DirectStockAppend
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DonorBody93Exact (Corridor)
private theorem safeKick {q q' a b : Nat} {h : Int} {t : Int→Nat} {d : Direction}
    (rd : t h=a) (r : Z2DirectStockCold.raw q a=some ⟨b,d,.work q',none⟩) :
    Trace (C q h t) 1 (C q' (d.move h) (patch t h b)) [] :=
  one rd r

private theorem idle (c : Config) : Trace c 0 c [] := ⟨rfl,rfl⟩

private theorem scan (q : Nat) (h : Int) (t : Int→Nat) (d : Direction) (n : Nat)
    (rows : ∀ i<n, let a:=t (atHead d h i); Z2DirectStockCold.raw q a=some ⟨a,d,.work q,none⟩) :
    Trace (C q h t) n (C q (atHead d h n) t) [] := by
  induction n with
  | zero => cases d <;> simpa [atHead] using idle (C q h t)
  | succ n ih =>
    have begin := ih (fun i hi=>rows i (by omega))
    have row := rows n (by omega)
    have tick := safeKick (h:=atHead d h n) (t:=t) rfl row
    rw [atHead_succ,patch_self] at tick
    exact begin.comp tick


private theorem append (out back : Nat) (t : Int→Nat) (p : Int) (n glyph loan : Nat)
    (read : t p=glyph)
    (issue : Z2DirectStockCold.raw 7 glyph=some ⟨loan,.right,.work out,none⟩)
    (virgin : t (p+(n:Int)+1)=0)
    (send : Z2DirectStockCold.raw out 0=some ⟨glyph,.left,.work back,none⟩)
    (refund : Z2DirectStockCold.raw back loan=some ⟨glyph,.right,.work 7,none⟩)
    (span : ∀ x, p<x → x<p+(n:Int)+1 →
      Z2DirectStockCold.raw out (t x)=some ⟨t x,.right,.work out,none⟩ ∧
      Z2DirectStockCold.raw back (t x)=some ⟨t x,.left,.work back,none⟩) :
    Trace (C 7 p t) (2*n+3) (C 7 (p+1) (patch t (p+(n:Int)+1) glyph)) [] := by
  let e := p+(n:Int)+1
  let a := patch t p loan
  let b := patch a e glyph
  have middle (x : Int) (lo : p<x) (hi : x<e) : a x=t x ∧ b x=t x := by
    simp [a,b,patch,show x≠p by omega,show x≠e by omega]
  have go := safeKick read issue
  have f := scan out (p+1) a .right n (by
    intro i hi
    let x:=atHead .right (p+1) i
    have low : p<x := by dsimp [x,atHead]; omega
    have high : x<e := by dsimp [x,atHead,e]; omega
    change Z2DirectStockCold.raw out (a x)=some ⟨a x,.right,.work out,none⟩
    rw [(middle x low high).1]
    exact (span x low high).1)
  rw [show atHead .right (p+1) n=e by dsimp [atHead,e]; omega] at f
  have az : a e=0 := by simp [a,patch,show e≠p by dsimp [e]; omega,show t e=0 from virgin]
  have s := safeKick az send
  have k := scan back (e-1) b .left n (by
    intro i hi
    let x:=atHead .left (e-1) i
    have low : p<x := by dsimp [x,atHead,e]; omega
    have high : x<e := by dsimp [x,atHead]; omega
    change Z2DirectStockCold.raw back (b x)=some ⟨b x,.left,.work back,none⟩
    rw [(middle x low high).2]
    exact (span x low high).2)
  rw [show atHead .left (e-1) n=p by dsimp [atHead,e]; omega] at k
  have bl : b p=loan := by simp [a,b,patch,show p≠e by dsimp [e]; omega]
  have x := safeKick bl refund
  have clean : patch b p glyph=patch t e glyph := by
    funext x
    by_cases hx : x=p
    · subst x
      simp [patch,show p≠e by dsimp [e]; omega,read]
    · by_cases ex : x=e
      · simp [b,patch,ex]
      · simp [a,b,patch,hx,ex]
  rw [clean] at x
  have z := (((go.comp f).comp s).comp k).comp x
  simpa [a,b,e,Direction.move,show 1+n+1+n+1=2*n+3 by omega] using z

/-- The first donor-X copy carries a contiguous interval of outstanding
    6/1 writes. It discharges every one before reaching the fresh end. -/
theorem taggedX (t : Int→Nat) (p c : Int) (n : Nat) (lo:p<c) (hi:c≤p+(n:Int)+1)
    (read : t p=1) (virgin : t (p+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,4,5,6] t p (p+(n:Int)+1)) :
    Trace (C 7 p (strip t p c due)) (2*n+3) (C 7 (p+1) (patch t (p+(n:Int)+1) 1)) [] := by
  let e := p+(n:Int)+1
  let a := patch t p 8
  let b := patch a e 1
  have middle (x : Int) (xl : p<x) (xh : x<e) : a x=t x ∧ b x=t x := by
    simp [a,b,patch,show x≠p by omega,show x≠e by omega]
  have span (x : Int) (xl:p<x) (xh:x<e) :
      Z2DirectStockCold.raw 3 (t x)=some ⟨t x,.left,.work 3,none⟩ := by
    have g := safe x xl xh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    rcases g with g|g|g|g|g|g <;> rw [g] <;> decide
  have go := safeKick (show strip t p c due p=12 by simp [strip,lo,due,read])
    (show Z2DirectStockCold.raw 7 12=some ⟨8,.right,.work 2,none⟩ by decide)
  let a' := patch (strip t p c due) p 8
  let clean := Z2DirectStockHot.clean
  have useful (x : Int) (xl:p+1≤x) (xh:x<e) :
      Z2DirectStockCold.raw 2 (a' x)=some ⟨a x,.right,.work 2,none⟩ ∧ clean (a' x)=a x := by
    have g := safe x (by omega) xh
    simp only [List.mem_cons,List.not_mem_nil,or_false] at g
    by_cases cut:x<c <;>
      rcases g with g|g|g|g|g|g <;>
      simp only [a',a,strip,patch,if_neg (show x≠p by omega),show p≤x by omega,true_and,cut,g,
        if_false,if_true] <;> decide
  have f := sweepR 2 a' (p+1) e n clean (by dsimp [e]; omega)
    (by intro x xl xh; rw [(useful x xl xh).2]; exact (useful x xl xh).1)
  have joined : strip a' (p+1) e clean = a := by
    funext x
    unfold strip
    split
    next h => exact (useful x h.1 h.2).2
    next h =>
      by_cases xp:x=p
      · simp [a',a,patch,xp]
      · have ce : c≤e := hi
        simp [a',a,patch,strip,xp,show ¬(p≤x ∧ x<c) by omega]
  rw [joined] at f
  have send : Z2DirectStockCold.raw 2 0=some ⟨1,.left,.work 3,none⟩ := by decide
  have refund : Z2DirectStockCold.raw 3 8=some ⟨1,.right,.work 7,none⟩ := by decide
  have az : a e=0 := by simp [a,patch,show e≠p by dsimp [e]; omega,show t e=0 from virgin]
  have s := safeKick az send
  have k := scan 3 (e-1) b .left n (by
    intro i hi
    let x:=atHead .left (e-1) i
    have low : p<x := by dsimp [x,atHead,e]; omega
    have high : x<e := by dsimp [x,atHead]; omega
    change Z2DirectStockCold.raw 3 (b x)=some ⟨b x,.left,.work 3,none⟩
    rw [(middle x low high).2]
    exact span x low high)
  rw [show atHead .left (e-1) n=p by dsimp [atHead,e]; omega] at k
  have bl : b p=8 := by simp [a,b,patch,show p≠e by dsimp [e]; omega]
  have x := safeKick bl refund
  have clean : patch b p 1=patch t e 1 := by
    funext x
    by_cases hx : x=p
    · subst x
      simp [patch,show p≠e by dsimp [e]; omega,read]
    · by_cases ex : x=e
      · simp [b,patch,ex]
      · simp [a,b,patch,hx,ex]
  rw [clean] at x
  have z := (((go.comp f).comp s).comp k).comp x
  simpa [a,b,e,a',Direction.move,show 1+n+1+n+1=2*n+3 by omega] using z


theorem ordinaryX (t : Int→Nat) (h : Int) (n : Nat) (atX : t h=1)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,4,5,6] t h (h+(n:Int)+1)) :
    Trace (C 7 h t) (2*n+3) (C 7 (h+1) (patch t (h+(n:Int)+1) 1)) [] := by
  apply append 2 3 t h n 1 8 atX (by decide) virgin (by decide) (by decide)
  intro x lo hi
  have g := safe x lo hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with g|g|g|g|g|g <;> rw [g] <;> decide

theorem ordinaryR (t : Int→Nat) (h : Int) (n : Nat) (atR : t h=3)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,4,5] t h (h+(n:Int)+1)) :
    Trace (C 7 h t) (2*n+3) (C 7 (h+1) (patch t (h+(n:Int)+1) 3)) [] := by
  apply append 9 10 t h n 3 14 atR (by decide) virgin (by decide) (by decide)
  intro x lo hi
  have g := safe x lo hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with g|g|g|g|g <;> rw [g] <;> decide


end Z2DirectStockAppend
#print axioms Z2DirectStockAppend.ordinaryX
#print axioms Z2DirectStockAppend.ordinaryR

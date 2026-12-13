import Z2DirectStockDonorPaint
import Z2DirectStockAppend
namespace Z2DirectStockDonorCopies
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DonorBody93Exact (Corridor)
open Z2DirectStockDonorPaint (encode)

theorem encodePatch (t : Int→Nat) (h : Int) (a b : Nat)
    (divider : (t h=1 ↔ a=1) ∨ t (h+1)≠3)
    (value : encode (patch t h a) h=b) :
    encode (patch t h a)=patch (encode t) h b := by
  funext x
  by_cases hx:x=h
  · subst x; simp [patch,value]
  by_cases hn:x-1=h
  · have he : x=h+1 := by omega
    subst x
    rw [patch,if_neg (show h+1≠h by omega)]
    by_cases hr:t (h+1)=3
    · have adj := divider.resolve_right (by simpa using hr)
      simp only [encode,patch,if_neg (show h+1≠h by omega),hr,
        show (h+1)-1=h by omega, true_and,adj]
      simp only [if_true]
    · simp [encode,patch,show h+1≠h by omega,hr]
  · simp [encode,patch,hx,hn]

theorem copyX (t : Int→Nat) (h : Int) (n : Nat)
    (live : t h=2) (blank : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,5,14,31] t h (h+(n:Int)+1)) :
    Trace (C 7 h (encode t)) (2*n+3)
      (C 7 (h+1) (encode (patch t (h+(n:Int)+1) 2))) [] := by
  let E := h+(n:Int)+1
  have clean : encode t E=0 := by simp [encode,E,blank,Z2DirectStockStock.color]
  have rd : encode t h=1 := by simp [encode,live,Z2DirectStockStock.color]
  have span : Corridor [1,2,3,4,5,6] (encode t) h E := by
    intro x lo hi
    have v := safe x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with r|r|r|r|r|r <;>
      by_cases q:t (x-1)=1 <;> simp [encode,r,q,Z2DirectStockStock.color]
  have run := Z2DirectStockAppend.ordinaryX (encode t) h n rd clean span
  have eq := encodePatch t E 2 1
    (.inl (by change t (h+(n:Int)+1)=1 ↔ (2:Nat)=1; simp [blank]))
    (by simp [encode,patch,Z2DirectStockStock.color])
  rwa [←eq] at run

theorem startX (t : Int→Nat) (h c : Int) (n : Nat) (lo:h<c) (hi:c≤h+(n:Int)+1)
    (live : t h=2) (blank : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3,5,14,31] t h (h+(n:Int)+1)) :
    Trace (C 7 h (strip (encode t) h c due)) (2*n+3)
      (C 7 (h+1) (encode (patch t (h+(n:Int)+1) 2))) [] := by
  let E := h+(n:Int)+1
  have clean : encode t E=0 := by simp [encode,E,blank,Z2DirectStockStock.color]
  have rd : encode t h=1 := by simp [encode,live,Z2DirectStockStock.color]
  have span : Corridor [1,2,3,4,5,6] (encode t) h E := by
    intro x lo hi
    have v := safe x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with r|r|r|r|r|r <;>
      by_cases q:t (x-1)=1 <;> simp [encode,r,q,Z2DirectStockStock.color]
  have run := Z2DirectStockAppend.taggedX (encode t) h c n lo hi rd clean span
  have eq := encodePatch t E 2 1
    (.inl (by change t (h+(n:Int)+1)=1 ↔ (2:Nat)=1; simp [blank]))
    (by simp [encode,patch,Z2DirectStockStock.color])
  rwa [←eq] at run

theorem copyR (t : Int→Nat) (h : Int) (n : Nat)
    (live : t h=3) (readPrev : t (h-1)≠1)
    (blank : t (h+(n:Int)+1)=0) (writePrev : t (h+(n:Int))≠1)
    (safe : Corridor [1,2,3,5,14] t h (h+(n:Int)+1)) :
    Trace (C 7 h (encode t)) (2*n+3)
      (C 7 (h+1) (encode (patch t (h+(n:Int)+1) 3))) [] := by
  let E := h+(n:Int)+1
  have clean : encode t E=0 := by simp [encode,E,blank,Z2DirectStockStock.color]
  have rd : encode t h=3 := by simp [encode,live,readPrev,Z2DirectStockStock.color]
  have span : Corridor [1,2,3,4,5] (encode t) h E := by
    intro x lo hi
    have v := safe x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at v
    rcases v with r|r|r|r|r <;>
      by_cases q:t (x-1)=1 <;> simp [encode,r,q,Z2DirectStockStock.color]
  have run := Z2DirectStockAppend.ordinaryR (encode t) h n rd clean span
  have prev : t (E-1)≠1 := by simpa [E] using writePrev
  have eq := encodePatch t E 3 3
    (.inl (by change t (h+(n:Int)+1)=1 ↔ (3:Nat)=1; simp [blank]))
    (by simp [encode,patch,show E-1≠E by omega,prev,Z2DirectStockStock.color])
  rwa [←eq] at run

end Z2DirectStockDonorCopies
#print axioms Z2DirectStockDonorCopies.copyX
#print axioms Z2DirectStockDonorCopies.copyR

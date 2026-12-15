import Z2DirectStockRosterPaint
import Z2DirectStockStrictWave
import Z2StrictHeader93Exact
namespace Z2DirectStockDonorHeader
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DirectStockCold
open Z2DonorBody93Exact (Corridor)
open Z2HeaderWave93Exact (Reads overlay overlayAt overlayOutside overlayCons pass)
open Z2HeaderCaller93Exact (Roster modeOf rosterPass stampedAlphabet stampedFirst)
open Z2StrictHeader93Exact (closeTape)
open Z2DirectStockDonorPaint (encode)
open Z2DirectStockStrictPass (word word_length)
open Z2DirectStockStrictClose (closed)

private theorem clearRole (t : Int→Nat) (x : Int) (v : t x=0) :
    encode t x=0 := by simp [encode,v,Z2DirectStockStock.color]

private theorem swapTape (t : Int→Nat) (h c E : Int) (ys : List Nat)
    (room : c=h+2+(ys.length:Int)) (gap : c<E) (last : t c=5)
    (virgin : ∀ x,E≤x→t x=0)
    (typed : ∀ x∈ys, x=1 ∨ x=2 ∨ x=3 ∨ x=14) :
    closed (overlay (patch (patch (encode t) h 7) (h+1) 5) (h+2) (word false ys)) h E
      = encode (closeTape (overlay (patch t h 7) (h+1) (3::ys)) h E) := by
  let a := patch (patch (encode t) h 7) (h+1) 5
  let b := overlay a (h+2) (word false ys)
  let s := overlay (patch t h 7) (h+1) (3::ys)
  let v := closeTape s h E
  have hE : h+1<E := by omega
  have ov : s = overlay (patch (patch t h 7) (h+1) 3) (h+2) ys := by
    simpa only [s,show h+1+1=h+2 by omega] using
      (overlayCons (patch t h 7) (h+1) 3 ys).symm
  have read : Reads v (h+2) ys := by
    intro i hi
    let x := h+2+(i:Int)
    have lt : x<E := by dsimp [x]; omega
    have lo : h+1<x := by dsimp [x]; omega
    change v x=ys[i]
    simp only [v,closeTape,patch,if_neg (show x≠h+1 by omega),if_neg (show x≠h by omega),
      if_neg (show x≠E+1 by omega),if_neg (show x≠E by omega),ov]
    exact overlayAt _ _ _ hi
  have head : v (h+1)=2 := by simp [v,closeTape,patch]
  have read' : Reads (encode v) (h+2) (word false ys) := by
    have e := Z2DirectStockRosterPaint.readsWord read typed
    simpa only [show h+2-1=h+1 by omega,head,show ((2:Nat)==1)=false by decide] using e
  have border (x : Int) (lo : c≤x) (nx : x≠E) (ny : x≠E+1) : v x=t x := by
    have osc : s x=t x := by
      dsimp only [s]
      rw [overlayOutside _ _ _ _ (.inr (by simp; omega))]
      simp [patch,show x≠h by omega]
    simp [v,closeTape,patch,osc,nx,ny,show x≠h by omega,show x≠h+1 by omega]
  have bBorder (x : Int) (lo : c≤x) : b x=encode t x := by
    dsimp only [b]
    rw [overlayOutside _ _ _ _ (.inr (by rw [word_length]; omega))]
    simp [a,patch,show x≠h by omega,show x≠h+1 by omega]
  have below (x : Int) (lt : x<h) : v x=t x := by
    have e : s x=t x := by
      dsimp only [s]
      rw [overlayOutside _ _ _ _ (.inl (by omega))]
      simp [patch,show x≠h by omega]
    simp [v,closeTape,patch,e,show x≠h by omega,show x≠h+1 by omega,
      show x≠E by omega,show x≠E+1 by omega]
  have bBelow (x : Int) (lt : x<h) : b x=encode t x := by
    dsimp only [b]
    rw [overlayOutside _ _ _ _ (.inl (by omega))]
    simp [a,patch,show x≠h by omega,show x≠h+1 by omega]
  change closed b h E=encode v
  funext x
  by_cases atH:x=h
  · subst x
    have k : b h=7 := by simp [b,overlay,a,patch,show ¬h+2≤h by omega,show h≠h+1 by omega]
    have kk : v h=6 := by simp [v,closeTape,patch,show h≠h+1 by omega]
    simp [closed,k,encode,kk,patch,show h≠E by omega,show h≠E+1 by omega,
      show h≠h+1 by omega,Z2DirectStockStock.color]
  by_cases atNext:x=h+1
  · subst x
    simp [closed,patch,encode,head,Z2DirectStockStock.color]
  by_cases atE:x=E
  · subst x
    have k : v E=1 := by
      simp [v,closeTape,patch,show E≠h by omega,show E≠h+1 by omega,show E≠E+1 by omega]
    simp [closed,patch,encode,k,show E≠h+1 by omega,show E≠E+1 by omega,Z2DirectStockStock.color]
  by_cases atEN:x=E+1
  · subst x
    have k : v (E+1)=2 := by
      simp [v,closeTape,patch,show E+1≠h by omega,show E+1≠h+1 by omega]
    simp [closed,patch,encode,k,show E+1≠h+1 by omega,Z2DirectStockStock.color]
  rw [show closed b h E x=b x by simp [closed,patch,atNext,atE,atEN]]
  by_cases lt:x<h
  · rw [bBelow x lt]
    simp [encode,below x lt,below (x-1) (by omega)]
  by_cases mid:x<c
  · let i := (x-(h+2)).toNat
    have e : x=h+2+(i:Int) := by dsimp [i]; omega
    have in' : i<(word false ys).length := by rw [word_length]; omega
    rw [e,show b=overlay a (h+2) (word false ys) from rfl,overlayAt _ _ _ in']
    exact (read' i in').symm
  rw [bBorder x (by omega)]
  by_cases atC:x=c
  · subst x
    have vv : v c=5 := (border c (by omega) (by omega) (by omega)).trans last
    simp [encode,last,vv]
  by_cases prevE:x-1=E
  · have conflict : x=E+1 := by omega
    exact (atEN conflict).elim
  by_cases prevEN:x-1=E+1
  · have bv : t x=0 := virgin _ (by omega)
    have vv : v x=0 := (border x (by omega) atE atEN).trans bv
    rw [clearRole t x bv,clearRole v x vv]
  simp [encode,border x (by omega) atE atEN,border (x-1) (by omega) prevE prevEN]

theorem headerExact (hot : Bool) (t : Int→Nat) (h : Int) (w out : List Nat) (n : Nat)
    (roster : Roster w) (read : Reads t (h+1) w) (owner : t h=1)
    (m : Bool) (op : pass .first w=some (modeOf m,out))
    (last : t (h+1+(w.length:Int))=5)
    (tail : Corridor [1,2,3] t (h+1+(w.length:Int)) (h+1+(w.length:Int)+(n:Int)+1))
    (noTag : ∀ x,h+1+(w.length:Int)<x → x<h+1+(w.length:Int)+(n:Int)+1 →
      t x=3 → t (x-1)≠1)
    (virgin : ∀ x,h+1+(w.length:Int)+(n:Int)+1≤x→t x=0) :
    Trace (C 7 h (Z2DirectStockHot.prep hot (encode t) h (h+1+(w.length:Int)))) (2*(w.length+n+2)+4)
      (C 7 (h+2) (encode (closeTape (overlay (patch t h 7) (h+1) out)
        h (h+1+(w.length:Int)+(n:Int)+1)))) [] := by
  let c := h+1+(w.length:Int)
  let E := c+(n:Int)+1
  have hdr : encode t h=2 := by simp [encode,owner,Z2DirectStockStock.color]
  have physicalRight : Corridor [1,2,3] (encode t) c E := by
    intro x lo hi
    have e := tail x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with v|v|v
    · simp [encode,v,Z2DirectStockStock.color]
    · simp [encode,v,Z2DirectStockStock.color]
    · simp [encode,v,noTag x lo hi v,Z2DirectStockStock.color]
  have mapped := Z2DirectStockRosterPaint.forRoster owner read roster
  obtain ⟨ys,⟨mm,pass0⟩,run⟩ := Z2DirectStockStrictWave.strictExact hot
    (encode t) h w n roster mapped hdr (by simp [encode,last]) physicalRight
    (fun x hi=>clearRole t x (virgin x hi))
  have eq : out=3::ys := congrArg Prod.snd (Option.some.inj (op.symm.trans pass0))
  subst out
  obtain ⟨f,z,pl,ty⟩ := rosterPass roster
  have zz : z=3::ys := congrArg Prod.snd (Option.some.inj (pl.symm.trans pass0))
  subst z
  have sameLen : (3::ys).length=w.length := by
    obtain ⟨L,_⟩ := Z2HeaderWave93Exact.passExact
      (t:=t) (h:=h+1) (m:=.first) (m':=modeOf mm) (inWord:=w) (outWord:=3::ys) read pass0
    exact L
  have rc : c=h+2+(ys.length:Int) := by dsimp [c]; simp at sameLen; omega
  have glue := swapTape t h c E ys rc (by dsimp [E]; omega) last virgin
    (fun x bx=>stampedAlphabet ty x (List.mem_cons_of_mem 3 bx))
  rw [glue] at run
  exact run
end Z2DirectStockDonorHeader
#print axioms Z2DirectStockDonorHeader.headerExact

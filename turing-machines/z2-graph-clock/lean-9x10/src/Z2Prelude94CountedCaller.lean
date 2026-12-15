import Z2Prelude94Counted
import Z2Prelude94Fence
import Z2Prelude93CanonicalCleanup
namespace Z2Prelude94CountedCaller
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Prelude94Trace Z2Prelude94Counted
open Z2CanonicalCut Z2CountedProducer
open Z2CountedExact (burnTape)
section
variable {t : Int→Nat} {p c : Int} {h x : Nat→Int} {m : Nat}
variable (g : Geometry t p c h x m)
include g in
theorem countedGeometrySafe :
    Trace (C 12 c t)
      (3+(x 0-(c+1)).toNat +
       ((List.range m).map (fun i => (x i+x (i+1)-2*h i).toNat)).sum +
       (1+(2*(x m-p)).toNat))
      (C 6 (x m-1) (patch (burnTape t h x m) p 27)) [] :=
  countedStockSafe t c p h x m (g.stockBounds 0 (by omega)) g.cut g.previous
    (fun z zl zr => by simpa [burnTape] using (beforeFirst g (i:=0) (Nat.zero_le _) zl zr))
    (fun i hi => burnAdmit g hi) (redeemAdmit g)


end
theorem countedFromCanonicalSafe {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    let v := clip t d
    let c := a i
    let m := (offsets t c d).length
    let p := a (i-m)
    let hs := chosenHeaders a i
    let xs := stockAt t c d
    Trace (C 12 c v)
      (3+(xs 0-(c+1)).toNat +
       ((List.range m).map (fun j => (xs j+xs (j+1)-2*hs j).toNat)).sum +
       (1+(2*(d-p)).toNat))
      (C 6 (d-1) (patch (burnTape v hs xs m) p 27)) [] := by
  dsimp
  have b := countedGeometrySafe (geometry k)
  rwa [show stockAt t (a i) d (offsets t (a i) d).length = d from atEOF k.above] at b


theorem nonWarmCleanupSafe {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    Trace (C 19 (a w) t) (a w-a i).toNat
      (C 12 (a i) (clip t d)) [] := by
  let E := a w
  let c := a i
  have cD : c < d := k.above
  have a0 : a 0 < c := k.layout.order 0 i (by have := k.nonWarm; omega) (by have := k.index; omega)
  have nextLe : a (i+1) ≤ E := by
    by_cases e : i+1=w
    · simp [E,e]
    · have g := k.layout.order (i+1) w (by have := k.index; omega) (by omega)
      omega
  have dE : d < E := by have := k.below; omega
  have q0 : Trace (C 19 E t) 1 (C 2 (E-1) t) [] := by
    have zero : t E=0 := k.layout.eof _ (by omega)
    have z := Z2Prelude94Trace.kick (d:=.left) (h':=E-1) zero
      (show raw 19 0 = some ⟨0,.left,.work 2,none⟩ by decide) rfl
    rw [← zero,patch_self] at z
    exact z
  let n := (E-1-d).toNat
  let b := Z2Fence93Exact.wiped t (E-1) n
  have nEq : E-1-(n:Int)=d := by dsimp [n]; omega
  have q1 : Trace (C 2 (E-1) t) n (C 2 d b) [] := by
    have z := Z2Prelude94Fence.emptiedScan 2 (E-1) t n (by
      intro j jn
      let x := E-1-(j:Int)
      have hdx : d < x := by dsimp [x,n] at *; omega
      have he : x < E := by dsimp [x]; omega
      have hr := k.lastR x hdx he
      change raw 2 (t x) = _
      rcases k.layout.cover x (by omega) he with ⟨j,hj,e⟩ | e | e
      · rw [← e,k.layout.heading j hj]
        decide
      · rw [e]; decide
      · exact (hr e).elim)
    rw [nEq] at z
    exact z (by decide)
  have q2 : Trace (C 2 d b) 1 (C 12 (d-1) (clip t d)) [] := by
    have rr : b d=3 := by simp [b,Z2Fence93Exact.wiped,nEq,k.r]
    have z := Z2Prelude94Trace.kick (d:=.left) (h':=d-1) rr
      (show raw 2 3 = some ⟨0,.left,.work 12,none⟩ by decide) rfl
    have eq : patch b d 0 = clip t d := by
      funext x
      by_cases hd : x=d
      · simp [patch,clip,hd]
      by_cases he : x<d
      · simp [patch,clip,b,Z2Fence93Exact.wiped,nEq,hd,he,show ¬ d<x by omega]
      by_cases xb : x≤ E-1
      · simp [patch,clip,b,Z2Fence93Exact.wiped,nEq,hd,he,xb,show d<x by omega]
      · simp [patch,clip,b,Z2Fence93Exact.wiped,nEq,hd,he,xb,
              k.layout.eof x (by omega)]
    rwa [eq] at z
  have q3 := Z2Prelude94Trace.scanLeft 12 (d-1) c (clip t d) (by omega) (by
    intro z za zb
    rw [show clip t d z = t z by simp [clip,show z<d by omega]]
    rcases k.layout.body i k.index z za (by have := k.below; omega) with e | e
    · rw [e]; decide
    · rw [e]; decide)
  have z := ((q0.comp q1).comp q2).comp q3
  rw [show 1+n+1+(d-1-c).toNat = (a w-a i).toNat by dsimp [n,E,c]; omega] at z
  exact z

/-- Silent macro spanning actual q19 cleanup and the whole counted-stock phase. -/
theorem fromGraphCutSafe {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    let v := clip t d
    let c := a i
    let m := (offsets t c d).length
    let p := a (i-m)
    let hs := chosenHeaders a i
    let xs := stockAt t c d
    Trace (C 19 (a w) t)
      ((a w-a i).toNat +
       (3+(xs 0-(c+1)).toNat +
       ((List.range m).map (fun j => (xs j+xs (j+1)-2*hs j).toNat)).sum +
       (1+(2*(d-p)).toNat)))
      (C 6 (d-1) (patch (burnTape v hs xs m) p 27)) [] :=
  (nonWarmCleanupSafe k).comp (countedFromCanonicalSafe k)


end Z2Prelude94CountedCaller
#print axioms Z2Prelude94CountedCaller.fromGraphCutSafe

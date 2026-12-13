import Z2Prelude93CanonicalCut
import Z2Fence93Exact

namespace Z2CanonicalCleanup
open TMLib.Sparse Z2WarmExact Z2CountedExact Z2CanonicalCut

theorem nonWarmCleanup {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    Leg raw (C 19 (a w) t) (a w-a i).toNat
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
  have q0 : Leg raw (C 19 E t) 1 (C 2 (E-1) t) [] := by
    have zero : t E=0 := k.layout.eof _ (by omega)
    have z := kick (d:=.left) (h':=E-1) zero
      (show raw 19 0 = some ⟨0,.left,.work 2,none⟩ by decide) rfl
    rw [← zero,patch_self] at z
    exact z
  let n := (E-1-d).toNat
  let b := Z2Fence93Exact.wiped t (E-1) n
  have nEq : E-1-(n:Int)=d := by dsimp [n]; omega
  have q1 : Leg raw (C 2 (E-1) t) n (C 2 d b) [] := by
    have z := Z2Fence93Exact.emptiedScan raw 2 (E-1) t n (by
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
    exact z
  have q2 : Leg raw (C 2 d b) 1 (C 12 (d-1) (clip t d)) [] := by
    have rr : b d=3 := by simp [b,Z2Fence93Exact.wiped,nEq,k.r]
    have z := kick (d:=.left) (h':=d-1) rr
      (show raw 2 3 = some ⟨0,.left,.work 12,none⟩ by decide) rfl
    have eq : patch b d 0 = clip t d := by
      funext x
      by_cases hd : x=d
      · simp [patch,clip,hd]
      by_cases he : x<d
      · simp [patch,clip,b,Z2Fence93Exact.wiped,nEq,hd,he,show ¬ d<x by omega]
      by_cases xb : x≤E-1
      · simp [patch,clip,b,Z2Fence93Exact.wiped,nEq,hd,he,xb,show d<x by omega]
      · simp [patch,clip,b,Z2Fence93Exact.wiped,nEq,hd,he,xb,
              k.layout.eof x (by omega)]
    rwa [eq] at z
  have q3 := scanLeft (T:=raw) 12 (d-1) c (clip t d) (by omega) (by
    intro z za zb
    rw [show clip t d z = t z by simp [clip,show z<d by omega]]
    rcases k.layout.body i k.index z za (by have := k.below; omega) with e | e
    · rw [e]; decide
    · rw [e]; decide)
  have z := ((q0.comp q1).comp q2).comp q3
  rw [show 1+n+1+(d-1-c).toNat = (a w-a i).toNat by dsimp [n,E,c]; omega] at z
  exact z

/-- Silent macro spanning actual q19 cleanup and the whole counted-stock phase. -/
theorem fromGraphCut {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    let v := clip t d
    let c := a i
    let m := (offsets t c d).length
    let p := a (i-m)
    let hs := chosenHeaders a i
    let xs := stockAt t c d
    Leg raw (C 19 (a w) t)
      ((a w-a i).toNat +
       (3+(xs 0-(c+1)).toNat +
       ((List.range m).map (fun j => (xs j+xs (j+1)-2*hs j).toNat)).sum +
       (1+(2*(d-p)).toNat)))
      (C 6 (d-1) (patch (burnTape v hs xs m) p 27)) [] :=
  (nonWarmCleanup k).comp (countedFromCanonical k)

#print axioms fromGraphCut
end Z2CanonicalCleanup

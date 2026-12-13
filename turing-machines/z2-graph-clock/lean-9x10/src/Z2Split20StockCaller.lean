
import Z2Split20Stock
import Z2Split20StockEntry
import Z2Prelude93CanonicalCleanup
import Z2Fence93Exact
namespace Z2Split20StockCaller
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Split20Cold Z2Split20Stock
open Z2CanonicalCut Z2CountedProducer
open Z2CountedExact (burnTape)
set_option linter.unusedSimpArgs false
def pending (t : Int→Nat) (x E : Int) := strip (patch t E 9) x E due

theorem burnTyped (t : Int → Nat) (h f x y : Int) (E : Int) (last : y≤E) (ord : h < f ∧ f ≤ x ∧ x < y)
    (stock : t x = 1) (header : t h = 7) (firstFive : f = x ∨ t f = 4)
    (left : ∀ z, h < z → z < x → t z = 2 ∨ t z = 1 ∨ t z = 3 ∨ t z = 4)
    (fromHeader : ∀ z, h < z → z < f → t z = 2 ∨ t z = 1 ∨ t z = 3)
    (fromFive : ∀ z, f < z → z < y → z ≠ x → t z = 3 ∨ t z = 4) :
    Trace (C 13 x (pending t x E)) (x+y-2*h).toNat
      (C 13 y (pending (patch (patch t x 4) h 2) y E)) [] := by
  have under (z : Int) (lo : z<x) : pending t x E z=t z := by
    simp [pending,strip,patch,show ¬x≤z by omega,show z≠E by omega]
  have r := burnSafe (pending t x E) h f x y ord
    (by simp [pending,strip,patch,show x<E by omega,show x≠E by omega,stock,due])
    (by rw [under h (by omega),header])
    (by rcases firstFive with e|e
        · exact .inl e
        · by_cases p:f=x
          · exact .inl p
          · exact .inr ((under f (by omega)).trans e))
    (by intro z lo hi; rw [under z hi]; exact left z lo hi)
    (by intro z lo hi; rw [under z (by omega)]; exact fromHeader z lo hi)
    (by intro z lo hi ne
        have zx : z≠E := by omega
        rcases fromFive z lo hi ne with e|e <;>
          simp [pending,strip,patch,zx,e,due,show z<E by omega])
  have eqt : patch (patch (pending t x E) x 4) h 2 =
      pending (patch (patch t x 4) h 2) y E := by
    funext z
    by_cases a:z=h
    · simp [patch,pending,strip,a,show h≠E by omega,show ¬y≤h by omega]
    by_cases b:z=x
    · simp [patch,pending,strip,b,show x≠E by omega,show ¬y≤x by omega,show x≠h by omega]
    by_cases mid:x<z ∧ z<y
    · rcases fromFive z (by omega) mid.2 b with e|e <;>
        simp [patch,pending,strip,a,b,e,show z≠E by omega,show x≤z by omega,
              show z<E by omega,show ¬y≤z by omega,due]
    simp only [pending,strip,patch,a,b,if_false]
    split_ifs <;> omega
  rwa [eqt] at r

section
variable {t : Int→Nat} {p c : Int} {h x : Nat→Int} {m : Nat}
variable (g : Geometry t p c h x m)
include g in
theorem countedGeometry :
    Trace (C 111 c (pending (paint t) (c+1) (x m)))
      (3+(x 0-(c+1)).toNat +
       ((List.range m).map (fun i => (x i+x (i+1)-2*h i).toNat)).sum +
       (1+(2*(x m-p)).toNat))
      (C 17 (x m-1) (paint (patch (burnTape t h x m) p 27))) [] := by
  have xc := g.stockBounds 0 (by omega)
  have xe := g.stockAsc 0 m g.positive (by omega)
  have plain (z : Int) (lo:c<z) (hi:z<x 0) : paint t z=3 := by
    have v := beforeFirst g (i:=0) (Nat.zero_le _) lo hi
    change t z=3 at v
    simp [paint,v,color]
  have start : pending (paint t) (c+1) (x m) = pending (paint t) (x 0) (x m) := by
    funext z
    by_cases e : c<z ∧ z<x 0
    · simp [pending,strip,patch,plain z e.1 e.2,due,show z≠x m by omega,
            show c+1≤z by omega,show z<x m by omega,show ¬x 0≤z by omega]
    simp only [pending,strip]; split_ifs <;> omega
  rw [start]
  have below (z : Int) (hi:z<x 0) : pending (paint t) (x 0) (x m) z=paint t z := by
    simp [pending,strip,patch,show ¬x 0≤z by omega,show z≠x m by omega]
  have a := Z2Split20StockEntry.stockEntry (pending (paint t) (x 0) (x m)) c (x 0) xc
    (by rw [below c xc]; simp [paint,g.cut,color])
    (by rw [below (c-1) (by omega)]; rcases g.previous with h|h <;> simp [paint,h,color])
    (fun z lo hi => (below z hi).trans (plain z lo hi))
  have all := roster (fun i => C 13 (x i) (pending (paint (burnTape t h x i)) (x i) (x m)))
      (fun i => (x i+x (i+1)-2*h i).toNat) m (by
    intro i hi
    have a := burnAdmit g hi
    have last : x (i+1) ≤ x m := by
      by_cases eq:i+1=m
      · rw [eq]
      · exact le_of_lt (g.stockAsc _ _ (by omega) (by omega))
    have b := burnTyped (paint (burnTape t h x i)) (h i) (x 0) (x i) (x (i+1)) (x m) last a.ordered
      (by simp [paint,a.stock,color]) (by simp [paint,a.header,color])
      (by rcases a.firstFive with e|e <;> simp [e,paint,color])
      (by intro z lo hj; rcases a.left z lo hj with e|e|e|e <;> simp [paint,e,color])
      (by intro z lo hj; rcases a.fromHeader z lo hj with e|e|e <;> simp [paint,e,color])
      (by intro z lo hj ne; rcases a.fromFive z lo hj ne with e|e <;> simp [paint,e,color])
    change Trace (C 13 (x i) (pending (paint (burnTape t h x i)) (x i) (x m))) _
      (C 13 (x (i+1)) (pending (paint (burnTape t h x (i+1))) (x (i+1)) (x m))) []
    rw [burnTape,paintPatch,paintPatch]
    exact b)
  have a₀ := redeemAdmit g
  have b := redeemSafe (paint (burnTape t h x m)) p (x 0) (x m) a₀.ordered
    (by simp [paint,a₀.empty,color]) (by simp [paint,a₀.pivot,color]) (by simp [paint,a₀.stock,color])
    (by intro z lo hi; rcases a₀.left z lo hi with e|e|e|e <;> simp [paint,e,color])
    (by intro z lo hi; rcases a₀.below z lo hi with e|e|e <;> simp [paint,e,color])
    (by intro z lo hi; rcases a₀.above z lo hi with e|e <;> simp [paint,e,color])
  have endEq : pending (paint (burnTape t h x m)) (x m) (x m)=patch (paint (burnTape t h x m)) (x m) 9 := by
    funext z; unfold pending strip; split <;> omega
  rw [endEq] at all
  rw [paintPatch]
  exact (a.comp all).comp b
end

theorem countedFromCanonicalSafe {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    let v := clip t d
    let c := a i
    let m := (offsets t c d).length
    let p := a (i-m)
    let hs := chosenHeaders a i
    let xs := stockAt t c d
    Trace (C 111 c (pending (paint v) (c+1) d))
      (3+(xs 0-(c+1)).toNat +
       ((List.range m).map (fun j => (xs j+xs (j+1)-2*hs j).toNat)).sum +
       (1+(2*(d-p)).toNat))
      (C 17 (d-1) (paint (patch (burnTape v hs xs m) p 27))) [] := by
  dsimp
  have b := countedGeometry (geometry k)
  rwa [show stockAt t (a i) d (offsets t (a i) d).length = d from atEOF k.above] at b


theorem nonWarmCleanupSafe {t : Int → Nat} {a : Nat → Int} {w i : Nat} {d : Int}
    (k : NonWarmCut t a w i d) :
    Trace (C 11 (a w) (paint t)) (a w-a i).toNat
      (C 111 (a i) (pending (paint (clip t d)) (a i+1) d)) [] := by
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
  have q0 : Trace (C 11 E (paint t)) 1 (C 12 (E-1) (paint t)) [] := by
    have zero : paint t E=0 := by
      have z : t E=0 := k.layout.eof E (by dsimp [E]; omega)
      simp [paint,z,color]
    have z := kick (d:=.left) (h':=E-1) zero
      (show Z2Split20Cold.raw 11 0 = some ⟨0,.left,.work 12,none⟩ by decide) rfl
    rw [← zero,patch_self] at z
    exact z
  let n := (E-1-d).toNat
  let b := Z2Fence93Exact.wiped (paint t) (E-1) n
  have nEq : E-1-(n:Int)=d := by dsimp [n]; omega
  have q1 : Trace (C 12 (E-1) (paint t)) n (C 12 d b) [] := by
    have z := Z2Fence93Exact.emptiedScan Z2Split20Cold.raw 12 (E-1) (paint t) n (by
      intro j jn
      let x := E-1-(j:Int)
      have hdx : d < x := by dsimp [x,n] at *; omega
      have he : x < E := by dsimp [x]; omega
      have hr := k.lastR x hdx he
      change Z2Split20Cold.raw 12 (paint t x) = _
      rcases k.layout.cover x (by omega) he with ⟨j,hj,e⟩ | e | e
      · simp only [paint,← e,k.layout.heading j hj]; decide
      · simp only [paint,e]; decide
      · exact (hr e).elim)
    rw [nEq] at z
    exact z
  have q2 : Trace (C 12 d b) 1 (C 111 (d-1) (patch (paint (clip t d)) d 9)) [] := by
    have rr : b d=3 := by simp [b,Z2Fence93Exact.wiped,nEq,paint,k.r,color]
    have z := kick (d:=.left) (h':=d-1) rr
      (show Z2Split20Cold.raw 12 3 = some ⟨9,.left,.work 111,none⟩ by decide) rfl
    have eq : patch b d 9 = patch (paint (clip t d)) d 9 := by
      funext x
      by_cases hd : x=d
      · simp [patch,paint,clip,color,hd]
      by_cases he : x<d
      · simp [patch,paint,clip,color,b,Z2Fence93Exact.wiped,nEq,hd,he,show ¬ d<x by omega]
      by_cases xb : x≤ E-1
      · simp [patch,paint,clip,color,b,Z2Fence93Exact.wiped,nEq,hd,he,xb,show d<x by omega]
      · simp [patch,paint,clip,color,b,Z2Fence93Exact.wiped,nEq,hd,he,xb,
              k.layout.eof x (by omega)]
    rwa [eq] at z
  have q3 := sweepL 111 (patch (paint (clip t d)) d 9) (c+1) d (d-1-c).toNat due (by omega) (by
    intro z za zb
    rw [show patch (paint (clip t d)) d 9 z = paint t z by simp [patch,paint,clip,zb,show z≠d by omega]]
    rcases k.layout.body i k.index z (by omega) (by have := k.below; omega) with e | e
    · simp only [paint,e]; decide
    · simp only [paint,e]; decide)
  rw [show c+1-1=c by omega] at q3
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
    Trace (C 11 (a w) (paint t))
      ((a w-a i).toNat +
       (3+(xs 0-(c+1)).toNat +
       ((List.range m).map (fun j => (xs j+xs (j+1)-2*hs j).toNat)).sum +
       (1+(2*(d-p)).toNat)))
      (C 17 (d-1) (paint (patch (burnTape v hs xs m) p 27))) [] :=
  (nonWarmCleanupSafe k).comp (countedFromCanonicalSafe k)


end Z2Split20StockCaller
#print axioms Z2Split20StockCaller.fromGraphCutSafe

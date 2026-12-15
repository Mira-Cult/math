import Z2Prelude94Safety
import Z2Prelude93RefundExact

namespace Z2Prelude94Local
open TMLib.Sparse TMLib.Stream Z2Prelude94Chart Z2Prelude94Transport Z2Prelude94Safety
open Z2WarmExact

theorem safeSingle {c : Config} (s : SafeEdge c) : SafeLeg c 1 := by
  intro i hi
  have z : i=0 := by omega
  subst i
  exact s

theorem safeScan {q : Nat} {h : Int} {t : Int→Nat} {d : Direction} {n : Nat}
    (rows : ∀ i<n, let a:=t (atHead d h i); raw93 q a=some ⟨a,d,.work q,none⟩)
    (safe : ∀ i<n, SafeEdge (C q (atHead d h i) t)) :
    SafeLeg (C q h t) n := by
  intro i il
  have ref : Leg raw93 (C q h t) i (C q (atHead d h i) t) [] :=
    scan raw93 q h t d i (fun j ji => rows j (by omega))
  rw [ref.1]
  exact safe i il

private theorem no27 {x : Nat} (ok : x=1 ∨ x=2 ∨ x=3 ∨ x=31) : x≠27 := by
  rcases ok with rfl|rfl|rfl|rfl <;> decide

theorem safePublish {t : Int→Nat} {p c : Int}
    (ord : p<c) (rr : t c=1)
    (span : ∀ x, p<x → x<c → t x=1 ∨ t x=2 ∨ t x=3 ∨ t x=31)
    (right : (patch t c 5) (p+1)=1 ∨ (patch t c 5) (p+1)=2) :
    SafeLeg (C 6 c t) (1+(c-p).toNat) := by
  let u := patch t c 5
  have a : Leg raw93 (C 6 c t) 1 (C 1 (c-1) u) [] :=
    one (dir:=.left) (p:=none) rr (by decide)
  let n := (c-1-p).toNat
  have count : 1+n+1=1+(c-p).toNat := by dsimp [n]; omega
  have move : atHead .left (c-1) n=p := by simp [n,atHead]; omega
  have localRead : ∀ i<n, u (atHead .left (c-1) i)=1 ∨
      u (atHead .left (c-1) i)=2 ∨ u (atHead .left (c-1) i)=3 ∨
      u (atHead .left (c-1) i)=31 := by
    intro i hi
    have ll : p<atHead .left (c-1) i := by dsimp [n,atHead] at *; omega
    have gl : atHead .left (c-1) i<c := by simp [atHead]; omega
    have eq : u (atHead .left (c-1) i)=t (atHead .left (c-1) i) := by
      simp [u,patch,show atHead .left (c-1) i≠c by omega]
    rw [eq]
    exact span _ ll gl
  have rows : ∀ i<n, let a:=u (atHead .left (c-1) i); raw93 1 a=some ⟨a,.left,.work 1,none⟩ := by
    intro i hi
    rcases localRead i hi with e|e|e|e <;> simp only [e] <;> decide
  have b := scan raw93 1 (c-1) u .left n rows
  rw [move] at b
  have first : SafeLeg (C 6 c t) 1 := safeSingle (safeNotQ1 (by change (6:Nat)≠1; decide))
  have mid : SafeLeg (C 1 (c-1) u) n :=
    safeScan rows (fun i hi=>safeNot27 (no27 (localRead i hi)))
  rw [←count]
  exact safeComp (a.comp b) (safeComp a first mid) (safeSingle (safeAuthor right))

end Z2Prelude94Local
#print axioms Z2Prelude94Local.safePublish

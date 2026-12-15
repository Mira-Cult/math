import Z2PhysicalSelection
import Z2DonorLaterShape

namespace Z2DonorCanonicalRows
open Z2CanonicalCut Z2PhysicalSelection Z2DonorLaterShape

private theorem countMapFiltered (xs : List Nat) (f : Nat → Nat) :
    (xs.map f).count 2=(xs.filter (fun i => f i == 2)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : f x=2 <;> simp [h,ih]

theorem slotCount (t : Int→Nat) (a : Nat→Int) (i : Nat) :
    (offsets t (a i) (a (i+1))).length=(body t a i).count 2 := by
  exact (countMapFiltered _ _).symm

private theorem bodyZero {t : Int→Nat} {a : Nat→Int} {i : Nat}
    (h : a i+1 < a (i+1)) :
    ∃ w, body t a i=t (a i+1)::w := by
  let n := (a (i+1)-(a i+1)).toNat
  have hn : 0 < n := by dsimp [n]; omega
  have len : (body t a i).length=n := by simp [body,n]
  have nn : 0 < (body t a i).length := by omega
  cases eq : body t a i with
  | nil => simp [eq] at nn
  | cons p w =>
    have e : (body t a i)[0] = t (a i+1) := by
      simp [body,List.getElem_map,List.getElem_range]
    have hp : (body t a i)[0]?=some (t (a i+1)) := by
      rw [List.getElem?_eq_getElem nn,e]
    simp only [eq,List.getElem?_cons_zero,Option.some.injEq] at hp
    simp [hp]

theorem checkedRows {t : Int→Nat} {a : Nat→Int} {n : Nat} {W : Nat→List Nat}
    (width : 2 ≤ n)
    (root : a 0 = -1) (first : a 1=0)
    (ord : ∀ i j, i < j → j ≤ n → a i < a j)
    (heading : ∀ i < n, t (a i)=6)
    (eof : ∀ x,a n ≤ x→t x=0) (farLeft : ∀ x, x <  -1 → t x=0)
    (exactBodies : ∀ i < n, body t a i=W i)
    (firstBodies : ∀ i, 0 < i→i < n→∃ tail, W i=2::tail)
    (glyphs : ∀ i < n, ∀ x∈W i, x=2∨x=3)
    (slots : ∀ i < n, (W i).count 2 ≤ i) :
    Canonical t a n := by
  refine ⟨width,root,first,ord,heading,eof,farLeft,?_,?_,?_⟩
  · intro i pos ni
    obtain ⟨tail,f⟩ := firstBodies i pos ni
    have e := (exactBodies i ni).trans f
    have ln := congrArg List.length e
    have h : a i+1 < a (i+1) := by simp [body] at ln; omega
    obtain ⟨v,ev⟩ := bodyZero (t:=t) h
    refine ⟨h,?_⟩
    rw [e] at ev
    exact (List.cons.inj ev).1.symm
  · intro i ni z lo hi
    have mem := (bodyMember (t:=t) (a:=a) (i:=i) (r:=t z)).mpr ⟨z,lo,hi,rfl⟩
    rw [exactBodies i ni] at mem
    exact glyphs i ni _ mem
  · intro i hi
    rw [slotCount,exactBodies i hi]
    exact slots i hi

end Z2DonorCanonicalRows

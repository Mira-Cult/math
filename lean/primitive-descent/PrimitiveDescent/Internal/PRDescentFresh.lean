import PrimitiveDescent.Internal.PRDescentNumeral

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source
theorem noCapture (s : SortTy) : SortTy.set s ≠ s := by
  intro h
  have e := congrArg SortTy.level h
  rw [SortTy.level] at e
  omega

theorem freshOcc (g : Nat) (s : SortTy) (i j : Nat) (v : Tm) :
    Source.occ g (.set s) i (v.lift (.set s) i) = Source.occ g .nat j v := by
  cases v with
  | num n => rfl
  | setVar t k =>
    rw [Tm.lift]
    split
    · rename_i h
      have ne : i ≠ k+1 := by omega
      simp [Source.occ,Source.chosen,ne]
    · rename_i h
      by_cases eq : s = t
      · have ne : i ≠ k := by intro x;exact h ⟨by rw [eq],by omega⟩
        simp [Source.occ,Source.chosen,ne]
      · simp [Source.occ,Source.chosen,eq]

theorem freshMark (g : Nat) (s : SortTy) (a : Fm) (i j : Nat) :
    Source.mark g (.set s) i (a.lift (.set s) i) = Source.mark g .nat j a := by
  induction a generalizing i j with
  | bot => rfl
  | eq _ x y | mem _ x y =>
    simp only [Fm.lift,Source.mark,freshOcc g s i j]
  | neg _ h => simp only [Fm.lift,Source.mark,h i j]
  | all t _ h | ex t _ h =>
    simp only [Fm.lift,Source.mark,h _ (under .nat t j)]
  | imp _ _ f h | and _ _ f h | or _ _ f h =>
    simp only [Fm.lift,Source.mark,f i j,h i j]

theorem freshPoint (g : Nat) (s : SortTy) :
    Source.occ g (.set s) 0 (Tm.var0 s) = .blank := by
  cases s with
  | nat => rfl
  | set s =>
    simp [Source.occ,Source.chosen,Tm.var0,noCapture]

def specWire (G T X : E) := quantW T (bothW
    (memberW T blank (hitW G (inc T))) (markW G (constant 0) (constant 0) X))

theorem specWireSpec {G T X : E} {z : Nat} {s : SortTy} {a : Fm}
    (hg : unary G z = g) (hs : unary T z = s.level) (ha : unary X z = form a) :
    unary (specWire G T X) z = wire (Source.mark g (.set s) 0 (specFormula s a)) := by
  have v : under (.set s) s 0 = 0 := by simp [under,noCapture]
  have c : Source.occ g (.set s) 0 (.setVar s 0) = Source.hit g (.set s) := by
    simp [Source.occ,Source.chosen]
  simp only [specFormula,Fm.iff,Source.mark,v,c,freshPoint,freshMark g s a 0 0]
  have q : unary (inc T) z = (SortTy.set s).level := by rw [Aperture.Code.incEq,hs];rfl
  have j : unary (constant 0) z = SortTy.nat.level := Aperture.Code.constEq 0 z
  exact quantWSpec hs (bothWSpec (memberSpec hs (blankSpec _) (hitWSpec hg q))
    (markWSpec hg j (Aperture.Code.constEq 0 z) ha))

#print axioms specWireSpec

end Aperture.Graded.PrimitiveDescent.Walk
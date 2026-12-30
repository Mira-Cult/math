import OriginalSeedRecoder.Transport.OmegaLogicM
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

namespace Rename
open Expr.Printer

theorem commute (p : Expr.Printer) (x i k d a : M) (h : k ≤ₚ i) :
    p.shift (p.shift x k d) (i ⊕ₚ d) a = p.shift (p.shift x i a) k d := by
  revert h
  refine byFour (fun x i k d a => k ≤ₚ i →
    p.shift (p.shift x k d) (i ⊕ₚ d) a = p.shift (p.shift x i a) k d) ?_ ?_ ?_ ?_ x i k d a
  · unfold shift act; cert_matrix
  · intro i k d a _;rw [shiftZ,shiftZ,shiftZ,shiftZ]
  · intro t l r i k d a v lki
    rw [shiftAt _ v,shiftVar,shiftAt _ v,shiftVar]
    rcases leOrLt k (G t) with h|h
    · rw [shiftHigh h]
      rcases leOrLt i (G t) with g|g
      · rw [shiftHigh (leAddRight g d),shiftHigh g,shiftHigh (leTrans h (leParts _ _)),
          addAssoc,addAssoc,addComm d]
      · rw [shiftLow (ltAddRight g d),shiftLow g,shiftHigh h]
    · rw [shiftLow h,shiftLow (leTrans (leTrans h lki) (leParts i d)),
        shiftLow (leTrans h lki),shiftLow h]
  · intro t l r i k d a nt il ir lki
    rw [shiftNode _ nt,shiftSmart _ nt,shiftNode _ nt,shiftSmart _ nt,adv_add,
        il (adv_le t lki),ir (adv_le t lki)]

theorem shiftOp {n : Nat} (h : 1 < n) (x y i a : M) :
    machine.shift (op n x y) i a = op n (machine.shift x i a) (machine.shift y i a) := by
  rw [op,shiftSmart _ (tagGreater (n:=n) (by omega) Z),
    advanceAt (n:=n) (by omega),op]

theorem shiftWk (x i a : M) :
    machine.shift (wk x) (S i) a = wk (machine.shift x i a) := by
  simpa only [wk,Printer.weaken,O,addS,addZ] using commute machine x i Z O a (leZ i)
end Rename

theorem chWk (t x : M) :
    changeAt (changeUp t) (wk x) = wk (changeAt t x) := by
  simp only [changeAt,changeUp,fstPair,sndPair,plugWk,Rename.shiftWk]
  by_cases u : F t = Z
  · rw [u,condZ,condZ]
  · rw [← pos u,condS,condS]

theorem chLow (t x : M) (h : x <ₚ F (G t)) : changeAt t (variableN x) = variableN x := by
  rw [changeAt,Printer.plugV,Printer.shiftVar,Printer.shiftLow h,Printer.substLow _ h]
  by_cases u : F t = Z
  · rw [u,condZ]
  · rw [← pos u,condS]

theorem chFresh (t : M) : changeAt (changeUp t) (variableN Z) = variableN Z := by
  apply chLow;rw [changeUp,sndPair,fstPair];exact leSucc (leZ _)

theorem chOne (t : M) : changeAt (changeUp (changeUp t)) (variableN O) = variableN O := by
  apply chLow;simp only [changeUp,sndPair,fstPair];exact leSucc (leSucc (leZ _))

theorem chNumber (t x : M) : changeAt t (number x) = number x := by
  rw [changeAt,Printer.plugNum,Printer.shiftNum]
  by_cases u : F t = Z
  · rw [u,condZ]
  · rw [← pos u,condS]

theorem chOp {n : Nat} (h : 1 < n) (t x y : M) :
    changeAt t (op n x y) = op n (changeAt t x) (changeAt t y) := by
  simp only [changeAt,plugOp h,Rename.shiftOp h]
  by_cases u : F t = Z
  · rw [u,condZ,condZ,condZ]
  · rw [← pos u,condS,condS,condS]

theorem chArgs (t x y : M) :
    changeAt t (args x y) = args (changeAt t x) (changeAt t y) := by
  simp only [changeAt,plugArgs,shiftArgs]
  by_cases u : F t = Z
  · rw [u,condZ,condZ,condZ]
  · rw [← pos u,condS,condS,condS]
#print axioms Rename.commute
#print axioms chWk
#print axioms chOp
end Aperture.PRA.Finite.View

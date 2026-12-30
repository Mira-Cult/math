import OriginalSeedRecoder.Transport.OmegaMark
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

open Aperture.PRA.Finite.Expr.Plain (basisN rootMN rootBN expandN specWireN unboxWireN markN)
open Aperture.Graded.PrimitiveDescent.Walk (grow)

open Checker (termSub termLift underM liftM substM pushM wfM)
open Exec (ltLit small large eqvE)
open Aperture.PRA.Finite.Printer (readN readLeaf readNeg readPair readQuant closeD shiftD)
open Aperture.Graded.PrimitiveDescent.Walk (marking chosen occ incAt)

theorem occNum (v s i j : M) : occN v s i (pairN Z j) = blankN := by
  rw [occN,chosenAt,fstPair,condZ,condZ]
theorem occNumber (v i x : M) : occN v Z i x = blankN := by
  rw [occN,chosenAt]
  rcases casesZS (F x) with e|⟨u,e⟩
  · rw [e,condZ,condZ]
  · rw [e,condS,eqvMiss _ _ (Ne.symm (Equations.nz _)),condZ]
theorem occOther (h : s ≠ t) (v i j : M) :
    occN v (S s) i (pairN (S t) j) = blankN := by
  have u : S s ≠ S t := fun k => h (by simpa only [predS] using congrArg P k)
  rw [occN,chosenAt,fstPair,condS,eqvMiss _ _ u,condZ]
theorem occHere (v s i : M) : occN v (S s) i (pairN (S s) i) = hitWN v (S s) := by
  rw [occN,chosenAt,fstPair,sndPair,condS,eqvHit _ _ rfl,eqvHit _ _ rfl]
  exact condS ..
theorem occAway {j : M} (h : j ≠ i) (v s : M) :
    occN v (S s) i (pairN (S s) j) = blankN := by
  rw [occN,chosenAt,fstPair,sndPair,condS,eqvHit _ _ rfl,eqvMiss _ _ (Ne.symm h),condZ]

theorem pairSpan (h : t ≠ Z) (p : Cell v w z s x a)
    (q : Cell v u z (Checker.slotType t s) y b) :
    Span v d (wireLeaf t s w u) z (leaf t s x y) (leaf t s a b) := by
  rw [Checker.slotType] at q
  rw [leaf,leaf,condNZ h,condNZ h,wireLeaf]
  by_cases e : t = O
  · rw [eqvHit _ _ e] at q
    rw [eqvHit _ _ e,eqvHit _ _ e,eqvHit _ _ e]; exact wireEqual p q
  · rw [eqvMiss _ _ e] at q
    rw [eqvMiss _ _ e,eqvMiss _ _ e,eqvMiss _ _ e]; exact wireMem p q

theorem connSpan (p : Span v d w z x a) (q : Span v d u z y b) (t : M) :
    Span v d (wireConn t w u) z (connective t x y) (connective t a b) := by
  rw [wireConn,connective,connective]
  by_cases e : t = lit 4
  · rw [eqvHit _ _ e,eqvHit _ _ e,eqvHit _ _ e];exact p.arr q
  rw [eqvMiss _ _ e,eqvMiss _ _ e,eqvMiss _ _ e]
  by_cases f : t = lit 5
  · rw [eqvHit _ _ f,eqvHit _ _ f,eqvHit _ _ f];exact p.conj q
  · rw [eqvMiss _ _ f,eqvMiss _ _ f,eqvMiss _ _ f];exact p.disj q

theorem quantSpan (p : Span v d w (more s z) x a) (t : M) :
    Span v d (wireQuant t s w) z (quantify t s x) (quantify t s a) := by
  rw [wireQuant,quantify,quantify]
  by_cases f : t = lit 7
  · rw [eqvHit _ _ f,eqvHit _ _ f,eqvHit _ _ f];exact p.quant
  · rw [eqvMiss _ _ f,eqvMiss _ _ f,eqvMiss _ _ f];exact p.neg.quant.neg

theorem regularCell (v z t : M) (p : M) :
    Cell v blankN z (S t) (skip z (S t) p) p := by
  apply cellSucc.mpr;left;simp only [skipS,point,fstPair,sndPair,and_self]

theorem setENormal (e t : M) : Normal (setE t e) := by
  rcases casesZS t with rfl|⟨t,rfl⟩
  · rw [setE,condZ];exact normalEnter ..
  · rw [setE,condS];exact normalScope ..

#print axioms pairSpan
#print axioms connSpan
#print axioms quantSpan
end Aperture.PRA.Finite.View

import OriginalSeedRecoder.Transport.OmegaSetSeal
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

open Rows (width)
variable {e p j : M}

/-! Closing the duplicated slot. Apart from the selected occurrence,
the argument lookup is outside the missing physical age. -/
theorem skipAgain (z t p : M) :
    skip (S z) (S t) (skip z (S t) p) = skip z (S t) (skip z (S t) p) := by
  simp only [skipS,point,fstPair,sndPair,later]
  rcases leOrLt z (F p) with h|h
  · rw [large h,large (leSucc h),large (leTrans h (leStep _))]
  · rw [small h,small (leTrans h (leStep _) : F p <ₚ S z),small h]

theorem doubleSkip (v z t p : M) :
    Cell v blankN z (S t) (skip (S z) (S t) (skip z (S t) p)) (skip z (S t) p) := by
  rw [skipAgain];exact regularCell ..

theorem openTerm (k : s ≤ₚ v) (h : Normal e) (n : machine.normal y)
    (q : Checker.hasM c t x ≠ Z) (p : M) :
    Cell v (occN v (S s) (countAt p s) x) (width p) t
      (skip (S (width p)) t (tm (insX p s (alias s Z y) e) x))
      (tm (insX p s y e) x) := by
  obtain ⟨r,i,rfl⟩ : ∃ r i, x = pairN r i := ⟨_,_,(pair_decode _).symm⟩
  rcases casesZS r with rfl|⟨r,rfl⟩
  · obtain ⟨_,rfl⟩ := (Checker.hasNum ..).mp q
    rw [cellZero,skipZ,tmNum,tmNum,numIns,numIns,point,sndPair]
    exact ⟨rfl,nNum h _⟩
  obtain ⟨_,rfl⟩ := (Checker.hasSet ..).mp q
  simp only [tmSet,insX,preX,pushS,sndPair,lookupInsert]
  by_cases b : s = r
  · subst r
    by_cases m : i = countAt p s
    · subst i
      rw [occHere,postTop,postTop,skipS]
      simp only [point,fstPair,sndPair,later,small (leR _ : width p <ₚ S (width p))]
      simpa only [addZero,point] using aliasCell k (width p) Z n
    · rw [occAway m,postSame m rfl,postSame m rfl]
      exact doubleSkip ..
  · rw [occOther b,postOther b,postOther b];exact doubleSkip ..

#print axioms openTerm
#print axioms skipAgain
end Aperture.PRA.Finite.View

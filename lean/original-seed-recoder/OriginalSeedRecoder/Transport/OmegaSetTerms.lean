import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaMarkRules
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

def replacement (s p j : M) := pairN (S s) (j ⊕ₚ countAt p s)
declare_model_quote qreplacement for replacement [a, b, c] at v



theorem underPlus (s i t j : M) :
    underM s (j ⊕ₚ i) t = j ⊕ₚ underM s i t := by
  rw [underM,underM]
  by_cases h : s = t
  · rw [eqvHit _ _ h,eqvHit _ _ h,addS]
  · rw [eqvMiss _ _ h,eqvMiss _ _ h]
theorem replacementUnder (s p j t : M) :
    termLift t Z (replacement s p j) = replacement s (setP t p) j := by
  rw [replacement,liftSlot,underPlus,replacement,countSetP]
theorem forwardUnder (s e j t : M) :
    wk (forward s e j) = forward s (setE t e) j := by
  rw [wkForward,setE]
  rcases casesZS t with rfl|⟨t,rfl⟩
  · rw [condZ];simp only [forward,enter,pushZ,sndPair]
  · rw [condS]

theorem numPre (p e i : M) : num (preX p e) i = num e i := sameNum (fstPair ..) _
theorem numIns (p s u e i : M) : num (insX p s u e) i = num e i :=
  sameNum (by rw [insX,preX,pushS,fstPair,fstPair]) _

theorem setTerm (k : s ≤ₚ v) (h : Normal e) (q : Checker.hasM c t x ≠ Z) (p j : M) :
    Cell v (occN v (S s) (countAt p s) x) (width p) t
      (tm (insX p s (forward s e j) e) x)
      (tm (preX p e) (termSub (S s) (countAt p s) (replacement s p j) x)) := by
  obtain ⟨r,i,rfl⟩ : ∃ r i, x = pairN r i := ⟨_,_,(pair_decode _).symm⟩
  rcases casesZS r with rfl|⟨r,rfl⟩
  · obtain ⟨_,rfl⟩ := (Checker.hasNum ..).mp q
    rw [cellZero,termNumber,tmNum,tmNum,numPre,numIns,point,sndPair]
    exact ⟨rfl,nNum h _⟩
  obtain ⟨_,rfl⟩ := (Checker.hasSet ..).mp q
  rw [tmSet]
  by_cases b : s = r
  · subst r
    by_cases m : i = countAt p s
    · subst i
      rw [termSlot,occHere,replacement,tmSet]
      simp only [insX,preX,pushS,sndPair,lookupInsert,postTop,lookupSuffix]
      exact aliasCell k _ _ (nLookup h s j)
    · rw [termAt m,occAway m,tmSet]
      simp only [insX,preX,pushS,sndPair,lookupInsert,postSame m rfl]
      exact regularCell ..
  · rw [termFixed b,occOther b,tmSet]
    simp only [insX,preX,pushS,sndPair,lookupInsert,postOther b]
    exact regularCell ..

#print axioms setTerm
#print axioms replacementUnder
end Aperture.PRA.Finite.View

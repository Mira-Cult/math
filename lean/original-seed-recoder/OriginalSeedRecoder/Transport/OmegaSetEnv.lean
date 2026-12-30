import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaSetIndex
import OriginalSeedRecoder.Transport.ReviewLift
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

open Checker (underM termLift hasM)
def preX (p e : M) := pairN (F e) (cat p (G e))
def insX (p s v e : M) := preX p (push e (S s) v)
def setP (t p : M) :=
  let q := xs (raising Z O) p
  cond t q (consN (pairN (P t) (variableN Z)) q)
def setE (t e : M) := cond t (enter e t) (wkScope e)

declare_model_quote qpreX for preX [a, b] at v

declare_model_quote qinsX for insX [a, b, c, d] at v

declare_model_quote qsetP for setP [a, b] at v unfolding [setP, xs, raising]

declare_model_quote qsetE for setE [a, b] at v


theorem preXNil (e : M) : preX Z e = e := by rw [preX,catNil,pair_decode]
theorem insXNil (s v e : M) : insX Z s v e = push e (S s) v := preXNil _
theorem preXCons (t x p e : M) : preX (consN (pairN t x) p) e = push (preX p e) (S t) x := by
  simp only [preX,pushS,catCons,fstPair,sndPair]
theorem insXCons (t x p s v e : M) :
    insX (consN (pairN t x) p) s v e = push (insX p s v e) (S t) x := preXCons ..

theorem widthSetP (t p : M) : width (setP t p) = more t (width p) := by
  rcases casesZS t with rfl|⟨t,rfl⟩ <;>
    simp only [setP,more,condZ,condS,widthCons,xsWidth]
theorem countSetP (t p s : M) : countAt (setP t p) s = underM (S s) (countAt p s) t := by
  rcases casesZS t with rfl|⟨t,rfl⟩
  · rw [setP,condZ,countXs,underM,eqvMiss _ _ (Equations.nz _)]
  · rw [setP,condS,predS,underM]
    by_cases h : t = s
    · subst t;rw [countHere,countXs,eqvHit _ _ rfl]
    have n : S s ≠ S t := fun e => h (by simpa only [predS] using congrArg P e.symm)
    rw [countOther h,countXs,eqvMiss _ _ n]
theorem weakX (p e : M) : wkScope (preX p e) = preX (xs (raising Z O) p) (wkScope e) := by
  simp only [wkScope,chScope,preX,fstPair,sndPair,catXs]
theorem enterX (t p e : M) : enter (preX p e) t = preX (setP t p) (setE t e) := by
  rcases casesZS t with rfl|⟨t,rfl⟩
  · rw [enter,weakX];simp only [setP,setE,condZ,enter,preX,pushZ,fstPair,sndPair]
  · rw [enter,weakX,setP,setE,condS,condS,predS,preXCons]
theorem setEPush (t s e v : M) : setE t (push e (S s) v) = push (setE t e) (S s) (wk v) := by
  rcases casesZS t with rfl|⟨t,rfl⟩
  · rw [setE,setE,condZ,condZ,enter,enter,wkScope,chPush,chRaise]
    simp only [wkScope,pushS,pushZ,fstPair,sndPair]
  · rw [setE,setE,condS,condS,wkScope,chPush,chRaise];rfl
theorem enterXIns (t p s v e : M) :
    enter (insX p s v e) t = insX (setP t p) s (wk v) (setE t e) := by
  rw [insX,enterX,setEPush];rfl

theorem tmRaise {c t x : M} (h : hasM c t x ≠ Z) (s p v e : M) :
    tm (insX p s v e) (termLift (S s) (countAt p s) x) =
      skip (width p) t (tm (preX p e) x) := by
  obtain ⟨u,i,rfl⟩ : ∃ u i, x = pairN u i := ⟨_,_,(pair_decode _).symm⟩
  rcases casesZS u with rfl|⟨u,rfl⟩
  · obtain ⟨_,rfl⟩ := (Checker.hasNum ..).mp h
    simp only [termLift,fstPair,sndPair,condZ,condS,tmNum,skipZ]
    rw [sameNum (e:=insX p s v e) (b:=preX p e)
      (by simp only [insX,preX,pushS,fstPair])]
  · obtain ⟨_,rfl⟩ := (Checker.hasSet ..).mp h
    simp only [termLift,fstPair,sndPair,condS]
    by_cases q : s = u
    · subst u
      rw [eqvHit _ _ rfl]
      rcases leOrLt (countAt p s) i with r|r
      · rw [large r,tmSet,tmSet]
        simp only [insX,preX,pushS,sndPair]
        rw [lookupInsert,postSame (Ne.symm (ltNe (leSucc r : countAt p s <ₚ S i))) rfl,
          small (leSucc r),predS]
      · rw [small r,tmSet,tmSet]
        simp only [insX,preX,pushS,sndPair]
        rw [lookupInsert,postSame (ltNe r) rfl,large (leTrans (leStep _) r)]
    · have q' : S s ≠ S u := fun h => q (by simpa only [predS] using congrArg P h)
      rw [eqvMiss _ _ q',tmSet,tmSet]
      simp only [insX,preX,pushS,sndPair]
      rw [lookupInsert,postOther q]

#print axioms tmRaise
#print axioms countSetP
#print axioms enterXIns
end Aperture.PRA.Finite.View

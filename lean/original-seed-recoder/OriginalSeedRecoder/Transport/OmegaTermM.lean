import OriginalSeedRecoder.Transport.OmegaLookup
import OriginalSeedRecoder.Transport.OmegaNumberM
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

theorem nthAt {i g : M} (h : i <ₚ width g) : nth g i = slot i g := small h _ _
theorem nthOut {i g : M} (h : width g ≤ₚ i) : nth g i = number Z := large h _ _
theorem nthHere (x l : M) : nth (consN x l) Z = x := by
  rw [nthAt (by rw [widthCons];exact leSucc (leZ _)),slotZ]
theorem nthThere (x i l : M) : nth (consN x l) (S i) = nth l i := by
  rcases leOrLt (width l) i with h|h
  · rw [nthOut (by rw [widthCons];exact leSucc h),nthOut h]
  · rw [nthAt (by rw [widthCons];exact leSucc h),nthAt h,slotS]
theorem chNth (u l i : M) : changeAt u (nth l i) = nth (ns u l) i := by
  rcases leOrLt (width l) i with h|h
  · rw [nthOut h,chNumber,nthOut (by rw [nsWidth];exact h)]
  · rw [nthAt h,nthAt (by rw [nsWidth];exact h),nsSlot _ h]
theorem chMix (u t x y : M) : changeAt u (mix t x y) = mix t (changeAt u x) (changeAt u y) := by
  rw [mix,mix]
  by_cases g : t = lit 3
  · rw [eqvHit _ _ g,eqvHit _ _ g,chSum]
  · rw [eqvMiss _ _ g,eqvMiss _ _ g,chTimes]

def chNumN (a q : M) :=
  BoolCode.test (changeAt (F q) (num (G q) a)) (num (chScope (F q) (G q)) a)
theorem chNum (u e a : M) : changeAt u (num e a) = num (chScope u e) a := by
  have k := byNum (fun a q => changeAt (F q) (num (G q) a) = num (chScope (F q) (G q)) a)
    ⟨chNumN (F sym) (G sym), by intro v;simp only [chNumN,omega_quote,BoolCode.test_iff]⟩
    (by intro i q;rw [numVar,numVar,chNth,chScope,fstPair])
    (by intro i q;rw [numZero,numZero,chNumber])
    (by intro d q h;rw [numSucc,numSucc,chSn,h])
    (by intro t d q h l r;rw [numPair h,numPair h,chMix,l,r]) a (pairN u e)
  simpa only [fstPair,sndPair] using k

def tm (e a : M) := cond (F a) (point Z (num e (G a))) (lookup (P (F a)) (G a) (G e))
@[omega_quote] theorem qtm (a b : PR 1) (u : M) :
    at1 (tm a b) u = tm (at1 a u) (at1 b u) := by simp only [tm,omega_quote]

theorem tmNum (e a : M) : tm e (pairN Z a) = point Z (num e a) := by
  rw [tm,fstPair,sndPair,condZ]
theorem tmSet (e t i : M) : tm e (pairN (S t) i) = lookup t i (G e) := by
  rw [tm,fstPair,sndPair,condS,predS]

theorem chTm (u e a : M) : onPt u (tm e a) = tm (chScope u e) a := by
  obtain ⟨t,i,rfl⟩ : ∃ t i, a = pairN t i := ⟨_,_,(pair_decode _).symm⟩
  rcases casesZS t with rfl|⟨t,rfl⟩
  · rw [tmNum,tmNum,point,onPair,chNum,point]
  · rw [tmSet,tmSet,chLookup,chScope,sndPair]

theorem nNum {e : M} (he : Normal e) (a : M) : machine.normal (num e a) := by
  rw [←chNormal,chNum,he]
theorem nTm {e : M} (he : Normal e) (a : M) : machine.normal (G (tm e a)) := by
  rw [←chNormal,←onTerm,chTm,he]
theorem wkNum (e a : M) : wk (num e a) = num (wkScope e) a := by rw [←chRaise,chNum];rfl
theorem wkTm (e a : M) : onPt (raising Z O) (tm e a) = tm (wkScope e) a := chTm ..

#print axioms chNum
#print axioms chTm
#print axioms nTm
end Aperture.PRA.Finite.View

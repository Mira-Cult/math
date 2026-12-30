import OriginalSeedRecoder.Transport.OmegaSetEnv
import OriginalSeedRecoder.Transport.OmegaAgeMem
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

open Checker (wfM liftM pushM)

theorem ageLeaf {t : M} (h : t ≠ Z) (z s x y : M) :
    ageShift z (leaf t s x y) =
      leaf t s (skip z s x) (skip z (Checker.slotType t s) y) := by
  rw [leaf,leaf,condNZ h,condNZ h,Checker.slotType]
  by_cases u : t = O
  · rw [eqvHit _ _ u,eqvHit _ _ u,eqvHit _ _ u,ageEqual]
  · rw [eqvMiss _ _ u,eqvMiss _ _ u,eqvMiss _ _ u,ageMem]

theorem ageConnect {x y z : M} (h : mobile z x) (k : mobile z y) (t : M) :
    ageShift z (connective t x y) = connective t (ageShift z x) (ageShift z y) := by
  rw [connective,connective]
  by_cases u : t = lit 4
  · rw [eqvHit _ _ u,eqvHit _ _ u,Plain.ageArr h k]
  rw [eqvMiss _ _ u,eqvMiss _ _ u]
  by_cases e : t = lit 5
  · rw [eqvHit _ _ e,eqvHit _ _ e,ageConj h k]
  · rw [eqvMiss _ _ e,eqvMiss _ _ e,ageDisj h k]

theorem ageBinder {s z a : M} (h : mobile (more s z) a) (t : M) :
    ageShift z (quantify t s a) = quantify t s (ageShift (more s z) a) := by
  rw [quantify,quantify]
  by_cases e : t = lit 7
  · rw [eqvHit _ _ e,eqvHit _ _ e,ageQuant]
  · rw [eqvMiss _ _ e,eqvMiss _ _ e,ageNeg (mobQuant s (mobNeg h)),ageQuant,ageNeg h]

def slopeTail (t e : M) :=
  pairN (F e) (pairN (setP t (F (G e))) (pairN (wk (F (G (G e)))) (setE t (G (G (G e))))))
def slopeShift (t e : M) := pairN (pushM (F e) t) (slopeTail t (G e))
def slope (a c s p v e : M) :=
  wfM c a ≠ Z → interp (insX p s v e) (liftM (S s) (countAt p s) a) =
     ageShift (width p) (interp (preX p e) a)

def slopeCheck (a k : M) :=
  let s := F k
  let p := F (G k)
  let v := F (G (G k))
  let e := G (G (G k))
  BoolCode.test (interp (insX p s v e) (liftM (S s) (countAt p s) a))
    (ageShift (width p) (interp (preX p e) a))

theorem slopeAll {a c : M} (s p v e : M) (h : wfM c a ≠ Z) :
    interp (insX p s v e) (liftM (S s) (countAt p s) a) =
      ageShift (width p) (interp (preX p e) a) := by
  have q := byChange
    (fun x k => slope x (F k) (F (G k)) (F (G (G k))) (F (G (G (G k)))) (G (G (G (G k)))))
    ((Checker.wfTest Num.arg.snd.fst Num.arg.fst).imp
      ⟨slopeCheck (F sym) (G (G sym)),by
        intro u;simp only [slopeCheck,omega_quote,BoolCode.test_iff]⟩)
    slopeShift ((Checker.pushTerm Num.arg.snd.fst Num.arg.fst.snd.fst).pairCode
      ⟨slopeTail (F (G (F sym))) (G (G sym)),by intro u;simp only [slopeTail,omega_quote]⟩)
    (by intro d k _
        simp only [liftBot,interpLeaf (t:=Z) (ltLit (show 0 < 3 by decide)),leaf,condZ,bot,ageRigid])
    (by intro t u x y k m n w
        rw [Checker.wfPairM m n] at w
        simp only [Checker.liftAtomM m n,interpLeaf m,fstPair,sndPair,ageLeaf n,
          tmRaise w.1.2,tmRaise w.2])
    (by intro d k ih w
        rw [Checker.wfNeg] at w
        rw [Checker.liftNegM,interpNeg,interpNeg,ih w,ageNeg (mAny (Plain.interpMobile ..) _)])
    (by intro t x y k lo hi l r w
        rw [Checker.wfBinary lo hi] at w
        simp only [Checker.liftPairM lo hi,interpPair lo hi,fstPair,sndPair,l w.1,r w.2,
          ageConnect (mAny (Plain.interpMobile ..) _) (mAny (Plain.interpMobile ..) _)])
    (by intro t u x k m ih w
        rw [Checker.wfQuant m] at w
        have z := ih (by rw [slopeShift,fstPair];exact w.2)
        simp only [slopeShift,slopeTail,fstPair,sndPair,countSetP,widthSetP] at z
        simp only [Checker.liftQuantM m,interpQuant m,fstPair,sndPair,enterXIns,enterX,z,
          ageBinder (mAny (Plain.interpMobile ..) _)])
    a (pairN c (pairN s (pairN p (pairN v e))))
  simp only [slope,fstPair,sndPair] at q
  exact q h

theorem liftPush {c a : M} (s e v : M) (h : wfM c a ≠ Z) :
    interp (push e (S s) v) (liftM (S s) Z a) = ageShift Z (interp e a) := by
  simpa only [insXNil,countNil,widthNil,preXNil] using slopeAll s Z v e h

theorem liftS {c a : M} (s e : M) (h : wfM c a ≠ Z) :
    interp (enter e (S s)) (liftM (S s) Z a) = ageShift Z (wk (interp e a)) := by
  rw [enter,liftPush _ _ _ h,wkInterp]

#print axioms slopeAll
#print axioms liftS
end Aperture.PRA.Finite.View

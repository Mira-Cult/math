import OriginalSeedRecoder.Transport.OmegaBoxM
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

open Exec (liftAt linkAt)
variable {h m k : M}

theorem strictlyHigher (s : M) : S s ≠ s := Ne.symm (ltNe (leR (S s) : s <ₚ S s))

theorem memberViewZero (e a : M) :
    interp (enter (push e (S Z) (witness Z a e)) Z) (Checker.membership Z Z) =
      double (atNum (witness Z a (wkScope e)) (variableN Z)) := by
  rw [Checker.membership,Checker.bin,interpMem,tmNum,tmSet,memZero]
  have nh (g : M) : num g Z = nth (F g) Z := by
    have u := numVar g Z
    rw [Checker.zeroPair] at u;exact u
  rw [enter,wkScope,chPush]
  simp only [pushZ,pushS,nh,fstPair,sndPair,lookupHere,nthHere,
    chWitness,point,atom,atNum,wkScope]

theorem memberViewSet (e a t : M) :
    interp (enter (push e (S (S t)) (witness (S t) a e)) (S t)) (Checker.membership (S t) Z) =
      mem (S t) (pt (variableN Z)) (older (pt (witness (S t) a (wkScope e)))) := by
  rw [Checker.membership,Checker.bin,interpMem,tmSet,tmSet]
  rw [enter,wkScope,chPush]
  simp only [pushS,sndPair,lookupHere,lookupOther (strictlyHigher t),chWitness,pt,wkScope]

theorem compLeft (k : s ≤ₚ v) (w : wfM (pushM c s) a ≠ Z) (e : M) :
    Span v d (memberWN s blankN (hitWN v (S s))) (more s Z)
      (interp (enter (push e (S s) (witness s a e)) s) (Checker.membership s Z))
      (component e a s) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [componentZero,memberZero,memberViewZero,moreZero]
    exact (hitNumber (normalScope ..) (machine.normalVar _)).dbl
  · rw [componentSet,memberViewSet,moreSucc]
    exact boxWire k w _ _

theorem compGap (w : wfM (pushM c s) a ≠ Z) (e x : M) :
    interp (enter (push e (S s) x) s) (liftM (S s) Z a) = ageShift (more s Z) (interp (enter e s) a) := by
  have u := slopeAll s (setP s Z) (wk x) (setE s e) w
  rw [countSetP,countNil,underM,eqvMiss _ _ (strictlyHigher _),widthSetP,Rows.widthNil,
    ←enterXIns,←enterX,insXNil,preXNil] at u
  exact u

theorem compRight (w : wfM (pushM c s) a ≠ Z) (e : M) :
    Span v d (markN v Z Z a) (more s Z)
      (interp (enter (push e (S s) (witness s a e)) s) (liftM (S s) Z a))
      (interp (enter e s) a) := by
  rw [compGap w];exact vanished _ _ _ _ _ (normalEnter ..)

theorem interpBic (e x y : M) : interp e (Checker.bic x y) = equiv (interp e x) (interp e y) := by
  simp only [Checker.bic,Checker.bin,
    interpPair (ltLit (show 3 < 4 by decide)) (ltLit (show 4 < 7 by decide)),
    interpPair (ltLit (show 3 < 5 by decide)) (ltLit (show 5 < 7 by decide)),
    fstPair,sndPair,connective,Exec.eqvLit];rfl

theorem compWire (k : s ≤ₚ v) (w : wfM (pushM c s) a ≠ Z) (e : M) :
    Span v d (specWireN v s a) Z
      (interp (push e (S s) (witness s a e)) (specFormula s a)) (specialized e a s) := by
  rw [specFormula,Checker.bin,interpQuant (leR _),fstPair,sndPair,quantify,
    eqvHit _ _ rfl,interpBic]
  exact ((compLeft k w e).iffW (compRight w e)).quant

theorem sealComp (h : Normal e) (k : s ≤ₚ v) (w : wfM (pushM c s) a ≠ Z) :
    Span v d (noWire (specWireN v s a)) Z
      (opened (neg (interp (enter e (S s)) (specFormula s a))) (witness s a e))
      (neg (specialized e a s)) := by
  rw [opened,plugNeg,←opened,openInterp h (witnessNormal ..)]
  exact (compWire k w e).neg

#print axioms compGap
#print axioms compWire
#print axioms sealComp
end Aperture.PRA.Finite.View

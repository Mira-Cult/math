import OriginalSeedRecoder.Transport.ReviewNumInd
import OriginalSeedRecoder.Transport.ReviewPush

/-! Arithmetic variables remain well scoped under weakening and
    capture-avoiding substitution. These hold on all raw terms accepted
    by the well-formedness test, with no grammar premise. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (leOrLt less small large eqv eqvHit eqvMiss)

def nTest {a b : M → M} (x : Num a) (y : Num b) :
    Test fun u => nWf (a u) (b u) ≠ Z :=
  Test.ne (numTerm Q.wfN x y) Num.zero

theorem nCongr {c d : M} (hc : F c = F d) (hd : depth c Z = depth d Z) (x : M) :
    nWf c x ≠ Z → nWf d x ≠ Z := by
  have t := byNumber
    (fun a e : M => (F (F e) = F (G e) → depth (F e) Z = depth (G e) Z →
      nWf (F e) a ≠ Z → nWf (G e) a ≠ Z))
    ((Test.eq Num.arg.snd.fst.fst Num.arg.snd.snd.fst).imp
      ((Test.eq (depthTerm Num.arg.snd.fst Num.zero) (depthTerm Num.arg.snd.snd Num.zero)).imp
      ((nTest Num.arg.snd.fst Num.arg.fst).imp (nTest Num.arg.snd.snd Num.arg.fst))))
    (by intro i e a b;rw [wfVar,wfVar,a,b];exact id)
    (by intro i e a b;rw [wfZero,wfZero,a];exact id)
    (by intro i e ih;rw [wfSucc,wfSucc];exact ih)
    (by intro t z e b l r a k;rw [← pair_decode z,wfOp b,wfOp b]
        exact fun h => ⟨l a k h.1,r a k h.2⟩)
    x (pairN c d)
  rw [fstPair,sndPair] at t
  exact t hc hd

def LiftNum (x c k : M) := ContextOK c → nWf c x ≠ Z →
    nWf (pushM c Z) (nLift k x) ≠ Z

def liftNumTest : Test (M:=M) fun u => LiftNum (F u) (F (G u)) (G (G u)) :=
  let x := (Num.arg (M:=M)).fst
  let c := Num.arg.snd.fst
  let k := Num.arg.snd.snd
  (contextTest c).imp ((nTest c x).imp
    (nTest (pushTerm c Num.zero) (numTerm Q.liftN k x)))

theorem liftNum (x c k : M) : LiftNum x c k := by
  have t := byNumber (fun a e : M => LiftNum a (F e) (G e)) liftNumTest
    (by
      intro i e h a;obtain ⟨g,l⟩ := (wfVar _ _).mp a
      rw [liftVar]
      rcases leOrLt (G e) i with b|b
      · rw [large b,wfVar,ctxWidth,depthHit h g]
        exact ⟨g,leSucc l⟩
      · rw [small b,wfVar,ctxWidth,depthHit h g]
        exact ⟨g,leTrans l (leStep _)⟩)
    (by intro i e h a;rw [liftZero,wfZero,ctxWidth];exact (wfZero _ _).mp a)
    (by intro i e ih h a;rw [liftSucc,wfSucc];rw [wfSucc] at a;exact ih h a)
    (by intro t z e b l r h a
        rw [← pair_decode z,wfOp b] at a
        rw [← pair_decode z,liftOp b,wfOp b]
        exact ⟨l h a.1,r h a.2⟩)
    x (pairN c k)
  rw [fstPair,sndPair] at t
  exact t

theorem lowered {i d k : M} (a : k <ₚ i) (b : i <ₚ S d) : P i <ₚ d := by
  rcases peel i with rfl|⟨i,rfl⟩
  · exact (noSuccZ _ a).elim
  · rw [predS];exact lePred b

def SubNum (x c k w : M) := ContextOK c → k ≤ₚ depth c Z → nWf c w ≠ Z →
    nWf (pushM c Z) x ≠ Z → nWf c (nSub k w x) ≠ Z

def subNumTest : Test (M:=M) fun u => SubNum (F u) (F (G u)) (F (G (G u))) (G (G (G u))) :=
  let x := (Num.arg (M:=M)).fst
  let c := Num.arg.snd.fst
  let k := Num.arg.snd.snd.fst
  let w := Num.arg.snd.snd.snd
  (contextTest c).imp ((Test.le k (depthTerm c Num.zero)).imp ((nTest c w).imp
    ((nTest (pushTerm c Num.zero) x).imp
      (nTest c (numTerm Q.substN (k.pairCode w) x)))))

theorem subNum (x c k w : M) : SubNum x c k w := by
  have t := byNumber (fun a e : M => SubNum a (F e) (F (G e)) (G (G e))) subNumTest
    (by
      intro i e h b hw a;rw [wfVar,ctxWidth] at a
      obtain ⟨g,l⟩ := a
      rw [depthHit h g] at l
      rw [subVar]
      rcases leOrLt i (F (G e)) with z|z
      · rcases ltOrEq z with r|r
        · rw [eqvMiss _ _ (ltNe r),large z,wfVar]
          exact ⟨g,leTrans r b⟩
        · rw [eqvHit _ _ r];exact hw
      · rw [eqvMiss _ _ (ltNe z).symm,small z,wfVar]
        exact ⟨g,lowered z l⟩)
    (by intro i e h b hw a;rw [wfZero,ctxWidth] at a;rw [subZeroN,wfZero];exact a)
    (by intro i e ih h b hw a;rw [subSucc,wfSucc];rw [wfSucc] at a;exact ih h b hw a)
    (by intro t z e b l r h k' hw a
        rw [← pair_decode z,wfOp b] at a
        rw [← pair_decode z,subOp b,wfOp b]
        exact ⟨l h k' hw a.1,r h k' hw a.2⟩)
    x (pairN c (pairN k w))
  rw [fstPair,sndPair,fstPair,sndPair] at t
  exact t

#print axioms nCongr
#print axioms liftNum
#print axioms subNum
end Aperture.PRA.Finite.Checker

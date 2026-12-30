import OriginalSeedRecoder.Transport.OmegaNumEnter
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

open Checker (substM)
def nNext (s c : M) :=
  pairN (numP s (F c))
    (pairN (numE s (F (G c))) (pairN (wk (F (G (G c)))) (numW s (G (G (G c))))))
def growth (a p e v w : M) :=
  interp (ins p v e) (Checker.liftM Z (width p) a) = interp (pre p e) a ∧
  interp (pre p e) (substM Z (width p) (pairN Z w) a) = interp (ins p (num (pre p e) w) e) a
def growthN (a p e v w : M) := BoolCode.both
  (BoolCode.test (interp (ins p v e) (Checker.liftM Z (width p) a)) (interp (pre p e) a))
  (BoolCode.test (interp (pre p e) (substM Z (width p) (pairN Z w) a))
    (interp (ins p (num (pre p e) w) e) a))

theorem growthAll (a p e v w : M) : growth a p e v w := by
  have h := byChange
    (fun a k => growth a (F k) (F (G k)) (F (G (G k))) (G (G (G k))))
    ⟨growthN (F sym) (F (G sym)) (F (G (G sym))) (F (G (G (G sym)))) (G (G (G (G sym)))),
      by intro u;simp only [growth,growthN,omega_quote,BoolCode.both_iff,BoolCode.test_iff]⟩
    nNext ⟨nNext (F (G (F sym))) (G sym),
      by intro u;simp only [nNext,numP,numE,numW,ns,raising,omega_quote]⟩
    (by intro d k
        simp only [growth,liftBot,subBot,interpLeaf (t:=Z) (ltLit (show 0 < 3 by decide)),
          leaf,condZ,and_self])
    (by intro t s x y k h n
        simp only [growth,Checker.liftAtomM h n,Checker.subAtomM h n,interpLeaf h,fstPair,sndPair,
          tmLiftN,tmSubN,and_self])
    (by intro d k h
        simp only [growth,Checker.liftNegM,Checker.subNegM,interpNeg,h.1,h.2,and_self])
    (by intro t x y k lo hi l r
        simp only [growth,Checker.liftPairM lo hi,Checker.subPairM lo hi,interpPair lo hi,
          fstPair,sndPair,l.1,l.2,r.1,r.2,and_self])
    (by intro t s x k hi ih
        simp only [nNext,fstPair,sndPair,growth,widthP,numUnder] at ih
        simp only [growth,Checker.liftQuantM hi,Checker.subQuantM hi,interpQuant hi,
          fstPair,sndPair,termW,enterIns,enterPre,ih.1,ih.2,and_self])
    a (pairN p (pairN e (pairN v w)))
  simpa only [fstPair,sndPair] using h

theorem liftN (e a v : M) : interp (push e Z v) (Checker.liftM Z Z a) = interp e a := by
  simpa only [insNil,widthNil,preNil] using (growthAll a Z e v Z).1
theorem subN (e a w : M) :
    interp e (substM Z Z (pairN Z w) a) = interp (push e Z (num e w)) a := by
  simpa only [insNil,widthNil,preNil] using (growthAll a Z e Z w).2

theorem nextN (e a x : M) :
    interp (push e Z x) (substM Z Z (pairN Z (pairN (lit 2) Z)) (Checker.liftM Z O a)) =
      interp (push e Z (sn x)) a := by
  have j : num (push e Z x) Z = x := by
    rw [← Checker.zeroPair,numVar,Checker.zeroPair,pushZ,fstPair,nthHere]
  rw [subN,numSucc,j]
  have k := (growthAll a (consN (sn x) Z) e x Z).1
  rw [insCons,insNil,widthCons,widthNil,preCons,preNil] at k
  exact k

#print axioms growthAll
#print axioms liftN
#print axioms subN
#print axioms nextN
end Aperture.PRA.Finite.View

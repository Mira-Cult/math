import OriginalSeedRecoder.Transport.OmegaSetTerms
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

/-! Uniform specialization under an arbitrary stack of mixed binders. -/
def cutInit (v d s p e j : M) := pairN (pairN v d) (pairN (pairN s p) (pairN e j))
def cutBind (t l : M) := cutInit (F (F l)) (G (F l)) (F (F (G l)))
  (setP t (G (F (G l)))) (setE t (F (G (G l)))) (G (G (G l)))
def cutStep (t k : M) := pairN (pushM (F k) t) (cutBind t (G k))

def cutRule (a c v d s p e j : M) :=
  wfM c a ≠ Z → s ≤ₚ v → Normal e →
    Span v d (markN v (S s) (countAt p s) a) (width p)
      (interp (insX p s (forward s e j) e) a)
      (interp (preX p e) (substM (S s) (countAt p s) (replacement s p j) a))
def cutCase (a c l : M) :=
  cutRule a c (F (F l)) (G (F l)) (F (F (G l))) (G (F (G l))) (F (G (G l))) (G (G (G l)))
def cutCheck (a l : M) :=
  let v := F (F l)
  let d := G (F l)
  let s := F (F (G l))
  let p := G (F (G l))
  let e := F (G (G l))
  let j := G (G (G l))
  spanN v d (markN v (S s) (countAt p s) a) (width p)
    (interp (insX p s (forward s e j) e) a)
    (interp (preX p e) (substM (S s) (countAt p s) (replacement s p j) a))

def cutTest : Test (M:=M) fun u => cutCase (F u) (F (G u)) (G (G u)) :=
  (Checker.wfTest Num.arg.snd.fst Num.arg.fst).imp <|
    (show Test (M:=M) (fun u => F (F (G (G (G u)))) ≤ₚ F (F (G (G u)))) from
      ⟨BoolCode.le (F (F (G (G (G sym))))) (F (F (G (G sym)))),
        by intro u;simp only [omega_quote,BoolCode.le_iff]⟩).imp <|
    (show Test (M:=M) (fun u => Normal (F (G (G (G (G u)))))) from
      ⟨BoolCode.test (chScope (raising Z Z) (F (G (G (G (G sym)))))) (F (G (G (G (G sym))))),
        by intro u;simp only [raising,Normal,omega_quote,BoolCode.test_iff]⟩).imp
    ⟨cutCheck (F sym) (G (G sym)),by
      intro u;simp only [cutCheck,omega_quote,spanIff]⟩

theorem setSeal (p j : M) (k : s ≤ₚ v) (w : wfM c a ≠ Z) (h : Normal e) :
    Span v d (markN v (S s) (countAt p s) a) (width p)
      (interp (insX p s (forward s e j) e) a)
      (interp (preX p e) (substM (S s) (countAt p s) (replacement s p j) a)) := by
  have m := byChange (fun x r => cutCase x (F r) (G r)) cutTest cutStep
    ((Checker.pushTerm Num.arg.snd.fst Num.arg.fst.snd.fst).pairCode
      ⟨cutBind (F (G (F sym))) (G (G sym)),by intro i;simp only [cutBind,cutInit,omega_quote]⟩)
    (by intro a r _ _ _
        simp only [markBot,subBot,interpLeaf (t:=Z) (ltLit (show 0 < 3 by decide)),leaf,condZ]
        exact Span.rigid _)
    (by intro t u x y r lo z f l n
        rw [Checker.wfPairM lo z] at f
        simp only [markAtom lo z,Checker.subAtomM lo z,interpLeaf lo,fstPair,sndPair]
        exact pairSpan z (setTerm l n f.1.2 _ _) (setTerm l n f.2 _ _))
    (by intro a r ih f l n
        rw [Checker.wfNeg] at f
        rw [markNeg,Checker.subNegM,interpNeg,interpNeg]
        exact (ih f l n).neg)
    (by intro t x y r lo hi b g f l n
        rw [Checker.wfBinary lo hi] at f
        simp only [markPair lo hi,Checker.subPairM lo hi,interpPair lo hi,fstPair,sndPair]
        exact connSpan (b f.1 l n) (g f.2 l n) t)
    (by intro t u x r b ih f l _
        rw [Checker.wfQuant b] at f
        simp only [cutCase,cutRule,cutStep,cutBind,cutInit,fstPair,sndPair] at ih
        have r' := ih f.2 l (setENormal ..)
        simp only [markQuant b,Checker.subQuantM b,interpQuant b,fstPair,sndPair,
          enterXIns,enterX,replacementUnder]
        rw [forwardUnder _ _ _ u]
        rw [countSetP,widthSetP] at r'
        exact quantSpan r' t)
    a (pairN c (cutInit v d s p e j))
  simp only [cutCase,cutRule,cutInit,fstPair,sndPair] at m
  exact m w k h

theorem sealSub (k : s ≤ₚ v) (w : wfM (pushM c (S s)) a ≠ Z) (h : Normal e) :
    Span v d (markN v (S s) Z a) Z
      (opened (interp (enter e (S s)) a) (forward s e j))
      (interp e (substM (S s) Z (pairN (S s) j) a)) := by
  rw [openInterp h (forwardNormal h _ _)]
  simpa only [replacement,insXNil,preXNil,countNil,Rows.widthNil,addZ] using
    setSeal (d:=d) Z j k w h

#print axioms setSeal
#print axioms sealSub
end Aperture.PRA.Finite.View

import OriginalSeedRecoder.Transport.OmegaUnbox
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

def vanishState (v d z i e : M) := pairN (pairN v d) (pairN z (pairN i e))
def vanishStep (t k : M) := vanishState (F (F k)) (G (F k)) (more t (F (G k)))
  (underM Z (F (G (G k))) t) (enter (G (G (G k))) t)
def vanish (a v d z i e : M) := Normal e →
  Span v d (markN v Z i a) z (ageShift z (interp e a)) (interp e a)
def vanishN (a v d z i e : M) :=
  spanN v d (markN v Z i a) z (ageShift z (interp e a)) (interp e a)

theorem vanished (v d z i a : M) (h : Normal e) :
    Span v d (markN v Z i a) z (ageShift z (interp e a)) (interp e a) := by
  have q := byChange (fun a k => vanish a (F (F k)) (G (F k)) (F (G k))
      (F (G (G k))) (G (G (G k))))
    ((show Test (M:=M) (fun u => Normal (G (G (G (G u))))) from
      ⟨BoolCode.test (chScope (raising Z Z) (G (G (G (G sym))))) (G (G (G (G sym)))),
        by intro u;simp only [raising,Normal,omega_quote,BoolCode.test_iff]⟩).imp
      ⟨vanishN (F sym) (F (F (G sym))) (G (F (G sym))) (F (G (G sym)))
        (F (G (G (G sym)))) (G (G (G (G sym)))),
        by intro u;simp only [vanishN,omega_quote,spanIff]⟩)
    vanishStep
    ⟨vanishStep (F (G (F sym))) (G sym),by intro u;simp only [vanishStep,vanishState,omega_quote]⟩
    (by intro a r _
        simp only [markBot,interpLeaf (t:=Z) (ltLit (show 0 < 3 by decide)),leaf,condZ,bot,ageRigid]
        exact Span.rigid _)
    (by intro t u x y r lo b n
        simp only [markAtom lo b,interpLeaf lo,fstPair,sndPair,ageLeaf b,occNumber]
        exact pairSpan b (blankCell _ _ (nTm n x)) (blankCell _ _ (nTm n y)))
    (by intro a r ih n
        rw [markNeg,interpNeg,ageNeg (mAny (Plain.interpMobile ..) _)]
        exact (ih n).neg)
    (by intro t x y r lo hi b g n
        simp only [markPair lo hi,interpPair lo hi,fstPair,sndPair,
          ageConnect (mAny (Plain.interpMobile ..) _) (mAny (Plain.interpMobile ..) _)]
        exact connSpan (b n) (g n) t)
    (by intro t u x r b ih _
        simp only [vanish,vanishStep,vanishState,fstPair,sndPair] at ih
        simp only [markQuant b,interpQuant b,fstPair,sndPair,ageBinder (mAny (Plain.interpMobile ..) _)]
        exact quantSpan (ih (normalEnter ..)) t)
    a (vanishState v d z i e)
  simp only [vanish,vanishState,fstPair,sndPair] at q
  exact q h

#print axioms vanished
end Aperture.PRA.Finite.View

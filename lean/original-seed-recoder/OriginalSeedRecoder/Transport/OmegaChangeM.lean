import OriginalSeedRecoder.Transport.OmegaInterp
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

theorem chLeaf (u t s x y : M) :
    changeAt u (leaf t s x y) = leaf t s (onPt u x) (onPt u y) := by
  rw [leaf,leaf]
  by_cases g : t = Z
  · rw [g,condZ,condZ,chBot]
  rw [condNZ g,condNZ g]
  by_cases k : t = O
  · rw [eqvHit _ _ k,eqvHit _ _ k,chEqual]
  · rw [eqvMiss _ _ k,eqvMiss _ _ k,chMem]

theorem chPair (u t x y : M) :
    changeAt u (connective t x y) = connective t (changeAt u x) (changeAt u y) := by
  rw [connective,connective]
  by_cases g : t = lit 4
  · rw [eqvHit _ _ g,eqvHit _ _ g,chArr]
  rw [eqvMiss _ _ g,eqvMiss _ _ g]
  by_cases k : t = lit 5
  · rw [eqvHit _ _ k,eqvHit _ _ k,chConj]
  · rw [eqvMiss _ _ k,eqvMiss _ _ k,chDisj]

theorem chBinder (u t s a : M) :
    changeAt u (quantify t s a) = quantify t s (changeAt (changeUp u) a) := by
  rw [quantify,quantify]
  by_cases g : t = lit 7
  · rw [eqvHit _ _ g,eqvHit _ _ g,chQuant]
  · rw [eqvMiss _ _ g,eqvMiss _ _ g,chNeg,chQuant,chNeg]

def chInterpN (a u e : M) := BoolCode.test (changeAt u (interp e a)) (interp (chScope u e) a)
def underBind (s e : M) := pairN (changeUp (F e)) (enter (G e) s)

theorem chInterp (u e a : M) : changeAt u (interp e a) = interp (chScope u e) a := by
  have h := Checker.byForm
    (fun a e => changeAt (F e) (interp (G e) a) = interp (chScope (F e) (G e)) a)
    ⟨chInterpN (F sym) (F (G sym)) (G (G sym)),
      by intro u;simp only [chInterpN,omega_quote,BoolCode.test_iff]⟩
    underBind ⟨underBind (F (G (F sym))) (G sym),by intro u;simp only [underBind,omega_quote]⟩
    (by intro t d u h;rw [interpLeaf h,interpLeaf h,chLeaf,chTm,chTm])
    (by intro d u h;rw [interpNeg,interpNeg,chNeg,h])
    (by intro t d u l h r q;rw [interpPair l h,interpPair l h,chPair,r,q])
    (by intro t d u l h
        rw [underBind,fstPair,sndPair,chEnter] at h
        rw [interpQuant l,interpQuant l,chBinder,h]) a (pairN u e)
  simpa only [fstPair,sndPair] using h

theorem nInterp {e : M} (he : Normal e) (a : M) : machine.normal (interp e a) := by
  rw [←chNormal,chInterp,he]
theorem wkInterp (e a : M) : wk (interp e a) = interp (wkScope e) a := by
  rw [←chRaise,chInterp];rfl
theorem plugInterp (e a i x : M) :
    machine.plug (interp e a) i x = interp (chScope (plugging i x) e) a := by
  rw [←changePlug,chInterp]

theorem openWeakScope {e : M} (h : Normal e) (x : M) : chScope (plugging Z x) (wkScope e) = e := by
  rw [normalIff] at h
  have a : ns (plugging Z x) (ns (raising Z O) (F e)) = F e := by
    apply sameRows (by simp only [nsWidth])
    intro i k;rw [nsWidth,nsWidth] at k
    rw [nsSlot _ (by rw [nsWidth];exact k),nsSlot _ k,changePlug,chRaise]
    exact openedWk _ _ (h.1 i k)
  have b : xs (plugging Z x) (xs (raising Z O) (G e)) = G e := by
    apply sameRows (by simp only [xsWidth])
    intro i k;rw [xsWidth,xsWidth] at k
    rw [xsSlot _ (by rw [xsWidth];exact k),xsSlot _ k]
    simp only [onPt,point,fstPair,sndPair,changePlug,chRaise]
    rw [show machine.plug (wk _) Z x = _ from openedWk _ _ (h.2 i k),pair_decode]
  simp only [wkScope,chScope,fstPair,sndPair,a,b,pair_decode]

theorem openedFresh {x : M} (hx : machine.normal x) :
    opened (variableN Z) x = x := by
  rw [opened,Printer.plugV,Printer.substEq];exact hx

theorem openInterp {e x : M} (he : Normal e) (hx : machine.normal x) (s a : M) :
    opened (interp (enter e s) a) x = interp (push e s x) a := by
  rw [opened,plugInterp,enter,chPush,openWeakScope he,changePlug]
  exact congrArg (fun v => interp (push e s v) a) (openedFresh hx)

#print axioms chInterp
#print axioms openInterp
end Aperture.PRA.Finite.View

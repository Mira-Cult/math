import OriginalSeedRecoder.Transport.ZeroIndBody
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss less lessE eqvE small large leOrLt)
open BoolCode (both either)
open View (numeral num wkScope enter vNumeral nNumeral wkNumeral atNum)
variable {M : Type} [Ops M] [Model M]
open View (arr vArr hArr wkArr nArr hNumeral vAtNum hAtNum nAtNum wkAtNum)
variable {a b d v D g i j n x y z p q r t u w : M}

open View (quant hWk vWk vArrow)
variable {c f e A : M}

/-! The induction axiom over an arbitrary coded formula, not merely
an unfolding for standard numeral inputs. -/
open View (interp)
open Aperture.Graded.PrimitiveDescent.Walk (term)

theorem indImp (e a b : M) :
    interp e (Checker.bin 4 a b) = arr (interp e a) (interp e b) := by
  rw [Checker.bin,View.interpPair (Exec.ltLit (by decide)) (Exec.ltLit (by decide)),
    fstPair,sndPair,View.connective,eqvHit _ _ rfl]

theorem indAll (e a : M) :
    interp e (Checker.bin 7 Z a) = quant Z (interp (enter e Z) a) := by
  rw [Checker.bin,View.interpQuant (leR _),fstPair,sndPair,View.quantify,eqvHit _ _ rfl]

theorem indZeroCode : (lit (term (.num .zero)) : M) = pairN Z (pairN O Z) := by
  change lit (Batch.encode 0 (Batch.encode 1 0)) = _
  rw [litPair,litPair];rfl
theorem indNextCode : (lit (term (.num (.succ (.var 0)))) : M) =
    pairN Z (pairN (lit 2) Z) := by
  change lit (Batch.encode 0 (Batch.encode 2 0)) = _
  rw [litPair,litPair];rfl

theorem interpNext (e a : M) :
    interp (enter e Z) (Checker.substM Z Z (pairN Z (pairN (lit 2) Z)) (Checker.liftM Z O a)) =
      nextOpen (interp (enter e Z) a) := by
  have h := View.nextN (wkScope e) a (variableN Z)
  rw [nextOpen,← changeShift,
    show raising (O:M) O = changeUp (raising Z O) from (View.chUpRaise ..).symm,
    View.chInterp,View.chEnter,View.openInterp (View.normalScope ..) (numFresh Z).snOf.normal]
  exact h

theorem inductionT (ok : Clean g) (he : View.Normal e) (k : View.depth a ⊕ₚ lit 9 ≤ₚ d) :
    Proves nativeB v d D g (indPack v (interp (enter e Z) a)) (indN v)
      (interp e (Checker.inductionFm a)) := by
  rw [Checker.inductionFm,indZeroCode,indNextCode,indImp,indImp,indAll,indAll,indImp,
    View.subN,View.numZero,interpNext,← View.openInterp he (machine.normalNum Z)]
  refine indCoreT ok (interpGood (View.normalEnter e Z) _) ?_
  rw [View.hInterp]
  rw [show (lit 9:M) = S (S (S (S (S (S (S (S (S Z)))))))) from rfl] at k
  simp only [addS,addZ] at k
  exact k

#print axioms interpNext
#print axioms inductionT
end Aperture.PRA.Finite.Expr.Plain

import OriginalSeedRecoder.Transport.OmegaRoots
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Walk (Diagram)
open Exec (ltLit small large)
open Aperture.PRA.Finite.Printer (result readN quadruple)

open Checker (termSub termLift underM liftM substM pushM wfM)
variable {s c a t : M}

variable {i j : M}

theorem termNumber (s i w j : M) : termSub (S s) i w (pairN Z j) = pairN Z j := by
  rw [termSub,fstPair,condZ,condS]

theorem termFixed (h : s ≠ t) (i w j : M) :
    termSub (S s) i w (pairN (S t) j) = pairN (S t) j := by
  have u : S s ≠ S t := fun k => h (by simpa only [predS] using congrArg P k)
  rw [termSub,fstPair,condS,eqvMiss _ _ u]

theorem termSlot (s i w : M) : termSub (S s) i w (pairN (S s) i) = w := by
  rw [termSub,fstPair,sndPair,condS,eqvHit _ _ rfl,eqvHit _ _ rfl]

theorem termSkip (h : j <ₚ i) (s w : M) :
    termSub (S s) i w (pairN (S s) j) = pairN (S s) j := by
  rw [termSub,fstPair,sndPair,condS,eqvHit _ _ rfl,eqvMiss _ _ (ltNe h),
     large (leTrans (leStep _) h)]

theorem termDrop (h : i <ₚ j) (s w : M) :
    termSub (S s) i w (pairN (S s) j) = pairN (S s) (P j) := by
  rw [termSub,fstPair,sndPair,condS,eqvHit _ _ rfl,eqvMiss _ _ (Ne.symm (ltNe h)),
     small h]

theorem termAt (h : j ≠ i) (s w : M) :
    termSub (S s) i w (pairN (S s) j) = pairN (S s) (less i j (P j) j) := by
  rcases leOrLt j i with k|k
  · rw [termSkip ((ltOrEq k).resolve_right h),large k]
  · rw [termDrop k,small k]

theorem nLookup {e : M} (h : Normal e) (s i : M) : machine.normal (G (lookup s i (G e))) := by
  simpa only [tmSet] using nTm h (pairN (S s) i)

theorem forwardNormal {e : M} (h : Normal e) (s j : M) : machine.normal (forward s e j) :=
  aliasNormal _ _ (nLookup h s j)

theorem chForward (u s e j : M) : changeAt u (forward s e j) = forward s (chScope u e) j := by
  simp only [forward,chAlias,chScope,sndPair,←chLookup,onAge,onTerm]

theorem wkForward (s e j : M) : wk (forward s e j) = forward s (wkScope e) j := by
  rw [← chRaise,chForward];rfl

#print axioms termAt
#print axioms forwardNormal
#print axioms chForward
end Aperture.PRA.Finite.View

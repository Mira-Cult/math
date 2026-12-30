import OriginalSeedRecoder.Transport.ReviewTerm
import OriginalSeedRecoder.Transport.ReviewFormula

/-! Lift and substitution on formulas, evaluated over every PRA model.
    The shift of the replacement under a binder is unconditional; the
    update to the de Bruijn index depends on the sort. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (eqv eqvHit eqvMiss eqvE)
def underM (s k t : M) := eqv s t (S k) k

theorem liftBottomM (s k : M) : liftM s k Z = Z := by
  rw [←zeroPair,liftM,readLeaf _ (t:=Z) (Exec.ltLit (show 0 < 3 by decide))]
  simp only [Q.liftF,Q.change,at1,pra_eval]
theorem subBottomM (s k w : M) : substM s k w Z = Z := by
  rw [←zeroPair,substM,readLeaf _ (t:=Z) (Exec.ltLit (show 0 < 3 by decide))]
  simp only [Q.substF,Q.change,at1,pra_eval]

theorem liftAtomM {t : M} (h : t <ₚ lit 3) (e : t ≠ Z) (s k u x y : M) :
    liftM s k (pairN t (pairN u (pairN x y))) =
      pairN t (pairN u (pairN (termLift s k x) (termLift s k y))) := by
  rw [liftM,readLeaf _ h]
  simp only [Q.liftF,Q.change,at1,pra_eval,condNZ e]
theorem subAtomM {t : M} (h : t <ₚ lit 3) (e : t ≠ Z) (s k w u x y : M) :
    substM s k w (pairN t (pairN u (pairN x y))) =
      pairN t (pairN u (pairN (termSub s k w x) (termSub s k w y))) := by
  rw [substM,readLeaf _ h]
  simp only [Q.substF,Q.change,at1,pra_eval,condNZ e]

theorem liftNegM (s k x : M) :
    liftM s k (pairN (lit 3) x) = pairN (lit 3) (liftM s k x) := by
  rw [liftM,readNeg]
  simp only [closeD,Q.liftF,Q.change,at1,pra_eval,eqvE,eqvHit _ _ rfl];rfl
theorem subNegM (s k w x : M) :
    substM s k w (pairN (lit 3) x) = pairN (lit 3) (substM s k w x) := by
  rw [substM,readNeg]
  simp only [closeD,Q.substF,Q.change,at1,pra_eval,eqvE,eqvHit _ _ rfl];rfl

theorem liftPairM {t : M} (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (s k x y : M) :
    liftM s k (pairN t (pairN x y)) = pairN t (pairN (liftM s k x) (liftM s k y)) := by
  rw [liftM,readPair _ lo hi]
  simp only [closeD,Q.liftF,Q.change,at1,pra_eval,eqvE,eqvMiss _ _ (ltNe lo).symm];rfl
theorem subPairM {t : M} (lo : lit 3 <ₚ t) (hi : t <ₚ lit 7) (s k w x y : M) :
    substM s k w (pairN t (pairN x y)) =
      pairN t (pairN (substM s k w x) (substM s k w y)) := by
  rw [substM,readPair _ lo hi]
  simp only [closeD,Q.substF,Q.change,at1,pra_eval,eqvE,eqvMiss _ _ (ltNe lo).symm];rfl

theorem liftQuantM {t : M} (h : lit 7 ≤ₚ t) (s k u x : M) :
    liftM s k (pairN t (pairN u x)) =
      pairN t (pairN u (liftM s (underM s k u) x)) := by
  have n : t ≠ lit 3 := (ltNe (leTrans (Exec.ltLit (show 3 < 7 by decide)) h)).symm
  rw [liftM,readQuant _ h]
  simp only [closeD,shiftD,Q.liftF,Q.change,Q.shiftIndex,at1,pra_eval,eqvE,eqvMiss _ _ n];rfl
theorem subQuantM {t : M} (h : lit 7 ≤ₚ t) (s k w u x : M) :
    substM s k w (pairN t (pairN u x)) =
      pairN t (pairN u (substM s (underM s k u) (termLift u Z w) x)) := by
  have n : t ≠ lit 3 := (ltNe (leTrans (Exec.ltLit (show 3 < 7 by decide)) h)).symm
  rw [substM,readQuant _ h]
  simp only [closeD,shiftD,Q.substF,Q.change,Q.shiftIndex,at1,pra_eval,eqvE,eqvMiss _ _ n];rfl

#print axioms liftQuantM
#print axioms subQuantM
end Aperture.PRA.Finite.Checker

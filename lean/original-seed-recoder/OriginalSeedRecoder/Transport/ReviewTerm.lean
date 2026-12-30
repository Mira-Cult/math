import OriginalSeedRecoder.Transport.ReviewNumbers
import OriginalSeedRecoder.Transport.ReviewContext

/-! Exact numerical variable, zero, successor and binary equations.
    No finiteness premise on variable indices or inherited contexts. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit)

def nWf (c x : M) := numM Q.wfN c x
def nLift (k x : M) := numM Q.liftN k x
def nSub (k w x : M) := numM Q.substN (pairN k w) x
def termLift (s k x : M) :=
  let t := F x
  let i := G x
  cond t (cond s (pairN t (nLift k i)) x)
    (eqv s t (less i k x (pairN t (S i))) x)
def termSub (s k w x : M) :=
  let t := F x
  let i := G x
  cond t (cond s (cond (F w) (pairN t (nSub k (G w) i)) x) x)
    (eqv s t (eqv i k w (less k i (pairN t (P i)) x)) x)

@[pra_eval] theorem termLiftE (s k x : E) (a : Fin 1 → M) :
    eval (Q.liftT s k x) a = termLift (eval s a) (eval k a) (eval x a) := by
  simp only [Q.liftT,eqvE,lessE,pra_eval];rfl
@[pra_eval] theorem termSubE (s k w x : E) (a : Fin 1 → M) :
    eval (Q.substT s k w x) a = termSub (eval s a) (eval k a) (eval w a) (eval x a) := by
  simp only [Q.substT,eqvE,lessE,pra_eval];rfl

theorem sameNZ (x y : M) : sameM x y O ≠ Z ↔ x = y := by
  by_cases h : x = y
  · rw [sameM,eqvHit _ _ h];exact iff_of_true (Equations.nz _) h
  · rw [sameM,eqvMiss _ _ h];exact iff_of_false (fun e => e rfl) h

theorem hasNum (c s i : M) :
    hasM c s (pairN Z i) ≠ Z ↔ nWf c i ≠ Z ∧ Z = s := by
  rw [hasM,fstPair,sndPair,condZ,andNZ,sameNZ];rfl
theorem hasSet (c s t i : M) :
    hasM c s (pairN (S t) i) ≠ Z ↔ (S t <ₚ F c ∧ i <ₚ depth c (S t)) ∧ S t = s := by
  rw [hasM,fstPair,sndPair,condS,andNZ,andNZ,atNZ,atNZ,sameNZ]

theorem wfVar (c i : M) :
    nWf c (pairN Z i) ≠ Z ↔ Z <ₚ F c ∧ i <ₚ depth c Z := by
  rw [nWf,nAtom _ (show Z <ₚ lit 2 from ltLit (show 0 < 2 by decide))]
  simp only [Q.wfN,at1,Q.ltB,lessE,pra_eval,andNZ,atNZ,show (lit 0:M) = Z from rfl]
  exact and_congr Iff.rfl atNZ

theorem wfZero (c d : M) : nWf c (pairN O d) ≠ Z ↔ Z <ₚ F c := by
  rw [nWf,nAtom _ (show O <ₚ lit 2 from ltLit (show 1 < 2 by decide))]
  simp only [Q.wfN,at1,pra_eval,O,atNZ];rfl
theorem wfSucc (c d : M) : nWf c (pairN (lit 2) d) = nWf c d := by
  rw [nWf,nSucc]
  simp only [nClose,Q.wfN,at1,pra_eval,eqvE,eqvHit _ _ rfl];rfl
theorem wfOp {t : M} (h : lit 2 <ₚ t) (c l r : M) :
    nWf c (pairN t (pairN l r)) ≠ Z ↔ nWf c l ≠ Z ∧ nWf c r ≠ Z := by
  rw [nWf,nPair _ h]
  simp only [nClose,Q.wfN,at1,pra_eval,eqvE,eqvMiss _ _ (ltNe h).symm,andNZ];rfl

theorem liftVar (k i : M) :
    nLift k (pairN Z i) = less i k (pairN Z i) (pairN Z (S i)) := by
  rw [nLift,nAtom _ (show Z <ₚ lit 2 from ltLit (show 0 < 2 by decide))]
  simp only [Q.liftN,at1,pra_eval,lessE,show (lit 0:M) = Z from rfl]
theorem liftZero (k d : M) : nLift k (pairN O d) = pairN O d := by
  rw [nLift,nAtom _ (show O <ₚ lit 2 from ltLit (show 1 < 2 by decide))]
  simp only [Q.liftN,at1,pra_eval,O]
theorem liftSucc (k d : M) :
    nLift k (pairN (lit 2) d) = pairN (lit 2) (nLift k d) := by
  rw [nLift,nSucc]
  simp only [nClose,Q.liftN,Q.numericClose,at1,pra_eval,eqvE,eqvHit _ _ rfl];rfl
theorem liftOp {t : M} (h : lit 2 <ₚ t) (k l r : M) :
    nLift k (pairN t (pairN l r)) = pairN t (pairN (nLift k l) (nLift k r)) := by
  rw [nLift,nPair _ h]
  simp only [nClose,Q.liftN,Q.numericClose,at1,pra_eval,eqvE,eqvMiss _ _ (ltNe h).symm];rfl

theorem subVar (k w i : M) :
    nSub k w (pairN Z i) = eqv i k w (less k i (pairN Z (P i)) (pairN Z i)) := by
  rw [nSub,nAtom _ (show Z <ₚ lit 2 from ltLit (show 0 < 2 by decide))]
  simp only [Q.substN,at1,pra_eval,lessE,eqvE,show (lit 0:M) = Z from rfl];rfl
theorem subZeroN (k w d : M) : nSub k w (pairN O d) = pairN O d := by
  rw [nSub,nAtom _ (show O <ₚ lit 2 from ltLit (show 1 < 2 by decide))]
  simp only [Q.substN,at1,pra_eval,O]
theorem subSucc (k w d : M) :
    nSub k w (pairN (lit 2) d) = pairN (lit 2) (nSub k w d) := by
  rw [nSub,nSucc]
  simp only [nClose,Q.substN,Q.numericClose,at1,pra_eval,eqvE,eqvHit _ _ rfl];rfl
theorem subOp {t : M} (h : lit 2 <ₚ t) (k w l r : M) :
    nSub k w (pairN t (pairN l r)) = pairN t (pairN (nSub k w l) (nSub k w r)) := by
  rw [nSub,nPair _ h]
  simp only [nClose,Q.substN,Q.numericClose,at1,pra_eval,eqvE,eqvMiss _ _ (ltNe h).symm];rfl

#print axioms hasNum
#print axioms hasSet
#print axioms wfVar
#print axioms subOp
end Aperture.PRA.Finite.Checker

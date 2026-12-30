import OriginalSeedRecoder.Transport.OmegaSetOpen
import OriginalSeedRecoder.Transport.ReviewSub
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

/-! Two weakenings keep slot zero free for extensional transport.
Substitution at that slot can consume either weakened variable. -/
theorem tmTwice (s i x : M) :
    termSub (S s) i (pairN (S s) (S i)) (termLift (S s) (S i) (termLift (S s) (S i) x)) =
      termLift (S s) i x ∧
    termSub (S s) i (pairN (S s) i) (termLift (S s) (S i) (termLift (S s) (S i) x)) =
      termLift (S s) (S i) x := by
  obtain ⟨t,j,rfl⟩ : ∃ t j, x = pairN t j := ⟨_,_,(pair_decode _).symm⟩
  rcases casesZS t with rfl|⟨t,rfl⟩
  · simp only [termSub,termLift,fstPair,sndPair,condZ,condS,and_self]
  by_cases h : S s = S t
  · have e : t = s := by simpa only [predS] using congrArg P h.symm
    subst t
    by_cases v : i = j
    · subst j
      simp only [termSub,termLift,fstPair,sndPair,condS,eqvHit _ _ rfl,
        large (leR i),small (leR (S i) : i <ₚ S i),and_self]
    rcases leOrLt i j with k|k
    · have m : i <ₚ j := (ltOrEq k).resolve_right v
      have k' : S i ≤ₚ S j := leSucc k
      have p : i <ₚ S (S j) := leTrans k' (leStep _)
      simp only [termSub,termLift,fstPair,sndPair,condS,eqvHit _ _ rfl,
        large m,large k,large k',eqvMiss _ _ (Ne.symm (ltNe p)),small p,predS,and_self]
    · have m : j <ₚ S i := leTrans k (leStep _)
      simp only [termSub,termLift,fstPair,sndPair,condS,eqvHit _ _ rfl,
        small m,small k,eqvMiss _ _ (ltNe k),large (leTrans (leStep _) k),and_self]
  · simp only [termSub,termLift,fstPair,sndPair,condS,eqvMiss _ _ h,and_self]

theorem underSucc (s i t : M) : underM s (S i) t = S (underM s i t) := by
  by_cases h : s = t
  · simp only [underM,eqvHit _ _ h]
  · simp only [underM,eqvMiss _ _ h]

theorem liftSlot (t s i : M) :
    termLift t Z (pairN (S s) i) = pairN (S s) (underM (S s) i t) := by
  rw [termLift,fstPair,sndPair,condS,underM]
  by_cases h : t = S s
  · rw [eqvHit _ _ h,eqvHit _ _ h.symm,large (leZ _)]
  · rw [eqvMiss _ _ h,eqvMiss _ _ (Ne.symm h)]


def twiceN (a s i : M) :=
  let t := liftM (S s) (S i) (liftM (S s) (S i) a)
  BoolCode.both (BoolCode.test (substM (S s) i (pairN (S s) (S i)) t) (liftM (S s) i a))
    (BoolCode.test (substM (S s) i (pairN (S s) i) t) (liftM (S s) (S i) a))

theorem twice (a s i : M) :
    substM (S s) i (pairN (S s) (S i)) (liftM (S s) (S i) (liftM (S s) (S i) a)) =
       liftM (S s) i a ∧
    substM (S s) i (pairN (S s) i) (liftM (S s) (S i) (liftM (S s) (S i) a)) =
       liftM (S s) (S i) a := by
  have q := byChange
    (fun a k =>
      substM (S (F k)) (G k) (pairN (S (F k)) (S (G k)))
        (liftM (S (F k)) (S (G k)) (liftM (S (F k)) (S (G k)) a)) = liftM (S (F k)) (G k) a ∧
      substM (S (F k)) (G k) (pairN (S (F k)) (G k))
        (liftM (S (F k)) (S (G k)) (liftM (S (F k)) (S (G k)) a)) = liftM (S (F k)) (S (G k)) a)
    ⟨twiceN (F sym) (F (G sym)) (G (G sym)),by
      intro u;simp only [twiceN,omega_quote,BoolCode.both_iff,BoolCode.test_iff]⟩
    (fun t k => pairN (F k) (underM (S (F k)) (G k) t))
    ⟨pairN (F (G sym)) (underM (S (F (G sym))) (G (G sym)) (F (G (F sym)))),
      by intro u;simp only [omega_quote]⟩
    (by intro d k;simp only [liftBot,Checker.subFalseM,and_self])
    (by intro t u x y k p r
        simp only [Checker.liftAtomM p r,Checker.subAtomM p r,(tmTwice ..).1,(tmTwice ..).2,and_self])
    (by intro d k h;simp only [Checker.liftNegM,Checker.subNegM,h.1,h.2,and_self])
    (by intro t x y k lo hi h j
        simp only [Checker.liftPairM lo hi,Checker.subPairM lo hi,h.1,h.2,j.1,j.2,and_self])
    (by intro t u x k m ih
        simp only [fstPair,sndPair] at ih
        simp only [Checker.liftQuantM m,Checker.subQuantM m,liftSlot,underSucc,ih.1,ih.2,and_self])
    a (pairN s i)
  simpa only [fstPair,sndPair] using q

theorem insertTwice0 (e x y : M) (w : wfM (pushM c (S s)) a ≠ Z) :
    interp (push (push e (S s) x) (S s) y)
      (substM (S s) Z (pairN (S s) O) (liftM (S s) O (liftM (S s) O a))) =
      ageShift Z (interp (push e (S s) x) a) := by
  rw [show (O:M) = S Z from rfl,(twice a s Z).1,liftPush s _ _ w]

theorem insertTwice1 (e x y : M) (w : wfM (pushM c (S s)) a ≠ Z) :
    interp (push (push e (S s) x) (S s) y)
      (substM (S s) Z (pairN (S s) Z) (liftM (S s) O (liftM (S s) O a))) =
      ageShift O (interp (push e (S s) y) a) := by
  rw [show (O:M) = S Z from rfl,(twice a s Z).2]
  simpa only [insXCons,insXNil,preXCons,preXNil,widthCons,widthNil,countHere,countNil] using
    slopeAll s (consN (pairN s y) Z) x e w

#print axioms insertTwice0
#print axioms insertTwice1

#print axioms tmTwice
#print axioms liftSlot
end Aperture.PRA.Finite.View

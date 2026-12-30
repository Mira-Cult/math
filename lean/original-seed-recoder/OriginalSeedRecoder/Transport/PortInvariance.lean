import OriginalSeedRecoder.Transport.PortCursor

/-! Transport is insensitive to two fresh same-sort binders inserted above its substitution site. The proof uses quantifier-free induction and the actual two-output traversal, not normalization or reflection. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Checker (underM liftAtomM liftNegM liftPairM liftQuantM bin)
open Cursor
open Exec (ltLit)

theorem congrLift (v s a i n f r l u : M) :
    congrN v s (Checker.liftM (S s) (S i) a) i n f r l u =
    congrN v s a i n f r l u := by
  refine splitting ?_ v s a i n f r l u
  intro v s a i n f r l u ih
  unfold same
  obtain ⟨t,d,rfl⟩ : ∃ t d, a = pairN t d := ⟨_,_,(pair_decode _).symm⟩
  rcases fmCases t with h|h|⟨h,k⟩|⟨h,k⟩
  · obtain ⟨t',x,y,rfl⟩ : ∃ t' x y, d = pairN t' (pairN x y) :=
      ⟨F d,F (G d),G (G d),by rw [pair_decode,pair_decode]⟩
    rcases Cursor.tri h with e|e|e
    · subst t
      rw [Checker.liftM,readLeaf _ (ltLit (show 0 < 3 by decide))]
      simp only [DescentReview.Q.liftF,DescentReview.Q.change,at1,pra_eval,lit,condZ]
    · subst t
      rw [liftAtomM h (Equations.nz _)]
      simp only [toBin,congrEq,chosenLift]
    · subst t
      rw [liftAtomM h (Equations.nz _)]
      simp only [toBin,congrMem,chosenLift,applyLift]
  · subst t
    have z := ih .neg (by rw [request,sndPair,put,fstPair];exact Checker.smaller (leR _))
    simp only [request,sndPair,unpackPut,same] at z
    rw [liftNegM,congrNeg,congrNeg,delayLift,z]
  · obtain ⟨x,y,rfl⟩ : ∃ x y, d = pairN x y := ⟨_,_,(pair_decode _).symm⟩
    have z := Checker.smaller (d:=pairN x y) (leTrans (leStep _) h)
    have left := leTrans (leSucc (fieldL (pairN x y))) z
    have right := leTrans (leSucc (fieldR (pairN x y))) z
    rw [fstPair] at left
    rw [sndPair] at right
    rw [liftPairM h k]
    rcases triples h k with rfl|rfl|rfl
    · have p := ih .impL (by simp only [request,put,fstPair,sndPair];exact left)
      have q := ih .impR (by simp only [request,put,fstPair,sndPair];exact right)
      simp only [request,fstPair,sndPair,unpackPut,same] at p q
      simp only [toBin,congrImp,delayLift,p,q]
    · have p := ih .andL (by simp only [request,put,fstPair,sndPair];exact left)
      have q := ih .second (by simp only [request,put,fstPair,sndPair];exact right)
      simp only [request,fstPair,sndPair,unpackPut,same] at p q
      simp only [toBin,congrAnd,delayLift,p,q]
    · have p := ih .orL (by simp only [request,put,fstPair,sndPair];exact left)
      have q := ih .second (by simp only [request,put,fstPair,sndPair];exact right)
      simp only [request,fstPair,sndPair,unpackPut,same] at p q
      simp only [toBin,congrOr,delayLift,p,q]
  · obtain ⟨x,y,rfl⟩ : ∃ x y, d = pairN x y := ⟨_,_,(pair_decode _).symm⟩
    have z := Checker.smaller (d:=pairN x y) (leTrans (leStep _) h)
    have right := leTrans (leSucc (fieldR (pairN x y))) z
    rw [sndPair] at right
    rw [liftQuantM k,nextUnder]
    rcases ltOrEq k with e|e
    · have q := ih .ex (by simp only [request,put,fstPair,sndPair];exact right)
      have b : lit 8 ≤ₚ t := e
      simp only [request,fstPair,sndPair,unpackPut,same] at q
      simp only [congrEx' _ _ _ _ _ _ _ _ b,delayLift,q]
    · subst t
      have q := ih .all (by simp only [request,put,fstPair,sndPair];exact right)
      simp only [request,fstPair,sndPair,unpackPut,same] at q
      simp only [toBin,congrAll,delayLift,q]

theorem substLift (v s a n l h i : M) :
    substN v (S s) (Checker.liftM (S s) O a) n l h i = substN v (S s) a n l h i := by
  rw [substN,substN,condS,condS,predS,O,delayLift,congrLift]

#print axioms congrLift
#print axioms substLift
end Aperture.PRA.Finite.Expr.Plain

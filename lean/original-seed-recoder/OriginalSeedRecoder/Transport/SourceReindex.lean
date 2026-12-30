import OriginalSeedRecoder.Transport.SourceOutline

/-! Formula changes preserve the complete outline, not just the height.
    Thus a continuation obtained from a re-indexed child proof is the
    same numerical stability program that the caller expects. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Checker (underM substM termLift nLift numM)

def sameShape (x e : M) :=
  let s := F e
  let k := F (G e)
  let w := G (G e)
  descN (Checker.liftM s k x) = descN x ∧ descN (substM s k w x) = descN x

def underShape (t e : M) :=
  pairN (F e) (pairN (underM (F e) (F (G e)) t) (termLift t Z (G (G e))))

def shapeStep : Num (M:=M) fun u => underShape (F (G (F u))) (G u) :=
  ⟨underShape (F (G (F sym))) (G sym),by
    intro u
    simp only [underShape,underM,termLift,nLift,numM,result,sym,omega_quote]⟩

def shapeCheck : Test (M:=M) fun u => sameShape (F u) (G u) := by
  apply Test.and
  · apply Test.eq
    · exact ⟨descN (Checker.liftM (F (G sym)) (F (G (G sym))) (F sym)),by
        intro u;simp only [Checker.liftM,readN,result,sym,omega_quote]⟩
    · exact ⟨descN (F sym),by intro u;simp only [sym,omega_quote]⟩
  · apply Test.eq
    · exact ⟨descN (substM (F (G sym)) (F (G (G sym))) (G (G (G sym))) (F sym)),by
        intro u;simp only [substM,readN,result,sym,omega_quote]⟩
    · exact ⟨descN (F sym),by intro u;simp only [sym,omega_quote]⟩

theorem alwaysSameShape (x e : M) : sameShape x e := by
  refine Checker.byForm _ shapeCheck underShape shapeStep ?_ ?_ ?_ ?_ x e
  · intro t d a h
    dsimp only [sameShape]
    by_cases z : t = Z
    · subst t
      have l : Checker.liftM (F a) (F (G a)) (pairN Z d) = pairN Z d := by
        rw [Checker.liftM,readLeaf _ h]
        simp only [DescentReview.Q.liftF,DescentReview.Q.change,at1,pra_eval,condZ]
      have b : substM (F a) (F (G a)) (G (G a)) (pairN Z d) = pairN Z d := by
        rw [substM,readLeaf _ h]
        simp only [DescentReview.Q.substF,DescentReview.Q.change,at1,pra_eval,condZ]
      rw [l,b]
      exact ⟨rfl,rfl⟩
    · obtain ⟨r,hb,j,rfl⟩ : ∃ r b j, d = pairN r (pairN b j) :=
        ⟨F d,F (G d),G (G d),by rw [pair_decode,pair_decode]⟩
      rw [Checker.liftAtomM h z,Checker.subAtomM h z,descLeaf h,descLeaf h,descLeaf h]
      simp only [fstPair,and_self]
  · intro d a ih
    dsimp only [sameShape] at ih ⊢
    rw [Checker.liftNegM,Checker.subNegM,descNeg,descNeg,descNeg,ih.1,ih.2]
    exact ⟨rfl,rfl⟩
  · intro t d a h k hx hy
    obtain ⟨p,q,rfl⟩ : ∃ p q, d = pairN p q := ⟨_,_,(pair_decode d).symm⟩
    simp only [sameShape,fstPair,sndPair] at hx hy
    simp only [sameShape,Checker.liftPairM h k,Checker.subPairM h k,
      descPair h k,fstPair,sndPair,hx.1,hx.2,hy.1,hy.2,and_self]
  · intro t d a h ih
    obtain ⟨s,p,rfl⟩ : ∃ s p, d = pairN s p := ⟨_,_,(pair_decode d).symm⟩
    simp only [sameShape,underShape,fstPair,sndPair] at ih
    simp only [sameShape,Checker.liftQuantM h,Checker.subQuantM h,
      descQuant h,fstPair,sndPair,ih.1,ih.2,and_self]

theorem descLift (s k x : M) : descN (Checker.liftM s k x) = descN x := by
  simpa only [fstPair,sndPair] using (alwaysSameShape x (pairN s (pairN k Z))).1

theorem descSub (s k w x : M) : descN (substM s k w x) = descN x := by
  simpa only [fstPair,sndPair] using (alwaysSameShape x (pairN s (pairN k w))).2

#print axioms descLift
#print axioms descSub
end Aperture.PRA.Finite.Expr.Plain

import OriginalSeedRecoder.Transport.PortInvariance
import OriginalSeedRecoder.Transport.ReviewCanonForm
import OriginalSeedRecoder.Transport.ReviewLift

/-! Set weakening preserves the canonical stock encoding in every model. No standardness of the tag or payload is assumed. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Checker (normF normT termLift underM liftAtomM liftNegM liftPairM liftQuantM
  normTermM formShape FormData formTag)
open Exec (ltLit)
namespace Cursor

def isCan {f : M → M} (a : Num f) : Test fun x => normF (f x) = f x := by
  refine Test.eq ⟨DescentReview.Q.normalized a.code,?_⟩ a
  intro x
  rw [at1,Checker.formE];exact congrArg normF (a.eval x)

def shift (t p : M) := pairN (F p) (underM (S (F p)) (G p) t)
def sealedF (x p : M) := normF x = x →
  normF (Checker.liftM (S (F p)) (G p) x) = Checker.liftM (S (F p)) (G p) x

def sealedTest : Test (M:=M) fun u => sealedF (F u) (G u) := by
  exact Test.imp (isCan Num.arg.fst)
    (isCan ⟨Checker.liftM (S (F (G sym))) (G (G sym)) (F sym),
      by intro u;simp only [Checker.liftM,readN,result,sym,omega_quote]⟩)

theorem liftRaw (s i : M) {x : M} (h : normT x = x) :
    normT (termLift (S s) i x) = termLift (S s) i x := by
  rcases termRise s i x with e|⟨_,_,e⟩
  · rw [e];exact h
  · rw [e,normTermM,condS]

theorem liftAll (a p : M) : sealedF a p := by
  refine Checker.byForm _ sealedTest shift
    (Num.arg.snd.fst.pairCode (Checker.underTerm Num.arg.snd.fst.succ Num.arg.snd.snd
      Num.arg.fst.snd.fst)) ?_ ?_ ?_ ?_ a p
  · intro t d z ht c
    rcases Cursor.tri ht with e|e|e
    · subst t
      rw [show (lit 0 : M) = Z from rfl,Checker.liftFalseM];exact c
    all_goals
      subst t
      obtain ⟨u,x,y,rfl⟩ : ∃ u x y, d = pairN u (pairN x y) :=
        ⟨F d,F (G d),G (G d),by rw [pair_decode,pair_decode]⟩
      rw [liftAtomM ht (Equations.nz _)]
      simp only [formShape (show 1 ≤ 8 by decide),formShape (show 2 ≤ 8 by decide),
        FormData,fstPair,sndPair,pairEq,true_and] at c ⊢
      exact ⟨liftRaw _ _ c.1,liftRaw _ _ c.2⟩
  · intro d z ih c
    rw [liftNegM]
    simp only [formShape (show 3 ≤ 8 by decide),FormData,pairEq,true_and] at c ⊢
    exact ih c
  · intro t d z h k l r c
    obtain ⟨x,y,rfl⟩ : ∃ x y, d = pairN x y := ⟨_,_,(pair_decode _).symm⟩
    rw [fstPair] at l;rw [sndPair] at r
    rw [liftPairM h k]
    rcases triples h k with rfl|rfl|rfl
    all_goals
      simp only [formShape (show 4 ≤ 8 by decide),formShape (show 5 ≤ 8 by decide),
        formShape (show 6 ≤ 8 by decide),FormData,pairEq,fstPair,sndPair,true_and] at c ⊢
      exact ⟨l c.1,r c.2⟩
  · intro t d z h ih c
    obtain ⟨x,y,rfl⟩ : ∃ x y, d = pairN x y := ⟨_,_,(pair_decode _).symm⟩
    have b : t ≤ₚ lit 8 := by
      obtain ⟨i,w,rfl⟩ := formTag _ _ c
      exact leLiteral w
    rw [liftQuantM h]
    simp only [sealedF,shift,fstPair,sndPair] at ih
    have k : t = lit 7 ∨ t = lit 8 := by
      rcases ltOrEq h with h|h
      · rcases ltOrEq b with b|b
        · exact (ltNe (show t <ₚ t from leTrans b h) rfl).elim
        · exact .inr b
      · exact .inl h.symm
    rcases k with rfl|rfl
    all_goals
      simp only [formShape (show 7 ≤ 8 by decide),formShape (show 8 ≤ 8 by decide),
        FormData,pairEq,fstPair,sndPair,true_and] at c ⊢
      exact ih c

end Cursor

theorem normLiftSet (s i : M) {x : M} (h : normF x = x) :
    normF (Checker.liftM (S s) i x) = Checker.liftM (S s) i x := by
  simpa only [fstPair,sndPair] using Cursor.liftAll x (pairN s i) h

theorem data24 {d : M} (h : Checker.dataN 24 d = d) : normF (G d) = G d := by
  have w := congrArg G h
  rw [Checker.dataN,sndPair] at w;exact w

#print axioms normLiftSet
end Aperture.PRA.Finite.Expr.Plain

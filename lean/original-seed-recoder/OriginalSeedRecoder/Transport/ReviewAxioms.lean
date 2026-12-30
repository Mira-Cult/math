import OriginalSeedRecoder.Transport.ReviewGrammar
import OriginalSeedRecoder.Transport.ReviewValues
import OriginalSeedRecoder.Arithmetic.PRAStart

/-! Closed literal formulas and the finite PA-axiom menu, in every model.
    An invalid PA selector is ruled out by the grammar, not the menu. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

@[pra_eval] theorem nLitE (n : Z3Source.NumTm) (e : Fin 1 → M) :
    eval (Q.nLit n) e = lit (num n) := by
  induction n <;> simp_all only [Q.nLit,num,pairE,constE,litPair]

@[pra_eval] theorem tLitE (t : Z3Source.Tm) (e : Fin 1 → M) :
    eval (Q.tLit t) e = lit (term t) := by
  cases t <;> simp only [Q.tLit,term,pairE,constE,nLitE,litPair]

@[pra_eval] theorem fLitE (f : Z3Source.Fm) (e : Fin 1 → M) :
    eval (Q.fLit f) e = lit (form f) := by
  induction f <;> simp_all only [Q.fLit,form,pairE,constE,tLitE,litPair]
  exact zeroPair.symm

def choiceA (x : M) := at1 (Q.paFm arg) x
theorem selE (z : E) (v : Fin 1 → M) :
    eval (Q.paFm z) v = choiceA (eval z v) := by
  have gen (n : Nat) :
      eval (Walk.menu z (fun i => Q.fLit (Read.getAx i).formula) n) v =
      at1 (Walk.menu arg (fun i => Q.fLit (Read.getAx i).formula) n) (eval z v) := by
    induction n with
    | zero => unfold at1;rw [Walk.menu,Walk.menu,fLitE,fLitE]
    | succ n ih =>
      unfold at1 at *
      rw [Walk.menu,Walk.menu,Exec.eqvE,Exec.eqvE,fLitE,fLitE,argN,constE,constE,ih]
      rfl
  exact gen 5

theorem choices (d : M) (h : dataN 29 d = d) :
    ∃ i : Nat, i ≤ 5 ∧ d = lit i ∧ choiceA d = lit (form (Read.getAx i).formula) := by
  change Exec.less d (lit 5) d (lit 5) = d at h
  have k : d ≤ₚ lit 5 := by
    rcases Exec.leOrLt d (lit 5) with a|a
    · exact a
    · rw [Exec.large (leTrans (leStep _) a)] at h;rw [←h];exact leR _
  obtain ⟨i,a,e⟩ := bounded k
  refine ⟨i,a,e,?_⟩
  unfold choiceA Q.paFm
  rw [menuAt _ _ _ (show at1 arg d = lit i by rw [at1,argN];exact e) a]
  exact fLitE ..

#print axioms fLitE
#print axioms choices
end Aperture.PRA.Finite.Checker

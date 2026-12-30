import OriginalSeedRecoder.Transport.ReviewAxioms
import PrimitiveDescent.Internal.PRDescentReviewRawCore
import OriginalSeedRecoder.Arithmetic.PRAStart

/-! Standard numerals commute with every fixed primitive-recursive description. This is used only to transport re-encoding of the few fixed fragments of the contradiction adapter. -/
namespace Aperture.PRA.Finite.Checker.Adapter
open Aperture.Bridge Aperture.Code Aperture.Graded.PrimitiveDescent
open DescentReview Printer
variable {M : Type} [Ops M] [Model M]

omit [Model M] in
theorem mapCons {n : Nat} (x : Nat) (u : Fin n → Nat) :
    (fun i => (lit (cons x u i) : M)) = push (lit x) (fun i => lit (u i)) := by
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

theorem mapLiteral {n : Nat} (f : PR n) (u : Fin n → Nat) :
    eval f (fun i => (lit (u i) : M)) = lit (f.eval u) := by
  induction f with
  | zero => rw [Equations.zero]; rfl
  | succ =>
    change _ = S (lit (u 0))
    unfold S at1
    congr 1
    funext i
    exact Fin.cases rfl (fun j => Fin.elim0 j) i
  | proj i => rw [Equations.proj]; rfl
  | comp f g ih ig =>
    rw [Equations.comp]
    simp only [ig]
    exact ih _
  | @recN n b r ib ir =>
    have eta : u = cons (u 0) (fun i => u i.succ) := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    rw [eta]
    generalize u 0 = x
    let ys := fun i : Fin n => u i.succ
    change eval (.recN b r) (fun i => lit (cons x ys i)) = lit ((PR.recN b r).eval (cons x ys))
    induction x with
    | zero =>
      rw [mapCons,show (lit 0:M) = Z from rfl,Equations.recZ]
      exact ib ys
    | succ x ih =>
      rw [mapCons, show (lit (x+1):M) = S (lit x) from rfl,Equations.recS]
      rw [mapCons] at ih
      rw [ih,←mapCons,←mapCons,ir]
      rfl

theorem unaryLiteral (f : E) (x : Nat) :
    at1 f (lit x : M) = lit (unary f x) := by
  change eval f (push (lit x) Fin.elim0) = lit (f.eval (cons x Fin.elim0))
  rw [← mapLiteral f (cons x Fin.elim0)]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem fixedShape (p : Z3Source.Pf) : recognized (lit (Walk.proof p) : M) := by
  rw [recognized,unaryLiteral,Q.normProof_ok _ _ (Nat.lt_succ_self _),Read.pf_ok _ _ (Nat.lt_succ_self _)]

theorem fixedForm (f : Z3Source.Fm) : normF (lit (Walk.form f) : M) = lit (Walk.form f) := by
  rw [normF,unaryLiteral,Q.normForm_ok _ _ (Nat.lt_succ_self _),Read.form_ok _ _ (Nat.lt_succ_self _)]

theorem sideLitE (l : List Z3Source.Fm) (e : Fin 1 → M) :
    eval (Q.sideLit l) e = lit (Q.side l) := by
  induction l with
  | nil => rw [show Q.sideLit [] = constant 0 from rfl,constE];rfl
  | cons a l ih =>
    rw [show Q.sideLit (a::l) = consCode (Q.fLit a) (Q.sideLit l) from rfl,Q.sideCons]
    simp only [pra_eval,ih,lit,litPair]
    rfl

theorem seqLitE (s : Z3Source.Seq) (e : Fin 1 → M) :
    eval (Q.seqLit s) e = lit (Walk.sequent s) := by
  rw [Q.seqLit,pairE,sideLitE,sideLitE,Walk.sequent,litPair];rfl

theorem litNode (r : Nat) (d a b : E) (e : Fin 1 → M) :
    eval (Q.lit r d a b) e = nodeN (lit r) (eval d e) (eval a e) (eval b e) := by
  rw [Q.lit,pairE,constE,pairE,pairE];rfl

theorem pLitE (p : Z3Source.Pf) (e : Fin 1 → M) :
    eval (Q.pLit p) e = lit (Walk.proof p) := by
  induction p <;> simp_all only [Q.pLit,Walk.proof,Walk.node,Q.lit,Q.fail,
    pairE,constE,fLitE,tLitE,seqLitE,litPair]

#print axioms fixedShape
#print axioms pLitE
end Aperture.PRA.Finite.Checker.Adapter

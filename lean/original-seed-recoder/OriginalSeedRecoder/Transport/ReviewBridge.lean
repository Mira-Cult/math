import PrimitiveDescent.Internal.PRDescentReviewChecker
import OriginalSeedRecoder.Transport.PrinterSeed
import OriginalSeedRecoder.Arithmetic.PRARows

/-! Input equations for the literal numerical checker in arbitrary PRA models.
    The Nat instance identifies this symbol with the original stock relation. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview
def initEnv (k : M) := pairN k (PRA.run Q.zeros k Z)
def infer (c p : M) := visit Q.machine p c
def recognized (p : M) := at1 Q.normProof p = p

theorem nat_eq (x : Nat) : at1 Q.uniform x = O ↔
    ∃ g p, Walk.input g p = x ∧ Z3Source.infer (Z3Source.Ctx.empty (g+2)) p = some ⟨[],[]⟩ :=
  Q.uniform_char x

theorem zeroPair : pairN (Z:M) Z = Z := by rw [pairN,addZ,addZ,triZ]

@[pra_eval] theorem envAt (k : E) (v : Fin 1 → M) :
    eval (Q.emptyCtx k) v = initEnv (eval k v) := by
  simp only [Q.emptyCtx,pra_eval,initEnv];rfl

@[pra_eval] theorem inferAt (c p : E) (v : Fin 1 → M) :
    eval (Q.inferAt c p) v = infer (eval c v) (eval p v) := by
  simp only [Q.inferAt,pra_eval,infer,visit]

theorem emptyGoal (v : Fin 1 → M) :
    eval (inc (Q.seqLit ⟨[],[]⟩)) v = O := by
  change eval (inc (pair (constant 0) (constant 0))) v = O
  rw [incE,pairE,constE]
  exact congrArg S zeroPair

theorem eqAccept (x y : E) (v : Fin 1 → M) :
    eval (eqIf x y (constant 1) Q.fail) v = O ↔ eval x v = eval y v := by
  by_cases h : eval x v = eval y v
  · rw [eqIfSame _ _ _ _ _ h,constE];exact iff_of_true rfl h
  · rw [eqIfDiff _ _ _ _ _ h,Q.fail,constE];exact iff_of_false (fun a => Equations.nz _ a.symm) h

theorem checkAt (k p : E) (v : Fin 1 → M) :
    eval (Q.checkAt k p) v = O ↔
      recognized (eval p v) ∧ infer (initEnv (eval k v)) (eval p v) = O := by
  by_cases h : recognized (eval p v)
  · rw [Q.checkAt,eqIfSame,envAtIf,and_iff_right h]
    exact (viaN _ _ _).trans h
  · rw [Q.checkAt,eqIfDiff,Q.fail,constE,iff_false_intro h,false_and]
    · exact iff_false_intro (fun e => Equations.nz _ e.symm)
    · rw [viaN];exact h
  where
    envAtIf : eval (Q.inferAt (Q.emptyCtx k) p) v = infer (initEnv (eval k v)) (eval p v) := by
      rw [inferAt,envAt]

theorem accepts (g p : E) (v : Fin 1 → M) :
    eval (Q.accepts g p ⟨[],[]⟩) v = O ↔
      recognized (eval p v) ∧ infer (initEnv (S (S (eval g v)))) (eval p v) = O := by
  rw [Q.accepts,eqAccept,emptyGoal,Q.check,checkAt,incE,incE]

theorem uniform (x : M) : at1 Q.uniform x = O ↔
    recognized (G x) ∧ infer (initEnv (S (S (F x)))) (G x) = O := by
  rw [at1,Q.uniform,Q.uniformFor,accepts]
  simp only [pra_eval]

#print axioms nat_eq
#print axioms uniform
end Aperture.PRA.Finite.Checker

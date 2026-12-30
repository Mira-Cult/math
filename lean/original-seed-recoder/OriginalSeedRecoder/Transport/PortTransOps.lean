import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PortArms
import OriginalSeedRecoder.Transport.ReviewChange

/-! The concrete parameters and signs of the congruence machine. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk

def chosenN (s i t : M) := cond (F t) Z (eqv s (F t) (eqv i (G t) O Z) Z)
def atWN (v t : M) :=
  let m := memberWN t (hitWN v t) blankN
  bothWN m m
def endN (s : M) := bindN (feedN (feedN (varN Z)
  (bindN (feedN (dirN s O (varN (lit 3))) (feedN (dirN s O (varN (lit 4))) (varN Z)))))
  (bindN (feedN (dirN s Z (varN (lit 4))) (feedN (dirN s Z (varN (lit 3))) (varN Z)))))
def transN (s x y : M) :=
  let b := cond s (feedN (varN (lit 2)) (varN Z)) (replayN (varN O))
  let c := cond s (feedN (varN (lit 2)) (varN O)) (replayN (varN O))
  feedN (bindN (feedN (bindN (bindN (feedN (bindN (feedN (bindN (endN s)) c)) b))) y)) x
def inputUN (t l h : M) :=
  cond t (feedN (useN h l) (useN h (S l))) (replayN (useN h l))
def outUN (t : M) := cond t (feedN (varN (lit 2)) (varN O)) (replayN (varN O))

variable (s i t v x y : E) (u : Fin 1 → M)
@[pra_eval] theorem evChosen :
    eval (Walk.chosen s i t) u = chosenN (eval s u) (eval i u) (eval t u) := by
  simp only [Walk.chosen,chosenN,pra_eval,Exec.eqvE] <;> rfl
@[pra_eval] theorem evATW :
    eval (Walk.atWire v t) u = atWN (eval v u) (eval t u) := by
  simp only [Walk.atWire,atWN,pra_eval] <;> rfl
@[pra_eval] theorem evEnd :
    eval (Walk.endP s) u = endN (eval s u) := by
  simp only [Walk.endP,endN,pra_eval] <;> rfl
@[pra_eval] theorem evTrans :
    eval (Walk.transP s x y) u = transN (eval s u) (eval x u) (eval y u) := by
  simp only [Walk.transP,transN,pra_eval] <;> rfl
@[pra_eval] theorem evInputU :
    eval (Walk.inputU t x y) u = inputUN (eval t u) (eval x u) (eval y u) := by
  simp only [Walk.inputU,inputUN,pra_eval] <;> rfl
@[pra_eval] theorem evOutputU :
    eval (Walk.outU t) u = outUN (eval t u) := by
  simp only [Walk.outU,outUN,pra_eval] <;> rfl
@[pra_eval] theorem evIncAt :
    eval (Walk.incAt s t i) u = Checker.underM (eval s u) (eval i u) (eval t u) := by
  simp only [Walk.incAt,Checker.underM,Exec.eqvE,pra_eval] <;> rfl

declare_model_quote qchosenN for chosenN [s, i, t] at a
declare_model_quote qatWN for atWN [v, t] at a
declare_model_quote qendN for endN [s] at a
declare_model_quote qtransN for transN [s, x, y] at a
declare_model_quote qinputUN for inputUN [t, l, h] at a
declare_model_quote qoutUN for outUN [t] at a
end Aperture.PRA.Finite.Expr.Plain

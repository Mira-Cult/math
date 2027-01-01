import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseRecParts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PRRepresentation PALogic.PRRepresentation.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

def recGraph {n:Nat}(base:PR n)(step:PR (n+2))
    (B:∀ ts out,GraphPlan base ts out)(T:∀ ts out,GraphPlan step ts out)
    (ts:Fin (n+1)→Term)(out:Term):GraphPlan (.recN base step) ts out := by
  let X:RecCtx n:=⟨ts,out⟩
  let init:=initPlan X base (B X.rest (X.v 3))
  let move:=movePlan X step (T X.stepArgs (X.v 4))
  let last:=lastPlan X
  let body:=andPlan init (andPlan move last)
  let g:=mismatchPR (.recN base step) ts out
  let inner:=exPlan (x:=X.lo+1) g body
  let outer:=exPlan (x:=X.lo+0) g inner
  have stable (j:Nat)(M:Type) [Ops M] [Model M] (e v:M) (h:at1 g e=O):
      at1 g (put (X.lo+j) v e)=O:=mismatchFresh _ _ _ _ _ _ (X.freshArg j) (X.freshOut j) h
  have good:body.Correct:=andCorrect (initCorrect _ _ _) (andCorrect (moveCorrect _ _ _) (lastCorrect _))
  have bad (M:Type) [Ops M] [Model M] (e:M)(h:at1 g e=O):Bad body e:=by
    have ne:eval (.recN base step) (fun i=>val (ts i) e)≠val out e:=(mismatchExact _ _ _ _).mp h
    have eq:(fun i=>val (ts i) e)=push (val X.N e) (fun i=>val (X.rest i) e):=by
      funext i;exact Fin.cases rfl (fun _=>rfl) i
    rw [eq] at ne
    have cases:=recMismatch base step X.rest (X.v 0) (X.v 1) X.N X.out e ne
    apply (andBad _ _ _).mpr
    rcases cases with initBad|moveBad'|lastBad
    · exact Or.inl initBad
    · exact Or.inr ((andBad _ _ _).mpr (.inl (moveBad _ _ _ _ moveBad')))
    · exact Or.inr ((andBad _ _ _).mpr (.inr lastBad))
  have innerGood:inner.Correct:=exCorrect _ _ good (fun M _ _ e v h=>bad M _ (stable 1 M e v h))
  have outerGood:outer.Correct:=exCorrect _ _ innerGood (fun M _ _ e v h=>stable 0 M e v h)
  exact ⟨outer,outerGood,fun M _ _ e h=>(mismatchExact _ _ _ _).mpr h⟩

/-- Structural effective compiler. It does not decide any quantified
formula or search for a PA proof; it compiles the actual fixed PR syntax
into a finite family of PR falsity guards and counterexample selectors. -/
def compileFalse : {k:Nat}→(p:PR k)→(ts:Fin k→Term)→(out:Term)→GraphPlan p ts out
  | _,.zero,ts,out=>zeroGraph ts out
  | _,.succ,ts,out=>succGraph ts out
  | _,.proj j,ts,out=>projGraph j ts out
  | _,.comp f args,ts,out=>compGraph f args (compileFalse f) (fun i=>compileFalse (args i)) ts out
  | _,.recN b s,ts,out=>recGraph b s (compileFalse b) (compileFalse s) ts out
theorem compiledFalse {k:Nat}(p:PR k)(ts:Fin k→Term)(out:Term)(e:M)
    (h:eval p (fun i=>val (ts i) e)≠val out e):
    Bad (compileFalse p ts out).plan e:=(compileFalse p ts out).wrong M e h
theorem compiledCorrect {k:Nat}(p:PR k)(ts:Fin k→Term)(out:Term):
    (compileFalse p ts out).plan.Correct:=(compileFalse p ts out).correct
#print axioms compileFalse
#print axioms compiledFalse
#print axioms compiledCorrect
end PALogic.Spec.PA.Signed.FalsePlan

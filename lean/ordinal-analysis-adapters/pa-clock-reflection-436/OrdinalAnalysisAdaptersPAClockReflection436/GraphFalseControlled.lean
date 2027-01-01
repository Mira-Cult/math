import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseCompiler
import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseTermBound
import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseMarker
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

def formWeight : Form→Nat
  | .eq t u | .lt t u => max (termWeight t) (termWeight u)
  | .neg p | .all _ p => formWeight p
  | .imp p q => max (formWeight p) (formWeight q)

def Controlled : {s:Bool}→{f:Form}→Plan s f→Prop
  | _,_,.eqPos .. | _,_,.eqNeg .. | _,_,.ltPos .. | _,_,.ltNeg .. => True
  | _,_,.flip P => Controlled P
  | _,_,.impPos P Q | _,_,.impNeg P Q => Controlled P ∧ Controlled Q
  | _,_,.allNeg _ P => Controlled P
  | _,_,.allPos (x:=x) (p:=p) v P => Controlled P ∧
      ∃t:Term, termWeight t ≤ formWeight p ∧
        ∀ (M:Type) [Ops M] [Model M] (e:M), Bad (.allPos (x:=x) v P) e → at1 v e <ₚ val t e

theorem bAllControlled {x:Nat}{p:Form}(t:Term)(v:PR 1)(P:Plan true p)
    (fresh:x∉t.vars)(h:Controlled P):Controlled (bAllPlan (x:=x) t v P) := by
  refine ⟨⟨trivial,h⟩,t,?_,?_⟩
  · simp [formWeight]
  · intro M _ _ e h
    have h:=(bAllBad t v P e).mp h
    exact (by simpa only [valPutSame,valPutFresh _ _ _ _ fresh] using h.1)
theorem betaControlled (b c i out:Term):Controlled (betaPlan b c i out):=by
  simp [betaPlan,bExPlan,exPlan,andPlan,Controlled]
theorem castControlled {a b:Form}(eq:a=b)(P:Plan true a)(h:Controlled P):Controlled (castPlan eq P) :=by subst b;exact h
theorem listControlled (xs:List Package)(h:∀x∈xs,Controlled x.2):Controlled (listPlan xs):=by
  induction xs using listPlan.induct with
  |case1=>trivial
  |case2 x=>exact h x (by simp)
  |case3 x y ys ih=>
    change Controlled x.2 ∧ Controlled (listPlan (y::ys))
    exact ⟨h _ List.mem_cons_self,ih (fun y hy=>h _ (List.mem_cons_of_mem _ hy))⟩
theorem quantControlled {p:Form}(lo m:Nat)(g:PR 1)(P:Plan true p)(h:Controlled P):Controlled (quantPlan lo m g P):=by
  induction m generalizing lo with
  |zero=>exact h
  |succ m ih=>exact ih (lo+1)
theorem compControlled {n m:Nat}(f:PR m)(args:Fin m→PR n)
    (F:∀ ts out,GraphPlan f ts out)(A:∀ i ts out,GraphPlan (args i) ts out)
    (hF:∀ ts out,Controlled (F ts out).plan)(hA:∀ i ts out,Controlled (A i ts out).plan)
    (ts:Fin n→Term)(out:Term):Controlled (compGraph f args F A ts out).plan :=by
  unfold compGraph
  dsimp only
  apply quantControlled
  constructor
  · apply castControlled
    apply listControlled
    intro x hx
    obtain ⟨i,eq⟩:=List.mem_ofFn.mp hx
    rw [←eq];exact hA _ _ _
  · exact hF _ _
theorem recControlled {n:Nat}(b:PR n)(s:PR (n+2))
    (B:∀ ts out,GraphPlan b ts out)(T:∀ ts out,GraphPlan s ts out)
    (hB:∀ ts out,Controlled (B ts out).plan)(hT:∀ ts out,Controlled (T ts out).plan)
    (ts:Fin (n+1)→Term)(out:Term):Controlled (recGraph b s B T ts out).plan :=by
  unfold recGraph
  dsimp only
  constructor
  · unfold initPlan
    exact ⟨betaControlled _ _ _ _,hB _ _⟩
  · constructor
    · unfold movePlan
      apply bAllControlled
      · exact RecCtx.freshArg _ 2 0
      · unfold moveOuter moveInner
        exact ⟨betaControlled _ _ _ _,betaControlled _ _ _ _,hT _ _⟩
    · unfold lastPlan lastInnerPlan
      exact ⟨trivial,betaControlled _ _ _ _,trivial⟩
theorem compileControlled {n:Nat}(p:PR n)(ts:Fin n→Term)(out:Term):Controlled (compileFalse p ts out).plan :=by
  induction p generalizing out with
  |zero=>trivial
  |succ=>trivial
  |proj=>trivial
  |comp f a hf ha=>exact compControlled f a _ _ hf ha _ _
  |recN b s hb hs=>exact recControlled b s _ _ hb hs _ _
#print axioms compileControlled
end PALogic.Spec.PA.Signed.FalsePlan

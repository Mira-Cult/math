import OrdinalAnalysisAdaptersPAClockReflection436.InductionLoopLocal
import OrdinalAnalysisAdaptersPAClockReflection436.InductionSourceBudget
import OrdinalAnalysisAdaptersPAClockReflection436.ResourceMembers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.Induction.ProperLoop
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Induction
open PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax.Model PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type}[Ops M][Model M]

/-- Actual source budget, actual absence zero, and numerical witness
cap are independent conjuncts. No unprovided absence marker is
inferred from a bound. -/
def SourceGuard (p d:M):Prop:=
  LiveGuard p∧nM p≤ₚresourceBound (wM p)∧at1 logicalSizePR (aM p)≤ₚS d

def sourceGuardPR:PR 2:=
  let p:PR 2:=.proj 0
  let d:PR 2:=.proj 1
  eqIf (one checkPR p) (constant 1)
    (ltIf (one resourceBoundPR (one wP p)) (one nP p) .zero
      (ltIf (inc d) (one logicalSizePR (one aP p)) .zero (constant 1))) .zero

theorem sourceGuardExact (p d:M):at2 sourceGuardPR p d=O↔SourceGuard p d :=by
  unfold sourceGuardPR at2 SourceGuard
  rw [eqIfE',constE,oneE,Equations.proj]
  change (if at1 checkPR p=O then _ else _)=(O:M)↔_
  rw [guardExact p]
  change (if LiveGuard p then _ else _)=(O:M)↔_
  -- By the exact Boolean guard, replace its literal bit equality.
  by_cases h:LiveGuard p
  · rw [ite_eq_left h]
    by_cases lt:resourceBound (wM p)<ₚnM p
    · rw [ltIfYes _ _ _ _ _ (show eval (one resourceBoundPR (one wP (.proj 0))) (push p (push d Fin.elim0))<ₚeval (one nP (.proj 0)) (push p (push d Fin.elim0)) by simp only [oneE,Equations.proj];exact lt),Equations.zero]
      exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun h=>False.elim (notLT _ (leTrans lt h.2.1))⟩
    · have le:nM p≤ₚresourceBound (wM p):=(leOrLt _ _).resolve_right lt
      rw [ltIfNo _ _ _ _ _ (show eval (one nP (.proj 0)) (push p (push d Fin.elim0))≤ₚeval (one resourceBoundPR (one wP (.proj 0))) (push p (push d Fin.elim0)) by simp only [oneE,Equations.proj];exact le)]
      by_cases lt':S d<ₚat1 logicalSizePR (aM p)
      · rw [ltIfYes _ _ _ _ _ (show eval (inc (.proj 1)) (push p (push d Fin.elim0))<ₚeval (one logicalSizePR (one aP (.proj 0))) (push p (push d Fin.elim0)) by simp only [oneE,Equations.proj,incE];exact lt'),Equations.zero]
        exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun h=>False.elim (notLT _ (leTrans lt' h.2.2))⟩
      · have le':at1 logicalSizePR (aM p)≤ₚS d:=(leOrLt _ _).resolve_right lt'
        rw [ltIfNo _ _ _ _ _ (show eval (one logicalSizePR (one aP (.proj 0))) (push p (push d Fin.elim0))≤ₚeval (inc (.proj 1)) (push p (push d Fin.elim0)) by simp only [oneE,Equations.proj,incE];exact le'),constE]
        exact ⟨fun _=>⟨h,le,le'⟩,fun _=>rfl⟩
  · rw [ite_eq_right h,Equations.zero]
    exact ⟨fun z=>False.elim (Equations.nz _ z.symm),fun v=>False.elim (h v.1)⟩

/-- Actual next internal induction state keeps the original masked
body and a weakly smaller witness index; its retained context still
contains all previous resource markers. -/
theorem ordinarySourceGuard (p i d:M)(h:SourceGuard p d):
    (modeM (nextM p i)=lit 3∧Identity.identityAdmitted (innerM (nextM p i)))∨SourceGuard (nextM p i) d :=by
  have step:=ordinaryNextGuard p i h.1
  rcases step with left|right
  · exact .inl left
  · right
    refine ⟨right,?_⟩
    have hv:=h.1.1
    have nbound:=h.2.1
    have sbound:=h.2.2
    cases hv with
    | loop x a n w ha hb hs=>
      obtain ⟨t,_,ar,nr,wr⟩:=nodeFields (Z:M) x a n w
      rw [nr,wr] at nbound
      rw [ar] at sbound
      rcases casesZS n with z|⟨u,e⟩
      · rw [z,loopZeroNext] at right
        have rr:=right.2.1
        change F (pairN (lit 3) _) <ₚ (lit 3:M) at rr
        rw [fstPair] at rr
        exact False.elim (notLT _ rr)
      · rw [e] at nbound ⊢
        rw [loopSuccNext]
        by_cases z:i=Z
        · rw [ite_eq_left z]
          obtain ⟨_,_,ar,nr,wr⟩:=nodeFields (Z:M) x a u (consN (succLit x a u) w)
          rw [ar,nr,wr]
          exact ⟨leTrans (leTrans (leStep _) nbound) (resourcePrependMono _ _),sbound⟩
        · rw [ite_eq_right z]
          obtain ⟨_,_,ar,nr,wr⟩:=nodeFields (O:M) x a u (consN (predLit x a u) (consN (succLit x a u) w))
          rw [ar,nr,wr]
          exact ⟨leTrans (leTrans (leTrans (leStep _) nbound) (resourcePrependMono _ _)) (resourcePrependMono _ _),sbound⟩
    | witness x a n w ha hp hq hs=>
      obtain ⟨t,_,ar,nr,wr⟩:=nodeFields (O:M) x a n w
      rw [nr,wr] at nbound;rw [ar] at sbound
      rw [witnessNext]
      obtain ⟨_,_,ar,nr,wr⟩:=nodeFields (lit 2:M) x a n (consN (conjLit x a n) w)
      rw [ar,nr,wr]
      exact ⟨leTrans nbound (resourcePrependMono _ _),sbound⟩
    | conj x a n w ha hp hq hc=>
      rw [conjNext] at right
      by_cases z:i=Z
      · rw [ite_eq_left z] at right
        have rr:=right.2.1
        change F (pairN (lit 3) _) <ₚ (lit 3:M) at rr
        rw [fstPair] at rr
        exact False.elim (notLT _ rr)
      · rw [ite_eq_right z] at right
        have rr:=right.2.1
        change F (pairN (lit 3) _) <ₚ (lit 3:M) at rr
        rw [fstPair] at rr
        exact False.elim (notLT _ rr)
    | identity q hq=>
      have l:=h.1.2.1
      rw [show modeM (pairN (lit 3) q)=lit 3 from fstPair _ _] at l
      exact False.elim (notLT _ l)

#print axioms sourceGuardExact
#print axioms ordinarySourceGuard
end PALogic.Spec.PA.Signed.Induction.ProperLoop

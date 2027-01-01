import OrdinalAnalysisAdaptersPAClockReflection436.ArithmeticProperBudget
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalTransport
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Arithmetic.Proper
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Arithmetic PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
private theorem ne (n m:Nat)(h:n≠m):(lit n:M)≠lit m:=fun e=>h (litInjective _ _ e)

theorem principalValid (p:M)(h:arithValid p Z):signedValid (arithForm p):=by
  apply (signedValidExact _).mpr
  exact .inl ⟨h.2.2.elim (fun z=>.inl z.1) (fun z=>.inr z.1),h.2.1⟩

theorem actualRuleShape (p i q:M)(h:Guard p)(endEq:endM q=arithSeq p):
    ruleShape q i (ruleM p i):=by
  have tg:rtag (ruleM p i)=F (arithRule p i):=ruleTag _ _
  have pr:rprincipal (ruleM p i)=arithForm p:=rulePrincipal _ _
  have br:rbranch (ruleM p i)=selected p i:=ruleBranch _ _
  unfold ruleShape
  rw [tg,pr,br]
  by_cases live:F (arithRule p i)≠Z
  · rw [ite_eq_right live]
    have ts:=liveTags p i h.1 live
    have n7:F (arithRule p i)≠lit 7:=by rcases ts with t|t|t <;> rw [t] <;> first | exact ne 1 7 (by decide) | exact ne 2 7 (by decide) | exact ne 5 7 (by decide)
    have n6:F (arithRule p i)≠lit 6:=by rcases ts with t|t|t <;> rw [t] <;> first | exact ne 1 6 (by decide) | exact ne 2 6 (by decide) | exact ne 5 6 (by decide)
    rw [ite_eq_right n7,ite_eq_right n6]
    have raw:=arithRuleStable p i Z h.1
    have vt:viewTag (arithForm p) Z=F (arithRule p i):=by unfold viewTag;rw [raw];rfl
    refine ⟨⟨pr.symm ▸ principalValid p h.1,?_,?_⟩,?_⟩
    · rw [pr,endEq];exact h.1.1
    · rw [pr,tg];exact vt
    rw [selectedBranchExact p i live]
    rcases ts with t|t|t
    · rw [t,ite_eq_right (show (O:M)≠lit 2 from ne 1 2 (by decide)),ite_eq_left rfl,ite_eq_left rfl,branchOfExact]
      rw [show viewTag (arithForm p) i=O from t,ite_eq_left rfl]
      rfl
    · rw [t,ite_eq_left rfl,ite_eq_right (show (lit 2:M)≠O from ne 2 1 (by decide)),ite_eq_left rfl]
      rw [raw]
      by_cases b:signedTruth (F (G (arithRule p (Z:M)))) Z
      · rw [ite_eq_left b];exact .inl rfl
      · rw [ite_eq_right b];exact .inr rfl
    · rw [t,ite_eq_right (ne 5 2 (by decide)),ite_eq_right (show (lit 5:M)≠O from ne 5 1 (by decide)),ite_eq_right (ne 5 2 (by decide)),ite_eq_right (ne 5 3 (by decide)),ite_eq_right (ne 5 4 (by decide)),ite_eq_left rfl,raw,ite_eq_right (show (lit 5:M)≠O from ne 5 1 (by decide))]
      rfl
  · have z:=Classical.not_not.mp live
    rw [ite_eq_left z]
    have leaf:arithLeaf p Z:=(arithReduction p i Z h.1).resolve_right (fun r=>r.1 z)
    apply Or.inl
    rw [pr,endEq]
    refine ⟨leaf.1,?_⟩
    apply (literalTruthRead _).mpr
    right
    rcases leaf.2.2 with ⟨sg,t⟩|⟨sg,t⟩
    · refine ⟨?_,principalValid p h.1,leaf.2.1,?_⟩
      · rw [sg];exact leSucc (leZ _)
      · rw [ite_eq_left t];exact sg
    · refine ⟨?_,principalValid p h.1,leaf.2.1,?_⟩
      · rw [sg];exact leR _
      · rw [ite_eq_right t];exact sg

theorem actualStableRule (p i j:M)(h:Guard p):stableRule (ruleM p i) (ruleM p j):=by
  have raw:=arithRuleStable p i j h.1
  unfold stableRule
  rw [show rtag (ruleM p i)=F (arithRule p i) from ruleTag _ _,show rtag (ruleM p j)=F (arithRule p j) from ruleTag _ _]
  refine ⟨congrArg F raw,?_,?_,?_⟩
  · intro _ _;exact (rulePrincipal p i).trans (rulePrincipal p j).symm
  · intro t
    have ts:=liveTags p i h.1 (by rw [t];exact Equations.nz _)
    rw [t] at ts
    rcases ts with e|e|e <;> first | exact False.elim (ne 4 1 (by decide) e) | exact False.elim (ne 4 2 (by decide) e) | exact False.elim (ne 4 5 (by decide) e)
  · intro t
    have ni:F (arithRule p i)≠Z:=by rcases t with t|t <;> rw [t] <;> exact Equations.nz _
    have nj:F (arithRule p j)≠Z:=by rw [←raw];exact ni
    rw [show rbranch (ruleM p i)=selected p i from ruleBranch _ _,show rbranch (ruleM p j)=selected p j from ruleBranch _ _]
    rw [selectedBranchExact p i ni,selectedBranchExact p j nj,←raw]
    rcases t with t|t
    · rw [t,ite_eq_left rfl,ite_eq_left rfl]
    · rw [t,ite_eq_right (ne 5 2 (by decide)),ite_eq_right (show (lit 5:M)≠O from ne 5 1 (by decide)),
      ite_eq_right (ne 5 2 (by decide)),ite_eq_right (show (lit 5:M)≠O from ne 5 1 (by decide))]

theorem actualResourceRule (cap:PR 1)(p i q:M)(h:Guard p):resourceRule cap q (ruleM p i):=by
  unfold resourceRule
  rw [show rtag (ruleM p i)=F (arithRule p i) from ruleTag _ _]
  refine ⟨?_,?_⟩ <;> intro t <;>
    have ts:=liveTags p i h.1 (by rw [t];exact Equations.nz _) <;>
    rw [t] at ts <;> rcases ts with e|e|e <;>
    first | exact False.elim (ne 4 1 (by decide) e) | exact False.elim (ne 4 2 (by decide) e) | exact False.elim (ne 4 5 (by decide) e) | exact False.elim (ne 6 1 (by decide) e) | exact False.elim (ne 6 2 (by decide) e) | exact False.elim (ne 6 5 (by decide) e)

#print axioms actualRuleShape
#print axioms actualStableRule
#print axioms actualResourceRule
end PALogic.Spec.PA.Signed.Arithmetic.Proper

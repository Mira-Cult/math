import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalStep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- All selected replies have one exposed rule. Only the variable
universal witness and selected finite branch may vary; an
existential witness and a unary logical branch stay fixed. -/
def stableRule (r r0:M):Prop:=
  rtag r=rtag r0∧
  (rtag r≠Z → rtag r≠lit 7 → rprincipal r=rprincipal r0)∧
  (rtag r=lit 4 → rwitness r=rwitness r0)∧
  (rtag r=lit 2∨rtag r=lit 5 → rbranch r=rbranch r0)
def stableRulePR :PR 2:=
  let r:=PR.proj (0:Fin 2)
  let r0:=PR.proj (1:Fin 2)
  let t:=one first r
  andBit (eqBit t (one first r0))
    (andBit (eqIf t .zero (constant 1)
      (eqIf t (constant 7) (constant 1) (eqBit (one rulePrincipal r) (one rulePrincipal r0))))
      (andBit (eqIf t (constant 4) (eqBit (one ruleWitness r) (one ruleWitness r0)) (constant 1))
        (eqIf t (constant 2) (eqBit (one ruleBranch r) (one ruleBranch r0))
          (eqIf t (constant 5) (eqBit (one ruleBranch r) (one ruleBranch r0)) (constant 1)))))

theorem stableRuleExact (r r0:M):at2 stableRulePR r r0=O↔stableRule r r0 := by
  unfold stableRulePR stableRule at2
  simp only [andBitRead,eqBitRead,oneE,Equations.proj,eqIfE',Equations.zero,constE,fE,
    show (lit 1:M)=O from rfl]
  have e0:push r (push r0 Fin.elim0) 0=r:=rfl
  have e1:push r (push r0 Fin.elim0) 1=r0:=rfl
  simp only [e0,e1,rtag]
  constructor
  · rintro ⟨tag,pr,wi,br⟩
    refine ⟨tag,?_,?_,?_⟩
    · intro h0 h7
      rw [ite_eq_right h0,ite_eq_right h7,eqBitRead] at pr
      simpa only [oneE,Equations.proj,e0,e1,rulePrincipalRead] using pr
    · intro h4
      rw [ite_eq_left h4,eqBitRead] at wi
      simpa only [oneE,Equations.proj,e0,e1,ruleWitnessRead] using wi
    · intro hb
      by_cases h2:F r=lit 2
      · rw [ite_eq_left h2,eqBitRead] at br
        simpa only [oneE,Equations.proj,e0,e1,ruleBranchRead] using br
      · rw [ite_eq_right h2,ite_eq_left (hb.resolve_left h2),eqBitRead] at br
        simpa only [oneE,Equations.proj,e0,e1,ruleBranchRead] using br
  · rintro ⟨tag,pr,wi,br⟩
    refine ⟨tag,?_,?_,?_⟩
    · by_cases h0:F r=Z
      · rw [ite_eq_left h0]
      · rw [ite_eq_right h0]
        by_cases h7:F r=lit 7
        · rw [ite_eq_left h7]
        · rw [ite_eq_right h7,eqBitRead]
          simpa only [oneE,Equations.proj,e0,e1,rulePrincipalRead] using pr h0 h7
    · by_cases h4:F r=lit 4
      · rw [ite_eq_left h4,eqBitRead]
        simpa only [oneE,Equations.proj,e0,e1,ruleWitnessRead] using wi h4
      · rw [ite_eq_right h4]
    · by_cases h2:F r=lit 2
      · rw [ite_eq_left h2,eqBitRead]
        simpa only [oneE,Equations.proj,e0,e1,ruleBranchRead] using br (.inl h2)
      · rw [ite_eq_right h2]
        by_cases h5:F r=lit 5
        · rw [ite_eq_left h5,eqBitRead]
          simpa only [oneE,Equations.proj,e0,e1,ruleBranchRead] using br (.inr h5)
        · rw [ite_eq_right h5]

def localPointPR (leaf cap grow:PR 1):PR 5:=
  let q:=PR.proj (0:Fin 5)
  let j:=PR.proj (1:Fin 5)
  let res:=PR.proj (2:Fin 5)
  let res0:=PR.proj (3:Fin 5)
  let r:=one resultRule res
  let r0:=one resultRule res0
  andBit (three ruleShapePR q j r)
    (andBit (two stableRulePR r r0)
      (andBit (two (resourceRulePR cap) q r)
        (eqIf (one first r) .zero (constant 1)
          (compose4 (nonterminalPR leaf cap grow) q j res res0))))

def localPoint (leaf cap grow:PR 1)(q j res res0:M):Prop:=
  ruleShape q j (getRule res)∧stableRule (getRule res) (getRule res0)∧
    resourceRule cap q (getRule res)∧
    (rtag (getRule res)≠Z  →  nonterminal leaf cap grow q j res res0)

theorem localPointExact (leaf cap grow:PR 1)(q j res res0 res1:M):
    eval (localPointPR leaf cap grow) (push q (push j (push res (push res0 (push res1 Fin.elim0)))))=O↔
      localPoint leaf cap grow q j res res0 := by
  unfold localPointPR localPoint
  simp only [andBitRead,Aperture.PRA.Packed.Parametric.threeEActual,oneE,twoE,Equations.proj,
    readResultRule,ruleShapeExact,stableRuleExact,resourceRuleExact,eqIfE',fE,Equations.zero,constE,
    show (lit 1:M)=O from rfl]
  have e0:push q (push j (push res (push res0 (push res1 Fin.elim0)))) 0=q:=rfl
  have e1:push q (push j (push res (push res0 (push res1 Fin.elim0)))) 1=j:=rfl
  have e2:push q (push j (push res (push res0 (push res1 Fin.elim0)))) 2=res:=rfl
  have e3:push q (push j (push res (push res0 (push res1 Fin.elim0)))) 3=res0:=rfl
  simp only [e0,e1,e2,e3]
  by_cases h:rtag (getRule res)=Z
  · simp only [rtag] at h
    simp only [rtag,h,ite_true,eq_self,ne_eq,false_implies,not_true_eq_false,and_true]
  · simp only [rtag] at h
    simp only [rtag,h,ite_false,compose4E,Equations.proj,e0,e1,e2,e3,nonterminalExact,ne_eq,not_false_eq_true,true_implies]
#print axioms stableRuleExact
#print axioms localPointExact
end PALogic.Spec.PA.Signed.Preproof

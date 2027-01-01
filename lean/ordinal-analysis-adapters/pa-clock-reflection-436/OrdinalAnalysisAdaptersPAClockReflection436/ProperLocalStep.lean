import OrdinalAnalysisAdaptersPAClockReflection436.ProperRuleShape
import OrdinalAnalysisAdaptersPAClockReflection436.OperatorPrincipalLaws
import OrdinalAnalysisAdaptersPAClockReflection436.ProperCapSuccessors
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo stepAcceptPR topP bottomP baseP)
open BeeperPA.Ordinal.Coding.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def extraWord {k:Nat}(b w:PR k):PR k:=inc (pair b w)
def ruleExtrasPR :PR 1:=
  let r:=PR.proj (0:Fin 1)
  let t:=one first r
  let b:=one ruleBranch r
  eqIf t (constant 7) .zero
    (eqIf t (constant 3) (extraWord (absentPR (one ruleWitness r)) (extraWord b .zero))
      (extraWord b .zero))
noncomputable def ruleExtras (r:M):M:=
  if rtag r=lit 7 then Z else if rtag r=lit 3 then consN (absLit (rwitness r)) (consN (rbranch r) Z)
  else consN (rbranch r) Z

theorem ruleExtrasExact (r:M):at1 ruleExtrasPR r=ruleExtras r := by
  unfold ruleExtrasPR ruleExtras extraWord absLit at1 absentPR
  simp only [eqIfE',oneE,Equations.proj,constE,Equations.zero,fE,ruleBranchRead,ruleWitnessRead,incE,pairE]
  rfl

def debtPR :PR 2:=
  let r:=PR.proj (0:Fin 2)
  let n:=PR.proj (1:Fin 2)
  let b:=incOrdinal (one ordP n)
  eqIf (one first r) (constant 4) (incOrdinal b) b
noncomputable def debt (r n:M):M:=
  if rtag r=lit 4 then appendM (appendM (ordM n) (consN Z Z)) (consN Z Z)
  else appendM (ordM n) (consN Z Z)
theorem debtExact (r n:M):at2 debtPR r n=debt r n := by
  unfold debtPR debt incOrdinal at2
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,Equations.zero,fE,incE,pairE]
  rfl

def capMaxPR (cap:PR 1):PR 2:=normMaxPR (one (coreCapPR cap) (.proj 0)) (.proj 1)
noncomputable def capMax (cap:PR 1)(q j:M):M:=normMax (coreCap cap q) j
theorem capMaxExact (cap:PR 1)(q j:M):at2 (capMaxPR cap) q j=capMax cap q j := by
  unfold capMaxPR capMax at2
  simp only [normMaxExact,oneE,Equations.proj]
  rfl

def receiptBoundPR (cap:PR 1):PR 2:=one power3PR (inc (capMaxPR cap))
noncomputable def receiptBound (cap:PR 1)(q j:M):M:=power3 (S (capMax cap q j))
theorem receiptBoundExact (cap:PR 1)(q j:M):at2 (receiptBoundPR cap) q j=receiptBound cap q j := by
  unfold receiptBoundPR receiptBound at2
  rw [oneE,incE]
  change power3 (S (at2 (capMaxPR cap) q j))=_
  rw [capMaxExact]

def receiptInfoPR :PR 4:=
  let s:=PR.proj (0:Fin 4)
  let top:=PR.proj (1:Fin 4)
  let b:=PR.proj (2:Fin 4)
  let k:=PR.proj (3:Fin 4)
  andBit (one stepAcceptPR s) (andBit (eqBit (one topP s) top)
    (andBit (eqBit (one bottomP s) b) (leBit (one baseP s) k)))
theorem receiptInfoExact (s t b k:M):eval receiptInfoPR (push s (push t (push b (push k Fin.elim0))))=O↔ReceiptInfo s t b k := by
  unfold receiptInfoPR ReceiptInfo
  simp only [andBitRead,eqBitRead,leBitRead,oneE,Equations.proj]
  rfl

def cutResourcePR :PR 1:=
  let A:=PR.proj (0:Fin 1)
  eqIf (one first A) (constant 2) (one second A)
    (eqIf (one first A) (constant 3) (one second A) .zero)
theorem cutResourceExact (A:M):at1 cutResourcePR A=cutResourceIndex A := by
  unfold cutResourcePR cutResourceIndex at1
  simp only [eqIfE',oneE,Equations.proj,constE,Equations.zero,fE,gE]
  have e0:push A Fin.elim0 0=A:=rfl
  rw [e0]
  by_cases h2:F A=lit 2
  · rw [ite_eq_left h2,ite_eq_left (.inl h2)]
  · rw [ite_eq_right h2]
    by_cases h3:F A=lit 3
    · rw [ite_eq_left h3,ite_eq_left (.inr h3)]
    · rw [ite_eq_right h3,ite_eq_right (fun h=>h.elim h2 h3)]

def resourceRulePR (cap:PR 1):PR 2:=
  let q:=PR.proj (0:Fin 2)
  let r:=PR.proj (1:Fin 2)
  let t:=one first r
  let c:=one (coreCapPR cap) q
  eqIf t (constant 4) (leBit (one ruleWitness r) c)
    (eqIf t (constant 6) (leBit (one cutResourcePR (one rulePrincipal r)) c) (constant 1))
def resourceRule (cap:PR 1)(q r:M):Prop:=
  (rtag r=lit 4 → rwitness r≤ₚcoreCap cap q)∧
  (rtag r=lit 6 → cutResourceIndex (rprincipal r)≤ₚcoreCap cap q)
theorem resourceRuleExact (cap:PR 1)(q r:M):at2 (resourceRulePR cap) q r=O↔resourceRule cap q r := by
  unfold resourceRulePR resourceRule at2
  simp only [eqIfE',oneE,Equations.proj,constE,fE]
  by_cases h4:rtag r=lit 4
  · have h6:rtag r≠lit 6:=by rw [h4];exact fun e=>(by decide : (4:Nat)≠6) (litInjective _ _ e)
    change (if rtag r=lit 4 then _ else _)=O↔_
    rw [ite_eq_left h4,leBitRead]
    simp only [oneE,Equations.proj,ruleWitnessRead]
    exact ⟨fun h=>⟨fun _=>h,fun h=>False.elim (h6 h)⟩,fun h=>h.1 h4⟩
  · change (if rtag r=lit 4 then _ else if rtag r=lit 6 then _ else _)=O↔_
    rw [ite_eq_right h4]
    by_cases h6:rtag r=lit 6
    · rw [ite_eq_left h6,leBitRead]
      simp only [oneE,Equations.proj,rulePrincipalRead,cutResourceExact]
      exact ⟨fun h=>⟨fun h=>False.elim (h4 h),fun _=>h⟩,fun h=>h.2 h6⟩
    · rw [ite_eq_right h6]
      exact ⟨fun _=>⟨fun h=>False.elim (h4 h),fun h=>False.elim (h6 h)⟩,fun _=>rfl⟩

/-- A universal edge only installs the actual selected numeral into
the environment. It does not evaluate a later arithmetic witness.
Keep this sharp cap; other finite rules may use the independently
verified arithmetic growth program. -/
def capAfterPR (cap grow:PR 1):PR 3:=
  let c:=two (capMaxPR cap) (.proj 0) (.proj 1)
  eqIf (one first (.proj 2)) (constant 3) c (one grow c)
noncomputable def capAfter (cap grow:PR 1)(q j r:M):M:=
  if rtag r=lit 3 then capMax cap q j else at1 grow (capMax cap q j)
theorem capAfterExact (cap grow:PR 1)(q j r:M):
    at3 (capAfterPR cap grow) q j r=capAfter cap grow q j r := by
  unfold capAfterPR capAfter at3
  simp only [eqIfE',oneE,twoE,Equations.proj,constE,fE,capMaxExact]
  rfl

/-- Nonuniversal source arithmetic may need the same finite
numerical growth reserve already admitted for its child. Universal
selection retains the old bound because its capAfter is capMax.
The ordinal debt and actual receipt language are unchanged. -/
def receiptBoundAtPR (cap grow:PR 1):PR 3:=
  normMaxPR (two (receiptBoundPR cap) (.proj 0) (.proj 1))
    (three (capAfterPR cap grow) (.proj 0) (.proj 1) (.proj 2))
noncomputable def receiptBoundAt (cap grow:PR 1)(q j r:M):M:=
  normMax (receiptBound cap q j) (capAfter cap grow q j r)
theorem receiptBoundAtRead (cap grow:PR 1)(q j r:M):
    at3 (receiptBoundAtPR cap grow) q j r=receiptBoundAt cap grow q j r := by
  unfold receiptBoundAtPR receiptBoundAt at3
  simp only [normMaxExact,twoE,Aperture.PRA.Packed.Parametric.threeEActual,Equations.proj,
    receiptBoundExact,capAfterExact]
  rfl

/-- Selected source metadata is checked on the actual result tuple.
No mathematical assertion that a raw node denotes a proof is used
in the checker. In particular the Step carries the literal
accepted receipt down to child+1, or child+2 for existential. -/
def nonterminalPR (leaf cap grow:PR 1):PR 4:=
  let q:=PR.proj (0:Fin 4)
  let j:=PR.proj (1:Fin 4)
  let res:=PR.proj (2:Fin 4)
  let res0:=PR.proj (3:Fin 4)
  let r:=one resultRule res
  let n:=one resultNext res
  let s:=one resultReceipt res
  andBit (one (properCorePR leaf) n)
    (andBit (leBit (one cutP n) (one cutP q))
      (andBit (leBit (one accP n) (one accP q))
        (andBit (two subSeqPR (one endP n) (two appendPR (one ruleExtrasPR r) (one endP q)))
          (andBit (compose4 receiptInfoPR s (one ordP q) (two debtPR r n) (three (receiptBoundAtPR cap grow) q j r))
            (andBit (leBit (one (coreCapPR cap) n) (three (capAfterPR cap grow) q j r))
              (eqIf (one first r) (constant 3) (constant 1)
                (eqBit (one ordP n) (one ordP (one resultNext res0)))))))))

def nonterminal (leaf cap grow:PR 1)(q j res res0:M):Prop:=
  let r:=getRule res
  let n:=getNext res
  let s:=getReceipt res
  properCore leaf n∧cutM n≤ₚcutM q∧accM n≤ₚaccM q∧
    withExtras (ruleExtras r) (endM q) (endM n)∧ReceiptInfo s (ordM q) (debt r n) (receiptBoundAt cap grow q j r)∧
    coreCap cap n≤ₚcapAfter cap grow q j r∧
    (rtag r≠lit 3 → ordM n=ordM (getNext res0))

theorem nonterminalExact (leaf cap grow:PR 1)(q j res res0:M):
    eval (nonterminalPR leaf cap grow) (push q (push j (push res (push res0 Fin.elim0))))=O↔
      nonterminal leaf cap grow q j res res0 := by
  unfold nonterminalPR nonterminal withExtras
  simp only [andBitRead,leBitRead,eqBitRead,oneE,twoE,compose4E,Equations.proj,readResultRule,
    readResultNext,readResultReceipt,subSeqExact,ruleExtrasExact,debtExact,receiptBoundExact,capMaxExact,
    receiptInfoExact,Aperture.PRA.Packed.Parametric.threeEActual,capAfterExact,receiptBoundAtRead,eqIfE',constE,fE]
  -- The final equality is demanded only on the equal-ordinal
  -- finite-branch rules, never on a universal rule.
  have e0:push q (push j (push res (push res0 Fin.elim0))) 0=q:=rfl
  have e1:push q (push j (push res (push res0 Fin.elim0))) 1=j:=rfl
  have e2:push q (push j (push res (push res0 Fin.elim0))) 2=res:=rfl
  have e3:push q (push j (push res (push res0 Fin.elim0))) 3=res0:=rfl
  simp only [e0,e1,e2,e3]
  by_cases h:rtag (getRule res)=lit 3
  · simp only [rtag] at h
    simp only [rtag,h,ite_true,show (lit 1:M)=O from rfl,eq_self,ne_eq,not_true_eq_false,false_implies]
    rfl
  · simp only [rtag] at h
    simp only [rtag,h,ite_false,eqBitRead,oneE,Equations.proj,e2,e3,readResultNext,ne_eq,not_false_eq_true,true_implies]
    rfl

#print axioms ruleExtrasExact
#print axioms receiptBoundExact
#print axioms resourceRuleExact
#print axioms nonterminalExact
end PALogic.Spec.PA.Signed.Preproof

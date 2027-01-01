import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open Aperture.PRA.LiteralDiagonal.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Changing a retained sequent or cut degree leaves the actual
principal-shape part untouched. The three genuine transport
obligations are precisely terminal truth, logical membership,
and cut-rank admission. -/
theorem ruleShapeTransport (p q j r:M)(h:ruleShape p j r)
    (terminal:rtag r=Z → terminalGood p r → terminalGood q r)
    (memberKeep:rtag r≠Z → rtag r≠lit 6 → rtag r≠lit 7 →
      member (rprincipal r) (endM p) → member (rprincipal r) (endM q))
    (cutKeep:rtag r=lit 6 → cutRank (rprincipal r)≤ₚcutM p → cutRank (rprincipal r)≤ₚcutM q):
    ruleShape q j r := by
  by_cases t0:rtag r=Z
  · exact (tagTerminalShape _ _ _ t0).mpr (terminal t0 ((tagTerminalShape _ _ _ t0).mp h))
  by_cases t7:rtag r=lit 7
  · exact tagAccessShape _ _ _ t7
  by_cases t6:rtag r=lit 6
  · have h':=(tagCutShape _ _ _ t6).mp h
    exact (tagCutShape _ _ _ t6).mpr ⟨h'.1,cutKeep t6 h'.2.1,h'.2.2⟩
  · have h':=(tagLogicalShape _ _ _ t0 t6 t7).mp h
    exact (tagLogicalShape _ _ _ t0 t6 t7).mpr
      ⟨⟨h'.1.1,memberKeep t0 t6 t7 h'.1.2.1,h'.1.2.2⟩,h'.2⟩

theorem resourceRuleMono (cap:PR 1)(p q r:M)(h:resourceRule cap p r)
    (le:coreCap cap p≤ₚcoreCap cap q):resourceRule cap q r :=
  ⟨fun t=>leTrans (h.1 t) le,fun t=>leTrans (h.2 t) le⟩

theorem nonterminalView (leaf cap grow:PR 1)(q j r n s r0 n0 s0:M):
    nonterminal leaf cap grow q j (resultM r n s) (resultM r0 n0 s0)↔
    properCore leaf n∧cutM n≤ₚcutM q∧accM n≤ₚaccM q∧
      withExtras (ruleExtras r) (endM q) (endM n)∧ReceiptInfo s (ordM q) (debt r n) (receiptBoundAt cap grow q j r)∧
      coreCap cap n≤ₚcapAfter cap grow q j r∧(rtag r≠lit 3 → ordM n=ordM n0) := by
  unfold nonterminal
  simp only [(resultFields _ _ _).1,(resultFields _ _ _).2.1,(resultFields _ _ _).2.2]

theorem pointView (leaf cap grow:PR 1)(q j r n s r0 n0 s0:M):
    localPoint leaf cap grow q j (resultM r n s) (resultM r0 n0 s0)↔
    ruleShape q j r∧stableRule r r0∧resourceRule cap q r∧
      (rtag r≠Z → properCore leaf n∧cutM n≤ₚcutM q∧accM n≤ₚaccM q∧
      withExtras (ruleExtras r) (endM q) (endM n)∧ReceiptInfo s (ordM q) (debt r n) (receiptBoundAt cap grow q j r)∧
      coreCap cap n≤ₚcapAfter cap grow q j r∧(rtag r≠lit 3 → ordM n=ordM n0)) := by
  unfold localPoint
  simp only [(resultFields _ _ _).1,nonterminalView]

theorem resultReconstruct (x:M):resultM (getRule x) (getNext x) (getReceipt x)=x := by
  unfold resultM getRule getNext getReceipt
  rw [decodePair,decodePair]

theorem pointSelected (leaf cap grow:PR 1)(q j res res0:M)
    (h:localPoint leaf cap grow q j res res0)(t:rtag (getRule res)≠Z):
    properCore leaf (getNext res)∧cutM (getNext res)≤ₚcutM q∧accM (getNext res)≤ₚaccM q∧
      withExtras (ruleExtras (getRule res)) (endM q) (endM (getNext res))∧
      ReceiptInfo (getReceipt res) (ordM q) (debt (getRule res) (getNext res)) (receiptBoundAt cap grow q j (getRule res))∧
      coreCap cap (getNext res)≤ₚcapAfter cap grow q j (getRule res)∧
      (rtag (getRule res)≠lit 3 → ordM (getNext res)=ordM (getNext res0)) :=
  h.2.2.2 t

theorem coreCapElimDominates (cap leaf:PR 1)(p:M)(h:properCore leaf p):
    coreCap cap p≤ₚcoreCap cap (eliminate p) := by
  have e:eliminate p=nodeM (lit 6) (endM p) (consN (ordM p) Z) (P (cutM p)) O Z Z p Z:=by
    unfold eliminate eliminatePR omegaOrdinal at1
    simp only [nodeExact,oneE,twoE,Equations.proj,constE,Equations.zero,incE,pairE,predE];rfl
  have f:=nodeFields (lit 6:M) (endM p) (consN (ordM p) Z) (P (cutM p)) O Z Z p Z
  rw [←e] at f
  rw [capElim cap leaf _ (properEliminateIntro leaf p h) f.1]
  unfold lM
  rw [f.2.2.2.2.2.2.2.1]
  exact ((normMaxLe _ _ _).mp (leR _)).2

theorem capZeroOne (cap:PR 1)(p q j:M)(h:coreCap cap p≤ₚcoreCap cap q):
    capMax cap p Z≤ₚcapMax cap q j∧capMax cap p O≤ₚcapMax cap q j :=
  ⟨capMaxMono _ _ _ _ _ h (leZ _),capMaxMono _ _ _ _ _ h (leTrans (capPositive _ _) (capMaxLeft _ _ _))⟩

#print axioms ruleShapeTransport
#print axioms pointView
#print axioms coreCapElimDominates
end PALogic.Spec.PA.Signed.Preproof

import OrdinalAnalysisAdaptersPAClockReflection436.OperatorLocalLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo stepOrder meshDown plusOnMesh)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem meshChildOfStep (s l r c k:M)
    (h:ReceiptInfo s (ordM r) (appendM (ordM c) (consN Z Z)) k)
    (mesh:validM (appendM (ordM l) (ordM r))=O)(v:validM (ordM c)=O):
    validM (appendM (ordM l) (ordM c))=O := by
  have w:=stepOrder s h.1
  rw [h.2.1,h.2.2.1] at w
  have inc:=ordinalIncrementStrict (ordM c)
  have le:Aperture.PRA.LiteralDiagonal.StepDown.weakM (ordM c) (ordM r):=by
    rcases w with e|lt
    · exact .inr (e ▸ inc)
    · exact .inr (lessTrans _ _ _ inc lt)
  exact meshDown _ _ _ mesh v le

/-- Genuine selected R unary principal redex: all rule, end,
degree, and exact step-down assertions refer to the literal
operand dispatcher. The remaining source premise is the matching
dual branch, not an arbitrary supplied proof. -/
theorem rUnaryDispatch (A l r rule child c0 c1 j s k:M)
    (principal:rPrincipal A rule)(nt:rtag rule≠lit 4)
    (matching:branchOf (flipM A) (at2 rInversionIndexPR A rule)=flipM (rbranch rule))
    (notUniv:viewTag (flipM A) (at2 rInversionIndexPR A rule)≠lit 3)
    (lower:lowerPair A (rbranch rule))
    (ends:unaryIntro (rbranch rule) (endM r) (endM child))(deg:cutM child≤ₚcutM r)
    (h:ReceiptInfo s (ordM r) (appendM (ordM child) (consN Z Z)) k)
    (mesh:validM (appendM (ordM l) (ordM r))=O)(v:validM (ordM child)=O)(nz:ordM child≠Z):
    at3 rRulePR A rule j=ruleViewM (lit 6) (rbranch rule) Z
      (if j=Z then flipM (rbranch rule) else rbranch rule)∧
    unaryIntro (if j=Z then flipM (rbranch rule) else rbranch rule)
      (endM (logicalReduceM A l r)) (endM (rPred A l rule child c0 c1 j))∧
    cutRank (rbranch rule)≤ₚcutM (logicalReduceM A l r)∧
    cutM (rPred A l rule child c0 c1 j)≤ₚcutM (logicalReduceM A l r)∧
    ReceiptInfo (at2 rStepPR l s) (ordM (logicalReduceM A l r))
      (appendM (ordM (rPred A l rule child c0 c1 j)) (consN Z Z)) k := by
  rw [rRuleExact,ite_eq_left principal,rLowerFormulaExact,ite_eq_right nt,rPredExact,ite_eq_left principal,ite_eq_right nt]
  have i:=at2 rInversionIndexPR A rule
  have mc:=meshChildOfStep _ _ _ _ _ h mesh v
  refine ⟨rfl,?_,(lowerRuleDegree _ _ _ _ lower).1,rUnaryChildDegree _ _ _ _ _ _ deg,?_⟩
  · rw [(logicalReduceFields _ _ _).1]
    exact rUnaryChildEnd _ _ _ _ _ _ _ notUniv matching ends
  · rw [rStepExact,rUnaryChildOrdinal (at2 rInversionIndexPR A rule) A l child j k v nz mc]
    exact rUnaryStep _ _ _ _ _ _ h mesh v

/-- If a proper two-unit debt is accepted, its one-unit predecessor
has an actual legal code (via a literal base-zero fund receipt). -/
theorem twoDebtValidOne (s a top k:M)
    (h:ReceiptInfo s top (appendM (appendM a (consN Z Z)) (consN Z Z)) k):
    validM (appendM a (consN Z Z))=O := by
  have v:=((Aperture.PRA.LiteralDiagonal.StepDown.stepLocal s).mp h.1).2.1
  rw [h.2.2.1] at v
  have p:=Aperture.PRA.LiteralDiagonal.StepDown.fundReceiptAccepted _ Z v
  rw [Aperture.PRA.LiteralDiagonal.StepDown.fundReceiptExact] at p
  have q:=((Aperture.PRA.LiteralDiagonal.StepDown.stepLocal _).mp p).2.1
  have fields:=Aperture.PRA.LiteralDiagonal.StepDown.nodeFields (Z:M) (appendM (appendM a (consN Z Z)) (consN Z Z))
    (fundM (appendM (appendM a (consN Z Z)) (consN Z Z)) Z) Z Z Z Z
  rw [fields.2.2.1,fundAppend (appendM a (consN Z Z)) (consN Z Z) _ (show consN (Z:M) Z≠Z from Equations.nz _),fundOneParam,appendRightZero] at q
  exact q

theorem meshChildOfStepTwo (s l r c k:M)
    (h:ReceiptInfo s (ordM r) (appendM (appendM (ordM c) (consN Z Z)) (consN Z Z)) k)
    (mesh:validM (appendM (ordM l) (ordM r))=O)(v:validM (ordM c)=O):
    validM (appendM (ordM l) (ordM c))=O∧
    validM (appendM (Aperture.PRA.LiteralDiagonal.Model.plusM (ordM l) (ordM c)) (consN Z Z))=O := by
  have w:=stepOrder s h.1
  rw [h.2.1,h.2.2.1] at w
  have inc1:=ordinalIncrementStrict (ordM c)
  have inc2:=ordinalIncrementStrict (appendM (ordM c) (consN Z Z))
  have le1:Aperture.PRA.LiteralDiagonal.StepDown.weakM (appendM (ordM c) (consN Z Z)) (ordM r):=by
    rcases w with e|lt
    · exact .inr (e ▸ inc2)
    · exact .inr (lessTrans _ _ _ inc2 lt)
  have le0:Aperture.PRA.LiteralDiagonal.StepDown.weakM (ordM c) (ordM r):=by
    rcases le1 with e|lt
    · exact .inr (e ▸ inc1)
    · exact .inr (lessTrans _ _ _ inc1 lt)
  have mc:=meshDown _ _ _ mesh v le0
  refine ⟨mc,?_⟩
  rw [plusOnMesh _ _ mc,appendAssoc]
  exact meshDown _ _ _ mesh (twoDebtValidOne _ _ _ _ h) le1

/-- Entire actual existential R redex selected-rule correctness,
with both equal-ordinal right premises, the resource cut on the
true signed resource literal, and exact debt paid by the original
literal right-hand receipt under meshing. -/
theorem rExistDispatch (A l r rule selected c0 c1 j s k:M)
    (principal:rPrincipal A rule)(tag:rtag rule=lit 4)
    (matching:branchOf (flipM A) (rwitness rule)=flipM (viewLeft A (rwitness rule)))
    (isUniv:viewTag (flipM A) (rwitness rule)=lit 3)
    (lower:lowerPair A (viewLeft A (rwitness rule)))
    (ends0:unaryIntro (pairN (lit 2) (rwitness rule)) (endM r) (endM c0))
    (ends1:unaryIntro (viewLeft A (rwitness rule)) (endM r) (endM c1))
    (d0:cutM c0≤ₚcutM r)(d1:cutM c1≤ₚcutM r)
    (h:ReceiptInfo s (ordM r) (appendM (appendM (ordM c0) (consN Z Z)) (consN Z Z)) k)
    (eq:ordM c0=ordM c1)
    (mesh:validM (appendM (ordM l) (ordM r))=O)(v:validM (ordM c0)=O)(nz:ordM c0≠Z):
    let b:=viewLeft A (rwitness rule)
    at3 rRulePR A rule j=ruleViewM (lit 6) (flipM b) Z (if j=Z then b else flipM b)∧
    unaryIntro (if j=Z then b else flipM b) (endM (logicalReduceM A l r)) (endM (rPred A l rule selected c0 c1 j))∧
    cutRank (flipM b)≤ₚcutM (logicalReduceM A l r)∧
    cutM (rPred A l rule selected c0 c1 j)≤ₚcutM (logicalReduceM A l r)∧
    ReceiptInfo (at2 rStepPR l s) (ordM (logicalReduceM A l r))
      (appendM (ordM (rPred A l rule selected c0 c1 j)) (consN Z Z)) k := by
  dsimp only
  rw [rRuleExact,ite_eq_left principal,rLowerFormulaExact,ite_eq_left tag,flipInvolution _ lower.1,
    rPredExact,ite_eq_left principal,ite_eq_left tag]
  obtain ⟨mc,plusSuccValid⟩:=meshChildOfStepTwo _ _ _ _ _ h mesh v
  have v1:validM (appendM (ordM (logicalReduceM A l c1)) (consN Z Z))=O:=by
    rw [(logicalReduceFields _ _ _).2.1,←eq];exact plusSuccValid
  have eqR:ordM (logicalReduceM A l c1)=ordM (logicalReduceM A l c0):=by rw [(logicalReduceFields _ _ _).2.1,(logicalReduceFields _ _ _).2.1,←eq]
  have step:=rExistentialStep s A l r c0 k h mesh v
  refine ⟨rfl,?_,(lowerRuleDegree _ _ _ _ lower).2,?_,?_⟩
  · rw [(logicalReduceFields _ _ _).1]
    by_cases z:j=Z
    · rw [ite_eq_left z,ite_eq_left z]
      exact rMatrixEnd _ _ _ _ _ ends1
    · rw [ite_eq_right z,ite_eq_right z]
      exact rResourceEnd _ _ _ _ _ _ isUniv matching ends0
  · by_cases z:j=Z
    · rw [ite_eq_left z];exact rMatrixDegree _ _ _ _ d1
    · rw [ite_eq_right z];exact rResourceDegree _ _ _ _ _ d0
  · rw [rStepExact]
    by_cases z:j=Z
    · rw [ite_eq_left z,rMatrixOrdinal _ _ _ v1,eqR]
      exact step
    · rw [ite_eq_right z,rResourceOrdinal _ _ _ _ k v nz mc]
      exact step
#print axioms rUnaryDispatch
#print axioms rExistDispatch
end PALogic.Spec.PA.Signed.Preproof

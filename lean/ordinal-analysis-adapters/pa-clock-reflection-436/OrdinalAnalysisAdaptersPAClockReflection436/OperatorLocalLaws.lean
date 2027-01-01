import OrdinalAnalysisAdaptersPAClockReflection436.ProperOperatorPred
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model PALogic.Spec.PA.Signed
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
def withExtras (extras parent child:M):Prop:=subSeq child (appendM extras parent)

/-- Commutation of literal reduction over an arbitrary retained
premise roster (including universal absence+matrix extras). -/
theorem rCommuteExtras (A l r child extras:M)
    (h:withExtras extras (endM r) (endM child)):
    withExtras extras (endM (logicalReduceM A l r)) (endM (logicalReduceM A l child)) := by
  rw [(logicalReduceFields _ _ _).1,(logicalReduceFields _ _ _).1]
  intro p hp
  rcases (memberCut _ _ _ _).mp hp with left|⟨right,ne⟩
  · exact (memberAppend _ _ _).mpr (.inr ((memberCut _ _ _ _).mpr (.inl left)))
  · rcases (memberAppend _ _ _).mp (h p right) with extra|side
    · exact (memberAppend _ _ _).mpr (.inl extra)
    · exact (memberAppend _ _ _).mpr (.inr ((memberCut _ _ _ _).mpr (.inr ⟨side,ne⟩)))

theorem iCommuteExtras (i B p child extras:M)
    (h:withExtras extras (endM p) (endM child)):
    withExtras extras (endM (logicalInvert i B p)) (endM (logicalInvert i B child)) := by
  rw [(logicalInvertFields _ _ _).1,(logicalInvertFields _ _ _).1]
  intro q hq
  rcases (inversionEndMember _ _ _ _).mp hq with a|b|⟨c,ne⟩
  · exact (memberAppend _ _ _).mpr (.inr ((inversionEndMember _ _ _ _).mpr (.inl a)))
  · exact (memberAppend _ _ _).mpr (.inr ((inversionEndMember _ _ _ _).mpr (.inr (.inl b))))
  · rcases (memberAppend _ _ _).mp (h q c) with e|f
    · exact (memberAppend _ _ _).mpr (.inl e)
    · exact (memberAppend _ _ _).mpr (.inr ((inversionEndMember _ _ _ _).mpr (.inr (.inr ⟨f,ne⟩))))

theorem eCommuteExtras (p child extras:M)(h:withExtras extras (endM p) (endM child)):
    withExtras extras (endM (eliminate p)) (endM (eliminate child)) := by
  unfold eliminate withExtras
  rw [(eliminateFields _).1,(eliminateFields _).1]
  exact h

/-- Principal membership is retained by R except precisely the
selected deleted principal (which is handled by the principal
reduction branch). -/
theorem rRetainedPrincipal (A l r b:M)(h:member b (endM r))(ne:b≠A):
    member b (endM (logicalReduceM A l r)) := by
  rw [(logicalReduceFields _ _ _).1]
  exact (memberCut _ _ _ _).mpr (.inr ⟨h,ne⟩)
theorem iRetainedPrincipal (i B p b:M)(h:member b (endM p))(ne:b≠B):
    member b (endM (logicalInvert i B p)) := by
  rw [(logicalInvertFields _ _ _).1]
  exact (inversionEndMember _ _ _ _).mpr (.inr (.inr ⟨h,ne⟩))

theorem rCommuteDispatch (A l r rule selected c0 c1 j extras:M)
    (notPrincipal:¬rPrincipal A rule)
    (h:withExtras extras (endM r) (endM selected))(degree:cutM selected≤ₚcutM r):
    at3 rRulePR A rule j=rule∧
    withExtras extras (endM (logicalReduceM A l r)) (endM (rPred A l rule selected c0 c1 j))∧
    cutM (rPred A l rule selected c0 c1 j)≤ₚcutM (logicalReduceM A l r) := by
  rw [rRuleExact,ite_eq_right notPrincipal,rPredExact,ite_eq_right notPrincipal]
  exact ⟨rfl,rCommuteExtras _ _ _ _ _ h,reduceDegreeCommute _ _ _ _ degree⟩

/-- The entire actual selected E high-cut operand dispatch: Rule
becomes Access, the actual Pred is the oriented R child of
the two actual E-premises, and Step is a genuine receipt to
the exact successor of its actual ordinal. -/
theorem eHighCutDispatch (rule p selected c0 c1 s k:M)
    (hh:eHighCut rule)
    (v:signedValid (rprincipal rule))
    (hl:unaryIntro (flipM (rprincipal rule)) (endM p) (endM c0))
    (hr:unaryIntro (rprincipal rule) (endM p) (endM c1))
    (hA:cutRank (rprincipal rule)≤ₚcutM p)(d0:cutM c0≤ₚcutM p)(d1:cutM c1≤ₚcutM p)
    (h:ReceiptInfo s (ordM p) (appendM (ordM c0) (consN Z Z)) k)
    (eq:ordM c0=ordM c1)(vc:validM (ordM c0)=O)(hk:lit 2≤ₚk):
    at1 eRulePR rule=ruleViewM (lit 7) Z Z Z∧
      subSeq (endM (ePred rule selected c0 c1)) (endM (eliminate p))∧
      cutM (ePred rule selected c0 c1)≤ₚcutM (eliminate p)∧
      ReceiptInfo (eStep rule selected c0 s) (ordM (eliminate p))
        (appendM (ordM (ePred rule selected c0 c1)) (consN Z Z)) k := by
  rw [eRuleExact,ite_eq_left hh,ePredExact,ite_eq_left hh,eStepExact,ite_eq_left hh]
  exact ⟨rfl,eCutOrientEnd _ _ _ _ v hl hr,eCutOrientDegree _ _ _ _ v hA d0 d1,
    eCutOrientReceipt _ _ _ _ _ _ h eq vc hk⟩

theorem ePassDispatch (rule p selected c0 c1 s k extras:M)
    (nh:¬eHighCut rule)(nt:rtag rule≠lit 4)
    (ends:withExtras extras (endM p) (endM selected))
    (degree:cutM selected≤ₚcutM p)
    (h:ReceiptInfo s (ordM p) (appendM (ordM selected) (consN Z Z)) k)
    (vc:validM (ordM selected)=O)(hk:O≤ₚk):
    at1 eRulePR rule=rule∧
      withExtras extras (endM (eliminate p)) (endM (ePred rule selected c0 c1))∧
      cutM (ePred rule selected c0 c1)≤ₚcutM (eliminate p)∧
      ReceiptInfo (eStep rule selected c0 s) (ordM (eliminate p))
        (appendM (ordM (ePred rule selected c0 c1)) (consN Z Z)) k := by
  rw [eRuleExact,ite_eq_right nh,ePredExact,ite_eq_right nh,eStepExact,ite_eq_right nh,ite_eq_right nt]
  exact ⟨rfl,eCommuteExtras _ _ _ ends,ePassDegree _ _ degree,ePassReceipt _ _ _ _ h vc hk⟩

theorem eExistDispatch (rule p selected c0 c1 s k extras:M)
    (nh:¬eHighCut rule)(tag:rtag rule=lit 4)
    (ends:withExtras extras (endM p) (endM selected))
    (degree:cutM selected≤ₚcutM p)
    (h:ReceiptInfo s (ordM p) (appendM (appendM (ordM selected) (consN Z Z)) (consN Z Z)) k)
    (vc:validM (ordM selected)=O)(nz:ordM selected≠Z)(hk:O≤ₚk):
    at1 eRulePR rule=rule∧
      withExtras extras (endM (eliminate p)) (endM (ePred rule selected c0 c1))∧
      cutM (ePred rule selected c0 c1)≤ₚcutM (eliminate p)∧
      ReceiptInfo (eStep rule selected c0 s) (ordM (eliminate p))
        (appendM (appendM (ordM (ePred rule selected c0 c1)) (consN Z Z)) (consN Z Z)) k := by
  rw [eRuleExact,ite_eq_right nh,ePredExact,ite_eq_right nh,eStepExact,ite_eq_right nh,ite_eq_left tag]
  exact ⟨rfl,eCommuteExtras _ _ _ ends,ePassDegree _ _ degree,ePassExistentialReceipt _ _ _ _ h vc nz hk⟩

/-- I's actual selected child has unchanged ordinal and cut degree;
the original exact debt receipt is reusable with the new upper
resource bound. -/
theorem iReceipt (i B p child s k:M)
    (h:ReceiptInfo s (ordM p) (appendM (ordM child) (consN Z Z)) k):
    ReceiptInfo s (ordM (logicalInvert i B p)) (appendM (ordM (logicalInvert i B child)) (consN Z Z)) k := by
  rw [(logicalInvertFields _ _ _).2.1,(logicalInvertFields _ _ _).2.1]
  exact h
theorem iReceiptTwo (i B p child s k:M)
    (h:ReceiptInfo s (ordM p) (appendM (appendM (ordM child) (consN Z Z)) (consN Z Z)) k):
    ReceiptInfo s (ordM (logicalInvert i B p)) (appendM (appendM (ordM (logicalInvert i B child)) (consN Z Z)) (consN Z Z)) k := by
  rw [(logicalInvertFields _ _ _).2.1,(logicalInvertFields _ _ _).2.1]
  exact h
#print axioms rCommuteDispatch
#print axioms iCommuteExtras
#print axioms eHighCutDispatch
#print axioms ePassDispatch
#print axioms eExistDispatch
#print axioms iReceipt
#print axioms iReceiptTwo
end PALogic.Spec.PA.Signed.Preproof

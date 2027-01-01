import OrdinalAnalysisAdaptersPAClockReflection436.ProperILocalPass
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem negationBranchFixed (B i:M)(v:signedValid B)(t:viewTag B i=lit 5):
    viewLeft B i=viewLeft B Z := by
  obtain ⟨a,e|e⟩:=viewTagNegation B i v t
  · rw [e,viewLeft,viewLeft,principalNegPos,principalNegPos]
  · rw [e,viewLeft,viewLeft,principalNegNeg,principalNegNeg]

/-- The selected source premise really is the chosen conjunct,
universal instance (with its absence), or polarity-flip branch. -/
theorem iPrincipalSequent (i B p r n:M)(v:signedValid B)
    (pr:iPrincipal B r)(sh:ruleShape p i r)
    (ends:withExtras (ruleExtras r) (endM p) (endM n)):
    subSeq (endM (logicalInvert i B n)) (endM (logicalInvert i B p)) := by
  obtain ⟨e,tags⟩:=(iPrincipalExact _ _).mp pr
  have nz:rtag r≠Z:=by
    rcases tags with t|t|t
    · rw [t];exact Equations.nz _
    · rw [t];exact numeralNe 3 0 (by decide)
    · rw [t];exact numeralNe 5 0 (by decide)
  have n6:rtag r≠lit 6:=by
    rcases tags with t|t|t
    · rw [t];exact numeralNe 1 6 (by decide)
    · rw [t];exact numeralNe 3 6 (by decide)
    · rw [t];exact numeralNe 5 6 (by decide)
  have n7:rtag r≠lit 7:=by
    rcases tags with t|t|t
    · rw [t];exact numeralNe 1 7 (by decide)
    · rw [t];exact numeralNe 3 7 (by decide)
    · rw [t];exact numeralNe 5 7 (by decide)
  have hs:=(tagLogicalShape _ _ _ nz n6 n7).mp sh
  have vt:viewTag B i=rtag r:=by rw [←e,viewTagInvariant _ i Z];exact hs.1.2.2
  rw [(logicalInvertFields _ _ _).1,(logicalInvertFields _ _ _).1]
  apply inversionPrincipal
  rcases tags with t|t|t
  · have n3:rtag r≠lit 3:=by rw [t];exact numeralNe 1 3 (by decide)
    have b:rbranch r=branchOf B i:=by
      have br:=hs.2
      simp only [t,ite_true,e] at br
      exact br
    rw [ite_eq_right (by rw [vt];exact n3),←b]
    exact (extrasOrdinary _ _ _ n7 n3).mp ends
  · have br:=hs.2
    simp only [t,show (lit 3:M)≠O from numeralNe 3 1 (by decide),numeralNe 3 2 (by decide),ite_false,ite_true,e] at br
    have b:branchOf B i=viewLeft B i:=by
      rw [branchOfExact,vt,t,ite_eq_right (show (lit 3:M)≠O from numeralNe 3 1 (by decide))]
    rw [ite_eq_left (vt.trans t),b,←br.2]
    have h:=(extrasUniversal _ _ _ t).mp ends
    rwa [br.1,absLit] at h
  · have n3:rtag r≠lit 3:=by rw [t];exact numeralNe 5 3 (by decide)
    have br:=hs.2
    simp only [t,show (lit 5:M)≠O from numeralNe 5 1 (by decide),numeralNe 5 2 (by decide),
      numeralNe 5 3 (by decide),numeralNe 5 4 (by decide),ite_false,ite_true,e] at br
    have b:branchOf B i=viewLeft B Z:=by
      rw [branchOfExact,vt,t,ite_eq_right (show (lit 5:M)≠O from numeralNe 5 1 (by decide))]
      exact negationBranchFixed _ _ v (vt.trans t)
    rw [ite_eq_right (by rw [vt];exact n3),b,←br]
    exact (extrasOrdinary _ _ _ n7 n3).mp ends

theorem localIPrincipal (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (i B p j res res0 resI:M)(hp:properCore leaf p)(v:signedValid B)
    (tags:viewTag B i=O∨viewTag B i=lit 3∨viewTag B i=lit 5)
    (h:localPoint leaf cap grow p j res res0)
    (hi:localPoint leaf cap grow p i resI res0)
    (pr:iPrincipal B (getRule res)):
    localPoint leaf cap grow (logicalInvert i B p) j (invertResult i B res resI) (invertResult i B res0 resI) := by
  let r:=getRule res
  let r0:=getRule res0
  let ri:=getRule resI
  let n:=getNext resI
  let s:=getReceipt resI
  let q:=logicalInvert i B p
  let rr:=ruleViewM (lit 7:M) Z i Z
  have newtag:rtag rr=lit 7:=(ruleViewFields _ _ _ _).1
  have newNonUniv:rtag rr≠lit 3:=by rw [newtag];exact numeralNe 7 3 (by decide)
  have pr0:iPrincipal B r0:=(iPrincipalStable B r r0 h.2.1).mp pr
  have pri:iPrincipal B ri:=(iPrincipalStable B ri r0 hi.2.1).mpr pr0
  have rti:rtag ri=O∨rtag ri=lit 3∨rtag ri=lit 5:=((iPrincipalExact _ _).mp pri).2
  have nz:rtag ri≠Z:=by
    rcases rti with t|t|t
    · rw [t];exact Equations.nz _
    · rw [t];exact numeralNe 3 0 (by decide)
    · rw [t];exact numeralNe 5 0 (by decide)
  have n4:rtag ri≠lit 4:=by
    rcases rti with t|t|t
    · rw [t];exact numeralNe 1 4 (by decide)
    · rw [t];exact numeralNe 3 4 (by decide)
    · rw [t];exact numeralNe 5 4 (by decide)
  have d:=pointSelected leaf cap grow p i resI res0 hi nz
  have hc:properCore leaf n:=d.1
  have hq:=properInvertIntro leaf i B p hp v tags
  have hc':properCore leaf (logicalInvert i B n):=properInvertIntro leaf i B n hc v tags
  have cl:=capInvertDominates cap leaf i B p hq
  have cm:=capMaxMono cap p i q j cl.1 (leTrans cl.2 (capMaxLeft _ _ _))
  have ile:i≤ₚat1 grow (capMax cap q j):=leTrans cl.2 (growCap grow gg cap q j)
  have nc:coreCap cap n≤ₚat1 grow (capMax cap q j):=leTrans d.2.2.2.2.2.1
    (leTrans (capAfterCeil _ _ gg _ _ _) (gg.monotone _ _ cm))
  have newcap:=capLogicalInvert cap leaf i B n (at1 grow (capMax cap q j)) hc' ile nc (branchNonresource _ _ v (invertTagNZ _ _ tags))
  have info:ReceiptInfo s (ordM p) (appendM (ordM n) (consN Z Z)) (receiptBoundAt cap grow q j rr):=by
    have e:=promoteReceipt d.2.2.2.2.1 (receiptBoundAtMono cap grow gg p i ri q j rr cm (fun t=>False.elim (newNonUniv t)))
    rw [debtOrdinary _ _ n4] at e
    exact e
  have endsub:=iPrincipalSequent i B p ri n v pri hi.1 d.2.2.2.1
  change localPoint leaf cap grow q j
    (resultM (at3 iRulePR i B r) (logicalInvert i B n) s)
    (resultM (at3 iRulePR i B r0) (logicalInvert i B n) s)
  rw [iRuleExact,ite_eq_left pr,iRuleExact,ite_eq_left pr0]
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  have tr:rtag rr=lit 7:=(ruleViewFields _ _ _ _).1
  have nr4:rtag rr≠lit 4:=by rw [tr];exact numeralNe 7 4 (by decide)
  have nr6:rtag rr≠lit 6:=by rw [tr];exact numeralNe 7 6 (by decide)
  refine ⟨tagAccessShape _ _ _ tr,stableRefl rr,⟨fun t=>False.elim (nr4 t),fun t=>False.elim (nr6 t)⟩,?_⟩
  intro _
  refine ⟨hc',?_,?_,(extrasAccess _ _ _ tr).mpr endsub,?_,?_,fun _=>rfl⟩
  · rw [(logicalInvertFields _ _ _).2.2.1,(logicalInvertFields _ _ _).2.2.1];exact d.2.1
  · rw [(logicalInvertFields _ _ _).2.2.2,(logicalInvertFields _ _ _).2.2.2];exact leR _
  · rw [debtOrdinary _ _ nr4]
    exact iReceipt _ _ _ _ _ _ info
  · unfold capAfter
    rw [ite_eq_right (by rw [tr];exact numeralNe 7 3 (by decide))]
    exact newcap
#print axioms localIPrincipal
end PALogic.Spec.PA.Signed.Preproof

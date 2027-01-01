import OrdinalAnalysisAdaptersPAClockReflection436.ProperELocalPass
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

theorem localEHigh (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (p j res res0 res1:M)(hp:properCore leaf p)
    (h:localPoint leaf cap grow p j res res0)
    (h0:localPoint leaf cap grow p Z res0 res0)
    (h1:localPoint leaf cap grow p O res1 res0)
    (high:eHighCut (getRule res)):
    localPoint leaf cap grow (eliminate p) j (elimResult res res0 res1) (elimResult res0 res0 res1) := by
  let r:=getRule res
  let r0:=getRule res0
  let r1:=getRule res1
  let n:=getNext res
  let n0:=getNext res0
  let n1:=getNext res1
  let s:=getReceipt res
  let q:=eliminate p
  let A:=rprincipal r
  let rr:=ruleViewM (lit 7:M) Z Z Z
  have newtag:rtag rr=lit 7:=(ruleViewFields _ _ _ _).1
  have newNonUniv:rtag rr≠lit 3:=by rw [newtag];exact numeralNe 7 3 (by decide)
  have hh:rtag r=lit 6∧cutRank A≠Z:=(eCutTestExact _).mp high
  have t:=hh.1
  have hhigh0:eHighCut r0:=(eHighStable r r0 h.2.1).mp high
  have hhigh1:eHighCut r1:=(eHighStable r1 r0 h1.2.1).mpr hhigh0
  have t0:rtag r0=lit 6:=((eCutTestExact _).mp hhigh0).1
  have t1:rtag r1=lit 6:=((eCutTestExact _).mp hhigh1).1
  have nz:rtag r≠Z:=by rw [t];exact numeralNe 6 0 (by decide)
  have nz0:rtag r0≠Z:=by rw [t0];exact numeralNe 6 0 (by decide)
  have nz1:rtag r1≠Z:=by rw [t1];exact numeralNe 6 0 (by decide)
  have nt7:rtag r≠lit 7:=by rw [t];exact numeralNe 6 7 (by decide)
  have nt71:rtag r1≠lit 7:=by rw [t1];exact numeralNe 6 7 (by decide)
  have pe0:rprincipal r0=A:=(h.2.1.2.1 nz nt7).symm
  have pe1:rprincipal r1=A:=(h1.2.1.2.1 nz1 nt71).trans pe0
  have sh: signedValid A∧cutRank A≤ₚcutM p∧rbranch r=cond j (flipM A) A:=(tagCutShape _ _ _ t).mp h.1
  have sh0: rbranch r0=flipM A:=by
    have e:=((tagCutShape _ _ _ t0).mp h0.1).2.2
    rw [condZ,pe0] at e;exact e
  have sh1:rbranch r1=A:=by
    have e:=((tagCutShape _ _ _ t1).mp h1.1).2.2
    rw [condNZ (show (O:M)≠Z from Equations.nz _),pe1] at e;exact e
  have d:=pointSelected leaf cap grow p j res res0 h nz
  have d0:=pointSelected leaf cap grow p Z res0 res0 h0 nz0
  have d1:=pointSelected leaf cap grow p O res1 res0 h1 nz1
  have eq:ordM n0=ordM n1:=(d1.2.2.2.2.2.2 (by rw [t1];exact numeralNe 6 3 (by decide))).symm
  have eqj:ordM n=ordM n0:=d.2.2.2.2.2.2 (by rw [t];exact numeralNe 6 3 (by decide))
  have b0:unaryIntro (flipM A) (endM p) (endM n0):=by
    have h':=(extrasOrdinary r0 (endM p) (endM n0)
      (by rw [t0];exact numeralNe 6 7 (by decide)) (by rw [t0];exact numeralNe 6 3 (by decide))).mp d0.2.2.2.1
    rwa [sh0] at h'
  have b1:unaryIntro A (endM p) (endM n1):=by
    have h':=(extrasOrdinary r1 (endM p) (endM n1)
      (by rw [t1];exact numeralNe 6 7 (by decide)) (by rw [t1];exact numeralNe 6 3 (by decide))).mp d1.2.2.2.1
    rwa [sh1] at h'
  have caple:=coreCapElimDominates cap leaf p hp
  have capmono:=capMaxMono cap p j q j caple (capMaxRight _ _ _)
  have capz:=capZeroOne cap p q j caple
  have info:ReceiptInfo s (ordM p) (appendM (ordM n0) (consN Z Z)) (receiptBoundAt cap grow q j rr):=by
    have e:=promoteReceipt d.2.2.2.2.1 (receiptBoundAtMono cap grow gg p j r q j rr capmono (fun t=>False.elim (newNonUniv t)))
    rw [debtOrdinary _ _ (by rw [t];exact numeralNe 6 4 (by decide)),eqj] at e
    exact e
  have hv:validM (ordM n0)=O:=(properCoreFields _ _ d0.1).1
  have pay:=eHighCutDispatch r p n n0 n1 s (receiptBoundAt cap grow q j rr) high sh.1 b0 b1 sh.2.1
    d0.2.1 d1.2.1 info eq hv (receiptBoundAtTwo cap grow q j rr)
  have rr0:eRule r=rr:=pay.1
  have rr0':eRule r0=rr:=by unfold eRule rr;rw [eRuleExact,ite_eq_left hhigh0]
  have next:ePred r n n0 n1=eCutOrient A n0 n1:=by rw [ePredExact,ite_eq_left high]
  have next0:ePred r0 n0 n0 n1=eCutOrient A n0 n1:=by
    rw [ePredExact,ite_eq_left hhigh0,pe0]
  have hc:properCore leaf (eCutOrient A n0 n1):=properECut leaf A n0 n1 d0.1 d1.1 sh.1 hh.2 eq
  have capc:=capECut cap leaf A n0 n1 _ d0.1 d1.1 sh.1 hh.2 eq
    (leTrans d0.2.2.2.2.2.1 (leTrans (capAfterCeil cap grow gg p Z r0) (gg.monotone _ _ capz.1)))
    (leTrans d1.2.2.2.2.2.1 (leTrans (capAfterCeil cap grow gg p O r1) (gg.monotone _ _ capz.2)))
  change localPoint leaf cap grow q j
    (resultM (eRule r) (ePred r n n0 n1) (eStep r n n0 s))
    (resultM (eRule r0) (ePred r0 n0 n0 n1) (eStep r0 n0 n0 (getReceipt res0)))
  rw [rr0,rr0',next,next0]
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  have tr:rtag rr=lit 7:=(ruleViewFields _ _ _ _).1
  have nr4:rtag rr≠lit 4:=by rw [tr];exact numeralNe 7 4 (by decide)
  have nr6:rtag rr≠lit 6:=by rw [tr];exact numeralNe 7 6 (by decide)
  refine ⟨tagAccessShape _ _ _ tr,stableRefl rr,
    ⟨fun t=>False.elim (nr4 t),fun t=>False.elim (nr6 t)⟩,?_⟩
  intro _
  rw [next] at pay
  refine ⟨hc,pay.2.2.1,?_,(extrasAccess _ _ _ tr).mpr pay.2.1,?_,(by unfold capAfter;rw [ite_eq_right (by rw [tr];exact numeralNe 7 3 (by decide))];exact capc),fun _=>rfl⟩
  · change accM _≤ₚaccM (at1 eliminatePR p)
    rw [(eliminateFields _).2.2.2]
    exact accBitLe _ _ hc
  · rw [debtOrdinary _ _ nr4]
    exact pay.2.2.2

theorem localE (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (p j res res0 res1:M)(hp:properCore leaf p)
    (h:localPoint leaf cap grow p j res res0)
    (h0:localPoint leaf cap grow p Z res0 res0)
    (h1:localPoint leaf cap grow p O res1 res0):
    localPoint leaf cap grow (eliminate p) j (elimResult res res0 res1) (elimResult res0 res0 res1) := by
  by_cases hh:eHighCut (getRule res)
  · exact localEHigh _ _ _ gg _ _ _ _ _ hp h h0 h1 hh
  · exact localEPass _ _ _ gg _ _ _ _ _ hp h hh
#print axioms localEHigh
#print axioms localE
end PALogic.Spec.PA.Signed.Preproof

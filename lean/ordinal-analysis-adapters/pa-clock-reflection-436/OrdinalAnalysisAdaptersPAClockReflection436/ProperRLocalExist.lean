import OrdinalAnalysisAdaptersPAClockReflection436.ProperRLocalUnary
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed BeeperPA.Ordinal.Coding.Model Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA.LiteralDiagonal.StepDown (ReceiptInfo)
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

theorem localRExist (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (A l p j res res0 res1:M)(hl:properCore leaf l)(hp:properCore leaf p)
    (v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (mesh:validM (appendM (ordM l) (ordM p))=O)
    (h:localPoint leaf cap grow p j res res0)
    (h0:localPoint leaf cap grow p Z res0 res0)
    (h1:localPoint leaf cap grow p O res1 res0)
    (pr:rPrincipal A (getRule res))(t4:rtag (getRule res)=lit 4):
    localPoint leaf cap grow (logicalReduceM A l p) j (reduceResult A l j res res0 res1)
      (reduceResult A l Z res0 res0 res1) := by
  let r:=getRule res
  let r0:=getRule res0
  let r1:=getRule res1
  let n:=getNext res
  let n0:=getNext res0
  let n1:=getNext res1
  let s:=getReceipt res
  let i:=rwitness r
  let b:=viewLeft A i
  let C:=flipM b
  let q:=logicalReduceM A l p
  let rr:=cutView C j
  have newtag:rtag rr=lit 6:=(ruleViewFields _ _ _ _).1
  have newNonUniv:rtag rr≠lit 3:=by rw [newtag];exact numeralNe 6 3 (by decide)
  let rr0:=cutView C Z
  have pr0:rPrincipal A r0:=(rPrincipalStable A r r0 h.2.1).mp pr
  have pr1:rPrincipal A r1:=(rPrincipalStable A r1 r0 h1.2.1).mpr pr0
  have t0:rtag r0=lit 4:=h.2.1.1.symm.trans t4
  have t1:rtag r1=lit 4:=h1.2.1.1.trans t0
  have nz:rtag r≠Z:=by rw [t4];exact numeralNe 4 0 (by decide)
  have nz0:rtag r0≠Z:=by rw [t0];exact numeralNe 4 0 (by decide)
  have nz1:rtag r1≠Z:=by rw [t1];exact numeralNe 4 0 (by decide)
  have n30:rtag r0≠lit 3:=by rw [t0];exact numeralNe 4 3 (by decide)
  have n31:rtag r1≠lit 3:=by rw [t1];exact numeralNe 4 3 (by decide)
  have n70:rtag r0≠lit 7:=by rw [t0];exact numeralNe 4 7 (by decide)
  have n71:rtag r1≠lit 7:=by rw [t1];exact numeralNe 4 7 (by decide)
  have wi0:rwitness r0=i:=(h.2.1.2.2.1 t4).symm
  have wi1:rwitness r1=i:=(h1.2.1.2.2.1 t1).trans wi0
  have ep0:rprincipal r0=A:=((rPrincipalExact _ _).mp pr0).1
  have ep1:rprincipal r1=A:=((rPrincipalExact _ _).mp pr1).1
  have d:=pointSelected leaf cap grow p j res res0 h nz
  have d0:=pointSelected leaf cap grow p Z res0 res0 h0 nz0
  have d1:=pointSelected leaf cap grow p O res1 res0 h1 nz1
  have qh:=properReduceIntro leaf A l p hl hp v degree tags mesh
  have cl:=capReduceDominates cap leaf A l p qh
  have cm:=capMaxMono cap p j q j cl.1 (capMaxRight _ _ _)
  have cz:=capZeroOne cap p q j cl.1
  have capL:coreCap cap l≤ₚat1 grow (capMax cap q j):=leTrans cl.2 (growCap _ gg _ _ _)
  have capN0:coreCap cap n0≤ₚat1 grow (capMax cap q j):=leTrans d0.2.2.2.2.2.1
    (leTrans (capAfterCeil _ _ gg _ _ _) (gg.monotone _ _ cz.1))
  have capN1:coreCap cap n1≤ₚat1 grow (capMax cap q j):=leTrans d1.2.2.2.2.2.1
    (leTrans (capAfterCeil _ _ gg _ _ _) (gg.monotone _ _ cz.2))
  have iBound:i≤ₚat1 grow (capMax cap q j):=leTrans (h.2.2.1.1 t4) (leTrans cl.1 (growCap _ gg _ _ _))
  have eqj:ordM n=ordM n0:=d.2.2.2.2.2.2 (by rw [t4];exact numeralNe 4 3 (by decide))
  have eq:ordM n0=ordM n1:=(d1.2.2.2.2.2.2 n31).symm
  have info:ReceiptInfo s (ordM p) (appendM (appendM (ordM n0) (consN Z Z)) (consN Z Z)) (receiptBoundAt cap grow q j rr):=by
    have e:=promoteReceipt d.2.2.2.2.1 (receiptBoundAtMono cap grow gg p j r q j rr cm (fun t=>False.elim (newNonUniv t)))
    rw [debtExist _ _ t4,eqj] at e
    exact e
  have b0:rbranch r0=memLit i:=by
    have e:=((tagLogicalShape _ _ _ nz0 (by rw [t0];exact numeralNe 4 6 (by decide)) n70).mp h0.1).2
    simp only [t0,show (lit 4:M)≠O from numeralNe 4 1 (by decide),numeralNe 4 2 (by decide),
      numeralNe 4 3 (by decide),ite_false,ite_true,condZ,wi0] at e
    exact e
  have b1:rbranch r1=b:=by
    have e:=((tagLogicalShape _ _ _ nz1 (by rw [t1];exact numeralNe 4 6 (by decide)) n71).mp h1.1).2
    simp only [t1,show (lit 4:M)≠O from numeralNe 4 1 (by decide),numeralNe 4 2 (by decide),
      numeralNe 4 3 (by decide),ite_false,ite_true,condNZ (show (O:M)≠Z from Equations.nz _),wi1,ep1] at e
    exact e
  have ends0:unaryIntro (memLit i) (endM p) (endM n0):=by
    have e:=(extrasOrdinary _ _ _ n70 n30).mp d0.2.2.2.1
    rwa [b0] at e
  have ends1:unaryIntro b (endM p) (endM n1):=by
    have e:=(extrasOrdinary _ _ _ n71 n31).mp d1.2.2.2.1
    rwa [b1] at e
  have m:=rExistMatch A p j r v pr t4 h.1
  have nv0:validM (ordM n0)=O:=(properCoreFields _ _ d0.1).1
  have nn0:ordM n0≠Z:=properOrdinalNZ _ _ d0.1
  have pay:=rExistDispatch A l p r n n0 n1 j s (receiptBoundAt cap grow q j rr) pr t4
    m.matching m.inv m.lower ends0 ends1 d0.2.1 d1.2.1 info eq mesh nv0 nn0
  have rEq:at3 rRulePR A r j=rr:=by
    change at3 rRulePR A r j=ruleViewM (lit 6) C Z (cond j (flipM C) C)
    rw [pay.1,condAsIf]
    change ruleViewM (lit 6) (flipM b) Z (if j=Z then b else flipM b)=_
    rw [show flipM C=b from flipInvolution _ m.lower.1]
  have rEq0:at3 rRulePR A r0 Z=rr0:=by
    change at3 rRulePR A r0 Z=ruleViewM (lit 6) C Z (cond Z (flipM C) C)
    rw [rRuleExact,ite_eq_left pr0,rLowerFormulaExact,ite_eq_left t0,wi0,condZ,ite_eq_left rfl]
  have next:rPred A l r n n0 n1 j=if j=Z then rMatrixChild A l n1 else rResourceChild i A l n0:=by
    rw [rPredExact,ite_eq_left pr,ite_eq_left t4]
  have next0:rPred A l r0 n0 n0 n1 Z=rMatrixChild A l n1:=by
    rw [rPredExact,ite_eq_left pr0,ite_eq_left t0,ite_eq_left rfl]
  obtain ⟨mc,plusValid⟩:=meshChildOfStepTwo _ _ _ _ _ info mesh nv0
  have mc1:validM (appendM (ordM l) (ordM n1))=O:=eq ▸ mc
  have good0:properCore leaf (rResourceChild i A l n0):=properResourceCut leaf i A l n0
    hl d0.1 v degree tags m.inv mc
  have good1:properCore leaf (rMatrixChild A l n1):=properMatrixCut leaf A l n1 hl d1.1 v degree tags mc1
  have cap0:=capResourceChild cap leaf i A l n0 _ hl d0.1 v degree tags m.inv mc iBound capL capN0
    (branchNonresource _ _ (flipValid _ v) (by rw [m.inv];exact numeralNe 3 0 (by decide)))
  have cap1:=capMatrixChild cap leaf A l n1 _ hl d1.1 v degree tags mc1 capL capN1
  have v1:validM (appendM (ordM (logicalReduceM A l n1)) (consN Z Z))=O:=by
    rw [(logicalReduceFields _ _ _).2.1,←eq];exact plusValid
  change localPoint leaf cap grow q j
    (resultM (at3 rRulePR A r j) (rPred A l r n n0 n1 j) (at2 rStepPR l s))
    (resultM (at3 rRulePR A r0 Z) (rPred A l r0 n0 n0 n1 Z) (at2 rStepPR l (getReceipt res0)))
  rw [rEq,rEq0,next,next0]
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  have f:rtag rr=lit 6∧rprincipal rr=C∧rwitness rr=Z∧rbranch rr=cond j (flipM C) C:=ruleViewFields _ _ _ _
  have f0:rtag rr0=lit 6∧rprincipal rr0=C∧rwitness rr0=Z∧rbranch rr0=cond Z (flipM C) C:=ruleViewFields _ _ _ _
  have tr:=f.1
  have nr4:rtag rr≠lit 4:=by rw [tr];exact numeralNe 6 4 (by decide)
  have nr3:rtag rr≠lit 3:=by rw [tr];exact numeralNe 6 3 (by decide)
  have nr7:rtag rr≠lit 7:=by rw [tr];exact numeralNe 6 7 (by decide)
  have shape:ruleShape q j rr:=by
    apply (tagCutShape _ _ _ tr).mpr
    rw [f.2.1,f.2.2.2]
    exact ⟨flipValid _ m.lower.1,pay.2.2.1,rfl⟩
  have stable:stableRule rr rr0:=by
    unfold stableRule
    rw [f.1,f0.1,f.2.1,f0.2.1]
    exact ⟨rfl,fun _ _=>rfl,fun t=>False.elim (numeralNe 6 4 (by decide) t),
      fun t=>False.elim (t.elim (numeralNe 6 2 (by decide)) (numeralNe 6 5 (by decide)))⟩
  have resource:resourceRule cap q rr:=by
    unfold resourceRule
    rw [tr,f.2.1]
    change (lit 6=lit 4 → rwitness rr≤ₚcoreCap cap q)∧(lit 6=lit 6 → cutResourceIndex (flipM (viewLeft A (rwitness r)))≤ₚcoreCap cap q)
    rw [m.resourceZero]
    exact ⟨fun t=>False.elim (numeralNe 6 4 (by decide) t),fun _=>leZ _⟩
  refine ⟨shape,stable,resource,?_⟩
  intro _
  rw [next] at pay
  have good:properCore leaf (if j=Z then rMatrixChild A l n1 else rResourceChild i A l n0):=by split <;> assumption
  have capc:coreCap cap (if j=Z then rMatrixChild A l n1 else rResourceChild i A l n0)≤ₚcapAfter cap grow q j rr:=by
    unfold capAfter
    rw [ite_eq_right nr3]
    split <;> assumption
  refine ⟨good,pay.2.2.2.1,?_,?_,?_,capc,?_⟩
  · rw [(logicalReduceFields _ _ _).2.2.2]
    exact accBitLe _ _ good
  · apply (extrasOrdinary _ _ _ nr7 nr3).mpr
    rw [f.2.2.2,condAsIf]
    rw [show flipM C=b from flipInvolution _ m.lower.1]
    exact pay.2.1
  · rw [debtOrdinary _ _ nr4];exact pay.2.2.2.2
  · intro _
    by_cases z:j=Z
    · rw [ite_eq_left z]
    · rw [ite_eq_right z,rResourceOrdinal i A l n0 Z nv0 nn0 mc,rMatrixOrdinal A l n1 v1,
        (logicalReduceFields _ _ _).2.1,(logicalReduceFields _ _ _).2.1,eq]

theorem localR (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (A l p j res res0 res1:M)(hl:properCore leaf l)(hp:properCore leaf p)
    (v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (mesh:validM (appendM (ordM l) (ordM p))=O)
    (h:localPoint leaf cap grow p j res res0)
    (h0:localPoint leaf cap grow p Z res0 res0)
    (h1:localPoint leaf cap grow p O res1 res0):
    localPoint leaf cap grow (logicalReduceM A l p) j (reduceResult A l j res res0 res1)
      (reduceResult A l Z res0 res0 res1) := by
  by_cases pr:rPrincipal A (getRule res)
  · by_cases t:rtag (getRule res)=lit 4
    · exact localRExist _ _ _ gg _ _ _ _ _ _ _ hl hp v degree tags mesh h h0 h1 pr t
    · exact localRUnary _ _ _ gg _ _ _ _ _ _ _ hl hp v degree tags mesh h pr t
  · exact localRPass _ _ _ gg _ _ _ _ _ _ _ hl hp v degree tags mesh h pr

#print axioms localRExist
#print axioms localR
end PALogic.Spec.PA.Signed.Preproof

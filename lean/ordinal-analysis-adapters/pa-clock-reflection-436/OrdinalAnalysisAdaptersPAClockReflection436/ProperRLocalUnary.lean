import OrdinalAnalysisAdaptersPAClockReflection436.ProperRMatching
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

theorem condAsIf (j a b:M):cond j a b=if j=Z then a else b := by
  by_cases h:j=Z
  · rw [h,condZ,ite_eq_left rfl]
  · rw [condNZ h,ite_eq_right h]

theorem localRUnary (leaf cap grow:PR 1)(gg:GrowLaw (M:=M) grow)
    (A l p j res res0 res1:M)(hl:properCore leaf l)(hp:properCore leaf p)
    (v:signedValid A)(degree:Z<ₚcutRank A)
    (tags:viewTag A Z=lit 2∨viewTag A Z=lit 4∨viewTag A Z=lit 5)
    (mesh:validM (appendM (ordM l) (ordM p))=O)
    (h:localPoint leaf cap grow p j res res0)
    (pr:rPrincipal A (getRule res))(nt4:rtag (getRule res)≠lit 4):
    localPoint leaf cap grow (logicalReduceM A l p) j (reduceResult A l j res res0 res1)
      (reduceResult A l Z res0 res0 res1) := by
  let r:=getRule res
  let r0:=getRule res0
  let n:=getNext res
  let n0:=getNext res0
  let n1:=getNext res1
  let s:=getReceipt res
  let b:=rbranch r
  let i:=at2 rInversionIndexPR A r
  let q:=logicalReduceM A l p
  let rr:=cutView b j
  have newtag:rtag rr=lit 6:=(ruleViewFields _ _ _ _).1
  have newNonUniv:rtag rr≠lit 3:=by rw [newtag];exact numeralNe 6 3 (by decide)
  let rr0:=cutView b Z
  have pr0:rPrincipal A r0:=(rPrincipalStable A r r0 h.2.1).mp pr
  have nt40:rtag r0≠lit 4:=fun t=>nt4 (h.2.1.1.trans t)
  have ts:rtag r=lit 2∨rtag r=lit 5:=by
    rcases ((rPrincipalExact _ _).mp pr).2 with t|t|t
    · exact .inl t
    · exact False.elim (nt4 t)
    · exact .inr t
  have nz:rtag r≠Z:=by rcases ts with t|t <;> rw [t];exact numeralNe 2 0 (by decide);exact numeralNe 5 0 (by decide)
  have n3:rtag r≠lit 3:=by rcases ts with t|t <;> rw [t];exact numeralNe 2 3 (by decide);exact numeralNe 5 3 (by decide)
  have n7:rtag r≠lit 7:=by rcases ts with t|t <;> rw [t];exact numeralNe 2 7 (by decide);exact numeralNe 5 7 (by decide)
  have bEq:rbranch r0=b:=(h.2.1.2.2.2 ts).symm
  have m:=rUnaryMatch A p j r v pr nt4 h.1
  have d:=pointSelected leaf cap grow p j res res0 h nz
  have hn:properCore leaf n:=d.1
  have nv:validM (ordM n)=O:=(properCoreFields _ _ hn).1
  have nn:ordM n≠Z:=properOrdinalNZ _ _ hn
  have eq:ordM n=ordM n0:=d.2.2.2.2.2.2 n3
  have qh:=properReduceIntro leaf A l p hl hp v degree tags mesh
  have cl:=capReduceDominates cap leaf A l p qh
  have cm:=capMaxMono cap p j q j cl.1 (capMaxRight _ _ _)
  have capL:coreCap cap l≤ₚat1 grow (capMax cap q j):=leTrans cl.2 (growCap _ gg _ _ _)
  have capN:coreCap cap n≤ₚat1 grow (capMax cap q j):=leTrans d.2.2.2.2.2.1
    (leTrans (capAfterCeil _ _ gg _ _ _) (gg.monotone _ _ cm))
  have hi:i≤ₚat1 grow (capMax cap q j):=leTrans m.indexSmall (leTrans (capPositive _ _) (growCap _ gg _ _ _))
  have info:ReceiptInfo s (ordM p) (appendM (ordM n) (consN Z Z)) (receiptBoundAt cap grow q j rr):=by
    have e:=promoteReceipt d.2.2.2.2.1 (receiptBoundAtMono cap grow gg p j r q j rr cm (fun t=>False.elim (newNonUniv t)))
    rw [debtOrdinary _ _ nt4] at e
    exact e
  have ends:unaryIntro b (endM p) (endM n):=(extrasOrdinary _ _ _ n7 n3).mp d.2.2.2.1
  have pay:=rUnaryDispatch A l p r n n0 n1 j s (receiptBoundAt cap grow q j rr)
    pr nt4 m.matching m.notUniv m.lower ends d.2.1 info mesh nv nn
  have rEq:at3 rRulePR A r j=rr:=by
    change at3 rRulePR A r j=ruleViewM (lit 6) b Z (cond j (flipM b) b)
    rw [pay.1,condAsIf]
  have rEq0:at3 rRulePR A r0 Z=rr0:=by
    change at3 rRulePR A r0 Z=ruleViewM (lit 6) b Z (cond Z (flipM b) b)
    rw [rRuleExact,ite_eq_left pr0,rLowerFormulaExact,ite_eq_right nt40,bEq,condZ,ite_eq_left rfl]
  have next:rPred A l r n n0 n1 j=rUnaryChild i A l n j:=by rw [rPredExact,ite_eq_left pr,ite_eq_right nt4]
  have next0:rPred A l r0 n0 n0 n1 Z=rUnaryChild (at2 rInversionIndexPR A r0) A l n0 Z:=by
    rw [rPredExact,ite_eq_left pr0,ite_eq_right nt40]
  have mc:=meshChildOfStep _ _ _ _ _ info mesh nv
  have nv0:validM (ordM n0)=O:=eq ▸ nv
  have nn0:ordM n0≠Z:=eq ▸ nn
  have mc0:validM (appendM (ordM l) (ordM n0))=O:=eq ▸ mc
  have good:properCore leaf (rUnaryChild i A l n j):=properUnaryChild leaf i A l n j hl hn v degree tags m.inv mc
  have cb:=capUnaryChild cap leaf i A l n j (at1 grow (capMax cap q j)) hl hn v degree tags m.inv mc
    hi capL capN (branchNonresource _ _ (flipValid _ v) (invertTagNZ _ _ m.inv))
  change localPoint leaf cap grow q j
    (resultM (at3 rRulePR A r j) (rPred A l r n n0 n1 j) (at2 rStepPR l s))
    (resultM (at3 rRulePR A r0 Z) (rPred A l r0 n0 n0 n1 Z) (at2 rStepPR l (getReceipt res0)))
  rw [rEq,rEq0,next,next0]
  apply (pointView _ _ _ _ _ _ _ _ _ _ _).mpr
  have f:rtag rr=lit 6∧rprincipal rr=b∧rwitness rr=Z∧rbranch rr=cond j (flipM b) b:=ruleViewFields _ _ _ _
  have f0:rtag rr0=lit 6∧rprincipal rr0=b∧rwitness rr0=Z∧rbranch rr0=cond Z (flipM b) b:=ruleViewFields _ _ _ _
  have tr:rtag rr=lit 6:=f.1
  have nr4:rtag rr≠lit 4:=by rw [tr];exact numeralNe 6 4 (by decide)
  have nr3:rtag rr≠lit 3:=by rw [tr];exact numeralNe 6 3 (by decide)
  have nr7:rtag rr≠lit 7:=by rw [tr];exact numeralNe 6 7 (by decide)
  have shape:ruleShape q j rr:=by
    apply (tagCutShape _ _ _ tr).mpr
    rw [f.2.1,f.2.2.2]
    exact ⟨m.lower.1,pay.2.2.1,rfl⟩
  have stable:stableRule rr rr0:=by
    unfold stableRule
    rw [f.1,f0.1,f.2.1,f0.2.1]
    exact ⟨rfl,fun _ _=>rfl,fun t=>False.elim (numeralNe 6 4 (by decide) t),
      fun t=>False.elim (t.elim (numeralNe 6 2 (by decide)) (numeralNe 6 5 (by decide)))⟩
  have resource:resourceRule cap q rr:=by
    unfold resourceRule
    rw [tr,f.2.1]
    change (lit 6=lit 4 → rwitness rr≤ₚcoreCap cap q)∧(lit 6=lit 6 → cutResourceIndex (rbranch r)≤ₚcoreCap cap q)
    rw [m.resourceZero]
    exact ⟨fun t=>False.elim (numeralNe 6 4 (by decide) t),fun _=>leZ _⟩
  refine ⟨shape,stable,resource,?_⟩
  intro _
  rw [next] at pay
  refine ⟨good,pay.2.2.2.1,?_,?_,?_,?_,?_⟩
  · rw [(logicalReduceFields _ _ _).2.2.2]
    exact accBitLe _ _ good
  · apply (extrasOrdinary _ _ _ nr7 nr3).mpr
    rw [f.2.2.2,condAsIf]
    exact pay.2.1
  · rw [debtOrdinary _ _ nr4]
    exact pay.2.2.2.2
  · unfold capAfter
    rw [ite_eq_right nr3]
    exact cb
  · intro _
    rw [rUnaryChildOrdinal i A l n j Z nv nn mc,
      rUnaryChildOrdinal (at2 rInversionIndexPR A r0) A l n0 Z Z nv0 nn0 mc0,
      (logicalReduceFields _ _ _).2.1,(logicalReduceFields _ _ _).2.1,eq]
#print axioms localRUnary
end PALogic.Spec.PA.Signed.Preproof

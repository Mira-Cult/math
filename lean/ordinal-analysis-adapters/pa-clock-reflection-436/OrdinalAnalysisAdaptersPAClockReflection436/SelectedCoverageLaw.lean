import OrdinalAnalysisAdaptersPAClockReflection436.SelectedReplyBudget
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)
private theorem litLeModel (a b:Nat)(h:a≤b):(lit a:M)≤ₚlit b:=by
  induction h with
  |refl=>exact leR _
  |step _ ih=>exact leTrans ih (leStep _)
private theorem logicalBelowSix (t:M)(h:LogicalTag t):t<ₚlit 6:=by
  rcases h with h|h|h|h|h
  · rw [h];exact litLeModel 2 6 (by decide)
  · rw [h];exact litLeModel 3 6 (by decide)
  · rw [h];exact litLeModel 4 6 (by decide)
  · rw [h];exact litLeModel 5 6 (by decide)
  · rw [h];exact litLeModel 6 6 (by decide)
theorem selectedLogicalRoster (L:CoreLeafOps)(f n p w k:M)
    (h:LogicalTag (rtag (selectedRule L (pairN f n) p w k))):
    at4 (selectedRosterPR L) (pairN f n) p w k=
      consN (at2 goalMarkNextPR (sourceMark L (pairN f n) p w k) (markerArg L (pairN f n) p w k)) w:=by
  rw [selectedRosterExact,ite_eq_right (logicalTagNZ _ h),ite_eq_left (logicalBelowSix _ h)]
theorem selectedNonlogicalRoster (L:CoreLeafOps)(f n p w k:M)
    (h:rtag (selectedRule L (pairN f n) p w k)=lit 6∨rtag (selectedRule L (pairN f n) p w k)=lit 7):
    at4 (selectedRosterPR L) (pairN f n) p w k=w:=by
  rw [selectedRosterExact]
  rcases h with h|h
  · rw [h,ite_eq_right (show (lit 6:M)≠Z from litNe 6 0 (by decide)),ite_eq_right (notLT _)]
  · rw [h,ite_eq_right (show (lit 7:M)≠Z from litNe 7 0 (by decide)),ite_eq_right (show ¬ (lit 7:M)<ₚlit 6 from fun e=>notLT (lit 7:M) (leTrans e (show (lit 6:M)≤ₚlit 7 from leStep _)))]

private theorem choiceOnLogical (L:CoreLeafOps)(f n p w k:M)(_h:LogicalTag (rtag (sourceView0 L p))):
    (rtag (sourceView0 L p)=lit 4→selectedReply L (pairN f n) p w k≠Z)∧
    (rtag (sourceView0 L p)=lit 5→selectedReply L (pairN f n) p w k=Z)∧
    ((rtag (sourceView0 L p)=lit 1∨rtag (sourceView0 L p)=lit 3)→
      selectedReply L (pairN f n) p w k=at1 goalMarkChoicePR (sourceMark L (pairN f n) p w k)):=by
  rw [selectedReplyExact]
  refine ⟨?_,?_,?_⟩
  · intro e;rw [e,ite_eq_right (litNe 4 1 (by decide)),ite_eq_right (litNe 4 3 (by decide)),ite_eq_left rfl]
    exact Equations.nz _
  · intro e;rw [e,ite_eq_right (litNe 5 1 (by decide)),ite_eq_right (litNe 5 3 (by decide)),ite_eq_right (litNe 5 4 (by decide)),ite_eq_right (litNe 5 6 (by decide))]
  · intro e;rcases e with e|e
    · rw [e,ite_eq_left rfl]
    · rw [e,ite_eq_right (litNe 3 1 (by decide)),ite_eq_left rfl]

theorem selectedCoverage (L:CoreLeafOps)(f n p w k l child:M)
    (cover:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O)
    (ns:at2 successRosterPR w (successKey (pairN f n) w k)≠O)
    (cut:cutM p=Z)
    (hk:k≤ₚl)(ha:markerArg L (pairN f n) p w k≤ₚl)
    (shape0:ruleShape p Z (sourceView0 L p))
    (shape:ruleShape p (selectedReply L (pairN f n) p w k) (selectedRule L (pairN f n) p w k))
    (stable:stableRule (selectedRule L (pairN f n) p w k) (sourceView0 L p))
    (subset:withExtras (ruleExtras (selectedRule L (pairN f n) p w k)) (endM p) (endM child)):
    at2 coveragePR (endM child)
      (candidateKey (pairN f n) (at4 (selectedRosterPR L) (pairN f n) p w k) l (endM child))=O:=by
  let q:=pairN f n
  let r:=selectedRule L q p w k
  let r0:=sourceView0 L p
  let j:=selectedReply L q p w k
  let i:=markerArg L q p w k
  have nz:rtag r0≠Z:=ruleShapeNZ _ _ _ _ _ _ _ cover shape0
  have nz':rtag r≠Z:=fun e=>nz (stable.1.symm.trans e)
  rcases ruleShapeTags _ _ _ shape nz' with hL|h6|h7
  · have hL0:LogicalTag (rtag r0):=stable.1 ▸ hL
    have info:=logicalMarkerInfo L f n p w k cover shape0 hL0
    have eq:rprincipal r=rprincipal r0:=stable.2.1 nz' (logicalTagNot7 _ hL)
    have arg: i= if rtag r=lit 2 then at2 rInversionIndexPR (rprincipal r) r
      else if rtag r=lit 4 then rwitness r else j:=markerArgExact _ _ _ _ _
    have ch:=choiceOnLogical L f n p w k hL0
    have br:rbranch r=childOf (rprincipal r) i:=logicalBranchRead p j r i shape hL
      (fun h=>ch.1 (stable.1.symm.trans h)) (fun h=>ch.2.1 (stable.1.symm.trans h)) arg
    have hs:logicalShape p r0:=ruleLogicalShape _ _ _ shape0 hL0
    have live:at1 goalMarkKindPR (sourceMark L q p w k)≠Z:=by rw [info.2.2.2.1];exact nz
    have choose:(at1 goalMarkKindPR (sourceMark L q p w k)=lit 1∨at1 goalMarkKindPR (sourceMark L q p w k)=lit 3)→
        i=at1 goalMarkChoicePR (sourceMark L q p w k):=by
      intro h
      rw [info.2.2.2.1] at h
      have h':rtag r=lit 1∨rtag r=lit 3:=stable.1.symm ▸ h
      rcases h' with h1|h3
      · rw [h1,ite_eq_right (litNe 1 2 (by decide)),ite_eq_right (litNe 1 4 (by decide))] at arg
        exact arg.trans (ch.2.2 h)
      · rw [h3,ite_eq_right (litNe 3 2 (by decide)),ite_eq_right (litNe 3 4 (by decide))] at arg
        exact arg.trans (ch.2.2 h)
    have sub:∀b:M,member b (endM child)→member b (endM p)∨b=childOf (rprincipal r0) i∨F b=lit 3:=by
      intro b hb
      by_cases h3:rtag r=lit 3
      · have H:subSeq (endM child) (consN (absLit (rwitness r)) (consN (rbranch r) (endM p))):=(extrasUniversal _ _ _ h3).mp subset
        rcases (memberCons _ _ _).mp (H _ hb) with e|e
        · right;right;rw [←e];unfold absLit;rw [fstPair]
        · rcases (memberCons _ _ _).mp e with e|e
          · exact .inr (.inl (e.symm.trans (br.trans (congrArg (fun x=>childOf x i) eq))))
          · exact .inl e
      · have H:unaryIntro (rbranch r) (endM p) (endM child):=(extrasOrdinary _ _ _ (logicalTagNot7 _ hL) h3).mp subset
        rcases (memberCons _ _ _).mp (H _ hb) with e|e
        · exact .inr (.inl (e.symm.trans (br.trans (congrArg (fun x=>childOf x i) eq))))
        · exact .inl e
    rw [selectedLogicalRoster L f n p w k hL]
    exact coverageLogicStep _ _ _ _ _ _ _ _ _ cover hs.2.1 info.2.2.2.2.1 info.2.2.2.2.2 ns hk ha live choose sub
  · have h60:rtag r0=lit 6:=stable.1.symm.trans h6
    have eq:rprincipal r=rprincipal r0:=stable.2.1 nz' (by rw [h6];exact litNe 6 7 (by decide))
    have cshape: signedValid (rprincipal r)∧cutRank (rprincipal r)≤ₚcutM p∧rbranch r=cond j (flipM (rprincipal r)) (rprincipal r):=by
      unfold ruleShape at shape
      rw [ite_eq_right nz',ite_eq_right (by rw [h6];exact litNe 6 7 (by decide)),ite_eq_left h6] at shape
      exact shape
    have zr:cutRank (rprincipal r)=Z:=by
      rw [cut] at cshape
      rcases casesZS (cutRank (rprincipal r)) with z|⟨a,e⟩
      · exact z
      · rw [e] at cshape;exact False.elim (noSuccZ _ cshape.2.1)
    have ar:=cutRankZeroShape _ cshape.1 zr
    have jEq:j=at1 cutChoicePR (rprincipal r):=by
      unfold j q
      rw [selectedReplyExact,h60,ite_eq_right (litNe 6 1 (by decide)),ite_eq_right (litNe 6 3 (by decide)),ite_eq_right (litNe 6 4 (by decide)),ite_eq_left rfl,eq]
    have br:rbranch r=at1 cutBranchPR (rprincipal r):=by
      rw [cshape.2.2,cutBranchExact,←jEq]
      rcases cutChoiceBit (rprincipal r) with z|o
      · have e:j=Z:=jEq.trans z
        rw [e,condZ,ite_eq_right (show (Z:M)≠O from fun h=>Equations.nz _ h.symm)]
      · have e:j=O:=jEq.trans o
        rw [e,condNZ (show (O:M)≠Z from Equations.nz _),ite_eq_left rfl]
    have add:Covered (pairN f n) w l (rbranch r):=by rw [br];exact cutBranchCovered _ _ _ _ ar
    have sub:∀b:M,member b (endM child)→member b (endM p)∨b=rbranch r∨F b=lit 3:=by
      intro b hb
      have H:unaryIntro (rbranch r) (endM p) (endM child):=(extrasOrdinary _ _ _ (fun e=>litNe 6 7 (by decide) (h6.symm.trans e)) (fun e=>litNe 6 3 (by decide) (h6.symm.trans e))).mp subset
      rcases (memberCons _ _ _).mp (H _ hb) with e|e
      · exact .inr (.inl e.symm)
      · exact .inl e
    rw [selectedNonlogicalRoster L f n p w k (.inl h6)]
    exact coverageOrdinaryStep _ _ _ _ _ _ _ cover hk add sub
  · rw [selectedNonlogicalRoster L f n p w k (.inr h7)]
    apply (coverageExact _ _ _ _).mpr
    intro a ha
    have H:= (extrasAccess _ _ _ h7).mp subset
    exact coveredMono _ _ _ _ _ _ ((coverageExact _ _ _ _).mp cover _ (H _ ha)) hk (fun _ hm=>hm)

#print axioms selectedCoverage
end PALogic.Spec.PA.Signed.FalsePlan

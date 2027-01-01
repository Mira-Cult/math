import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualUnconditionalFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.FiniteClassRuntimeProof
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GCourseViewSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IndexViewBits
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open Abstract
open Aperture.Code Aperture.Bridge
variable {I : Index} (C : CoherentTags I) (e : Encoding I) (G : GreatestTag I)
variable (S : ImmediateSuccessors C) (wf : WellFounded (@beforeTag I))
variable (q : Nat→Nat→Nat) (hq : HasTagCover C q) (P : PRIndexPresentation I)
variable (bits : IndexViewBits P) {g : Nat}

local notation "R" => test P.cmp
local notation "sys" => actualOccurrences C q g R e S hq

include bits
theorem actualIndexCompareAgreement (i j : Nat) (hi : I.valid i=true) (hj : I.valid j=true) :
    R i j=beforeNumeral I i j := cmpProgramExact P bits i j hi hj

/-- The pure generated-stage course table interprets every legal countable
raw term using the **actual** generated package. All operation premises
are discharged by the literal selected field proof and class induction. -/
theorem actualFiniteClassRuntime (v : IndexView g [] []) (r : IndexViewRep C P q v) :
    FiniteClassRuntime C wf e G g sys (lookupCourseStep v).term := by
  obtain ⟨hb,ht,hm,hc,hi⟩:=r
  have hm' : MaskRep (validNumeral I) v.mask.term := by
    intro a k hk
    unfold validNumeral
    rw [←validProgramExact P bits a]
    exact hm a k hk
  obtain ⟨d,hd,hr⟩:=hi I.top G.valid v.top.term ht
  obtain ⟨o,hd',hu⟩:=generatedActualOccurrence v.mask v.cmp hm' hc (v.lookup.app v.top) hd hr
  have ho : ∀ j,(sys).contains o j := by
    intro j
    have top : o.tag.val=I.top:=by change o.d.tag=I.top; rw [hd']; exact hd.tag
    rcases G.max j.val j.property with h|h
    · exact .inl (Subtype.ext (top.trans h.symm))
    · exact .inr (by change I.before j.val o.tag.val=true; rw [top];exact h)
  have hcmp : TagCompareRep sys v.cmp.term := by
    intro b j bk jk hbk hjk
    have he:=cmpProgramExact P bits b.val j.val b.property j.property
    change NumRep (if I.before b.val j.val = true then 1 else 0) _
    rw [←he]
    exact hc b.val j.val bk jk hbk hjk
  unfold lookupCourseStep
  exact finiteClassRuntimeOfFields C wf e G sys (actualGeneratedFields C e S q hq wf R (actualIndexCompareAgreement P bits))
    (actualGeneratedHighPack C e S q hq wf R (actualIndexCompareAgreement P bits))
    (actualGeneratedLift C e S q hq wf R (actualIndexCompareAgreement P bits))
    v.cmp hcmp (fun _=>rfl) (generatedPackage (v.lookup.app v.top) v.mask v.cmp) o hu ho

include wf hq
/-- Full selected semantic preservation of one pure collapse stage. -/
theorem actualPureTCourseRep (cw : WellFounded (@countableBefore I)) (x : Tm g [] [] IndexTy)
    (r : IndexViewRep C P q (IndexView.unpack x)) :
    IndexViewRep (collapseCoherent C e S G) (collapsePresentation e P) (collapseCover C q)
      (IndexView.unpack (pureTCourse x)) :=
  pureTCourseRep C e P G S wf cw q hq x sys r bits.cmp
    (actualFiniteClassRuntime C e G S wf q hq P bits _ r)

#print axioms actualFiniteClassRuntime
#print axioms actualPureTCourseRep
end NativeLongAsk.IterativeCollapseTerms

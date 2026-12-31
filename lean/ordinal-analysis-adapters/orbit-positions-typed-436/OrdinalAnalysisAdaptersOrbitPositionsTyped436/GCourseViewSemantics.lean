import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IndexViewRepresentation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependIndexTreeRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CollapsedLookupProofs
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DynamicCollapseSemantics
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open ClassicalBuchholz.GeneralNumeric
open Abstract
open Aperture.Bridge Aperture.Code
open OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat}

theorem prependOneViewRep {I : Index} (C : CoherentTags I) (e : Encoding I) (P : PRIndexPresentation I)
    (h : I.bottom=1) (htop : I.top=0) (q : Nat→Nat→Nat) (v : IndexView g [] [])
    (r : IndexViewRep C P q v) (bit : ∀ a,unary P.valid a=0∨unary P.valid a=1) :
    IndexViewRep (normalizedPrependCoherent C e) (prependNormalizedPresentation e P) (prependCover q)
      (prependOneView v) := by
  obtain ⟨hb,ht,hm,hc,hi⟩:=r
  refine ⟨?_,?_,?_,?_,prependOneViewTreeRep C e P h q v hi hm hc bit⟩
  · change NumRep prependBottom (cn (g:=g) (Δ:=[]) (Γ:=[]) prependBottom).term
    rw [cnTerm]
    exact canonicalNumRep _
  · change NumRep (swapCode (prependIndex I).top) (cn (g:=g) (Δ:=[]) (Γ:=[]) 0).term
    rw [prependTopEq]
    simp only [shiftTag,htop,h,show (0:Nat)≠1 by decide,ite_false,cnTerm]
    exact canonicalNumRep 0
  · rw [normalizedPrependPresentationMask e P h]
    exact prependMaskRep v P.valid P.cmp hm hc
  · rw [normalizedPrependPresentationCmp e P h]
    exact prependCmpRep v P.valid P.cmp hm hc

theorem collapseViewCourseRep {I : Index} (C : CoherentTags I) (e : Encoding I) (P : PRIndexPresentation I)
    (G : GreatestTag I) (S : ImmediateSuccessors C) (wf : WellFounded (@beforeTag I))
    (cw : WellFounded (@countableBefore I)) (q : Nat→Nat→Nat) (hq : HasTagCover C q) (v : IndexView g [] [])
    (sys : RawOccurrences (Tags I) beforeTag g) (r : IndexViewRep C P q v)
    (bit : ∀ a b,test P.cmp a b=0∨test P.cmp a b=1)
    (hruntime : FiniteClassRuntime C wf e G g sys (lookupCourseStep v).term) :
    IndexViewRep (collapseCoherent C e S G) (collapsePresentation e P) (collapseCover C q)
      (collapseIndexViewCourse v) := by
  obtain ⟨hb,ht,hm,hc,hi⟩:=r
  have mask:=dynamicMaskRep v P.valid P.cmp I.bottom hb hm hc
  have raw:=rawCollapsedCmpRep v P.valid P.cmp hm hc
  have cmp:=cmpFnSpecialize (General.pad .cmp .mask) (dynamicCollapsedMask v) (rawCollapsedCmp v)
    (collapsedValid P.cmp P.valid I.bottom) (collapsedRawCmp P.cmp) mask raw
  refine ⟨?_,?_,mask,?_,collapsedLookupCourseRep P C wf e G S q hq cw g sys v hruntime hi hc bit hb ht⟩
  · change NumRep 1 (cn (g:=g) (Δ:=[]) (Γ:=[]) 1).term
    rw [cnTerm]
    exact canonicalNumRep 1
  · change NumRep 0 (cn (g:=g) (Δ:=[]) (Γ:=[]) 0).term
    rw [cnTerm]
    exact canonicalNumRep 0
  · simpa [collapseIndexViewCourse,collapseIndexView,collapsePresentation,paddedPresentation,specialize] using cmp

theorem pureTCourseRep {I : Index} (C : CoherentTags I) (e : Encoding I) (P : PRIndexPresentation I)
    (G : GreatestTag I) (S : ImmediateSuccessors C) (wf : WellFounded (@beforeTag I))
    (cw : WellFounded (@countableBefore I)) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
    (x : Tm g [] [] IndexTy) (sys : RawOccurrences (Tags I) beforeTag g)
    (r : IndexViewRep C P q (IndexView.unpack x))
    (bit : ∀ a b,test P.cmp a b=0∨test P.cmp a b=1)
    (hruntime : FiniteClassRuntime C wf e G g sys (lookupCourseStep (IndexView.unpack x)).term) :
    IndexViewRep (collapseCoherent C e S G) (collapsePresentation e P) (collapseCover C q)
      (IndexView.unpack (pureTCourse x)) :=
  indexUnpackPackRep _ _ _ _ (collapseViewCourseRep C e P G S wf cw q hq _ sys r bit hruntime)

#print axioms prependOneViewRep
#print axioms collapseViewCourseRep
#print axioms pureTCourseRep
end NativeLongAsk.IterativeCollapseTerms

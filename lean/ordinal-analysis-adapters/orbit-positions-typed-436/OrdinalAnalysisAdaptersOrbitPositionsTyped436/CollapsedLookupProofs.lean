import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CollapsedLookupCourse
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedCoherence
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawShapeCountable
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open Abstract
open ParameterFreeReaders.Buchholz (code uncode code_uncode uncode_code)
open ClassicalBuchholz.GeneralNumeric
open Aperture.Bridge Aperture.Code
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes

/-- Exact remaining row-runtime bridge for the literal finite course
compiler at bottom class. The theorem below composes it with the
independently checked shape and all selected numerical operations. -/
def FiniteClassRuntime {I : Index} (C : CoherentTags I) (wf : WellFounded (@beforeTag I))
    (e : Encoding I) (G : GreatestTag I) (g : Nat) (sys : RawOccurrences (Tags I) beforeTag g)
    (step : Term) : Prop :=
  ∀ a : CountablePosition I,∀ n,NumRep (code a.val) n→
    STree wf sys ⟨I.bottom,C.bottomValid⟩ (interpRaw C wf e G ⟨I.bottom,C.bottomValid⟩ a.val)
      (rawCourseAt L rawLZero step n)

theorem rawDecorateZeroSub (f : Nat→Term) : rawDecorateZero.sub f=rawDecorateZero := by
  simp only [rawDecorateZero,Term.sub,rawJLeafSub,rawSuccSub]
  rfl
theorem rawDecorateHighSub (f : Nat→Term) : rawDecorateHigh.sub f=rawDecorateHigh := by
  simp only [rawDecorateHigh,Term.sub,rawDecorateZeroSub]
theorem rawDecorateSuccSub (branch : Term) (f : Nat→Term) :
    (rawDecorateSucc branch).sub f=rawDecorateSucc (branch.sub f) := by
  simp only [rawDecorateSucc,Term.sub,rawDecorateSuccResultSub,termSubLift]
  rfl
theorem rawDecorateNumSub (branch cover cmp : Term) (f : Nat→Term) :
    (rawDecorateNum branch cover cmp).sub f=rawDecorateNum (branch.sub f) (cover.sub f) (cmp.sub f) := by
  simp only [rawDecorateNum,Term.sub,rawDecorateNumResultSub,termSubLift]
  rfl
theorem rawDecorateSub (x branch cover cmp : Term) (f : Nat→Term) :
    (rawDecorate x branch cover cmp).sub f=
      rawDecorate (x.sub f) (branch.sub f) (cover.sub f) (cmp.sub f) := by
  simp only [rawDecorate,appsSub,Term.sub,List.map_cons,List.map_nil,
    rawDecorateZeroSub,rawDecorateSuccSub,rawDecorateNumSub,rawDecorateHighSub]

theorem rawLZeroSub (f : Nat→Term) : rawLZero.sub f=rawLZero := by
  have h:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) f
  simpa only [rawLZeroTerm] using h
theorem rawCollapsedChildSub (step branch cover cmp raw : Term) (f : Nat→Term) :
    (rawCollapsedChild step branch cover cmp raw).sub f=
      rawCollapsedChild (step.sub f) (branch.sub f) (cover.sub f) (cmp.sub f) (raw.sub f) := by
  simp only [rawCollapsedChild,Term.sub,rawDecorateSub,rawCourseAtSub,rawLZeroSub]

theorem rawCollapsedChildRep {I : Index} (P : PRIndexPresentation I) (C : CoherentTags I)
    (wf : WellFounded (@beforeTag I)) (e : Encoding I) (G : GreatestTag I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
    (cw : WellFounded (@countableBefore I)) (g : Nat) (sys : RawOccurrences (Tags I) beforeTag g)
    (step branch cover cmp : Term) (hruntime : FiniteClassRuntime C wf e G g sys step)
    (hb : BranchTableSemantics C branch) (hv : CoverTableSemantics C q cover)
    (hc : CmpRep (test (ClassicalBuchholz.GeneralNumeric.comparePR P.cmp)) cmp)
    (a : CountablePosition I) (raw : Term) (hn : NumRep (code a.val) raw) :
    JRep g (canonicalDecoration C e S q cw a) (rawCollapsedChild step branch cover cmp raw) := by
  let t:=interpRaw C wf e G ⟨I.bottom,C.bottomValid⟩ a.val
  let x:=rawCourseAt L rawLZero step raw
  let h:=selectedDecorateAnswer wf g sys ⟨I.bottom,C.bottomValid⟩ P C e S q hq cw branch cover cmp hb hv hc
  have hr:=hruntime a raw hn
  have hf:=streeFold wf sys ⟨I.bottom,C.bottomValid⟩ t x hr h
  have hs:=interpCountableShape C wf e G a.val a.property.1 a.property.2
  change DecorateAnswerRep C e S q cw g (t.unroll wf) (rawDecorate x branch cover cmp) at hf
  exact decorateAnswerApply hf a hs raw hn

theorem rawIdRep : MaskRep id (.lam CN (.var 0)) := by
  intro n t ht
  obtain ⟨v,hv,rv⟩:=ht
  exact numRepPrefix (silentTrans (silentAppR hv (.lam _ _)) (silentBeta CN (.var 0) rv.1))
    ⟨v,.refl _,rv⟩

theorem rawCollapsedRootChildRun (step branch cover cmp bottom top t v : Term) (h : Silent t v) (hv : Value v) :
    Silent (.app (.lam CN (rawCollapsedChild (step.ren (·+1)) (branch.ren (·+1)) (cover.ren (·+1))
      (cmp.ren (·+1)) (rawTopChildCode (bottom.ren (·+1)) (top.ren (·+1)) (.var 0)))) t)
      (rawCollapsedChild step branch cover cmp (rawTopChildCode bottom top v)) := by
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  have e:=silentBeta CN (rawCollapsedChild (step.ren (·+1)) (branch.ren (·+1)) (cover.ren (·+1))
    (cmp.ren (·+1)) (rawTopChildCode (bottom.ren (·+1)) (top.ren (·+1)) (.var 0))) hv
  unfold Term.plug at e
  simp only [rawCollapsedChildSub,rawTopChildCodeSub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawCollapsedRootRep {I : Index} (C : CoherentTags I) (e : Encoding I) (G : GreatestTag I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (cw : WellFounded (@countableBefore I)) (g : Nat)
    (step branch cover cmp bottom top : Term) (hb : NumRep I.bottom bottom) (ht : NumRep I.top top)
    (hchild : ∀ a : CountablePosition I,∀ raw,NumRep (code a.val) raw→
      JRep g (canonicalDecoration C e S q cw a) (rawCollapsedChild step branch cover cmp raw)) :
    JRep g (canonicalTopDecoration C e S G q cw) (rawCollapsedRoot step branch cover cmp bottom top) := by
  unfold canonicalTopDecoration rawCollapsedRoot
  apply JRep.rawLimit _ _ _ (canonicalNumRep 0) rawIdRep
  intro n t ht'
  obtain ⟨v,hv,rv⟩:=ht'
  exact JRep.prefix (rawCollapsedRootChildRun step branch cover cmp bottom top t v hv rv.1)
    (hchild (topPosition C e G n) (rawTopChildCode bottom top v)
      (rawTopChildCodeRep I bottom top v n hb ht ⟨v,.refl _,rv⟩))

theorem rawCollapsedLookupRun (step branch cover cmp bottom top t v : Term)
    (h : Silent t v) (hv : Value v) :
    Silent (.app (rawCollapsedLookup step branch cover cmp bottom top) t)
      (rawChooseLazy J v (rawCollapsedRoot step branch cover cmp bottom top)
        (rawCollapsedChild step branch cover cmp (rawClosedUnary pred v))) := by
  refine silentTrans (silentAppR h (.lam _ _)) ?_
  let root:=rawCollapsedRoot step branch cover cmp bottom top
  have e:=silentBeta CN (rawChooseLazy J (.var 0) (root.ren (·+1))
    (rawCollapsedChild (step.ren (·+1)) (branch.ren (·+1)) (cover.ren (·+1))
      (cmp.ren (·+1)) (rawClosedUnary pred (.var 0)))) hv
  unfold Term.plug at e
  simp only [rawChooseSub,rawCollapsedChildSub,rawClosedUnarySub,Term.sub,termSubRen,termSubId] at e
  exact e

theorem rawCollapsedLookupRep {I : Index} (C : CoherentTags I) (e : Encoding I) (G : GreatestTag I)
    (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (cw : WellFounded (@countableBefore I)) (g : Nat)
    (step branch cover cmp bottom top : Term) (hb : NumRep I.bottom bottom) (ht : NumRep I.top top)
    (hchild : ∀ a : CountablePosition I,∀ raw,NumRep (code a.val) raw→
      JRep g (canonicalDecoration C e S q cw a) (rawCollapsedChild step branch cover cmp raw)) :
    IndexTreeRep (collapseCoherent C e S G) (collapseCover C q) g
      (rawCollapsedLookup step branch cover cmp bottom top) := by
  intro n hn t ht'
  obtain ⟨v,hv,rv⟩:=ht'
  have nv:NumRep n v:=⟨v,.refl _,rv⟩
  have hrun:=rawCollapsedLookupRun step branch cover cmp bottom top t v hv rv.1
  have hchoose:=rawChooseLazyRun J v (rawCollapsedRoot step branch cover cmp bottom top)
    (rawCollapsedChild step branch cover cmp (rawClosedUnary pred v)) nv
  rcases collapseValidCases n hn with rfl|⟨a,ha,hca,rfl⟩
  · simp at hchoose
    refine ⟨_,canonicalTopCoherent C e S G q cw,?_⟩
    exact JRep.prefix (silentTrans hrun hchoose) (rawCollapsedRootRep C e G S q cw g step branch cover cmp bottom top hb ht hchild)
  · rw [ite_eq_right (Nat.add_one_ne_zero _)] at hchoose
    have hraw:=rawClosedUnaryRep pred v (code a+1) nv
    rw [runPred,Nat.add_sub_cancel] at hraw
    refine ⟨_,canonicalDecorationCoherent C e S G q cw ⟨a,ha,hca⟩,?_⟩
    exact JRep.prefix (silentTrans hrun hchoose) (hchild ⟨a,ha,hca⟩ (rawClosedUnary pred v) hraw)

theorem collapsedLookupCourseRep {I : Index} (P : PRIndexPresentation I) (C : CoherentTags I)
    (wf : WellFounded (@beforeTag I)) (e : Encoding I) (G : GreatestTag I) (S : ImmediateSuccessors C)
    (q : Nat→Nat→Nat) (hq : HasTagCover C q) (cw : WellFounded (@countableBefore I))
    (g : Nat) (sys : RawOccurrences (Tags I) beforeTag g) (v : IndexView g [] [])
    (hruntime : FiniteClassRuntime C wf e G g sys (lookupCourseStep v).term)
    (hi : IndexTreeRep C q g v.lookup.term)
    (hc : CmpRep (test P.cmp) v.cmp.term) (bit : ∀ a b,test P.cmp a b=0∨test P.cmp a b=1)
    (hb : NumRep I.bottom v.bottom.term) (ht : NumRep I.top v.top.term) :
    IndexTreeRep (collapseCoherent C e S G) (collapseCover C q) g (collapsedLookupCourse v).term := by
  rw [collapsedLookupCourseExact]
  let branch:=branchTable v.lookup v.cmp v.bottom
  let domains:=domainTable v.lookup v.cmp
  let cover:=coverTable v.lookup domains
  let cmp:=rawCompareFn v.cmp
  have hi':=indexTreeDescriptor hi
  have hc':=indexCmpOfPresentation P v.cmp.term hc bit
  have hbr : BranchTableSemantics C branch.term:=branchTableRep C q v.lookup v.cmp v.bottom hi' hc' hb
  have hd : DomainTableRep C domains.term:=domainTableRep C q v.lookup v.cmp hi' hc'
  have hcv : CoverTableSemantics C q cover.term:=coverTableRep C q v.lookup domains hi' hd
  have hcmp:=rawCompareFnRep v.cmp P.cmp hc
  exact rawCollapsedLookupRep C e G S q cw g (lookupCourseStep v).term branch.term cover.term cmp.term
    v.bottom.term v.top.term hb ht (rawCollapsedChildRep P C wf e G S q hq cw g sys
      (lookupCourseStep v).term branch.term cover.term cmp.term hruntime hbr hcv hcmp)

#print axioms collapsedLookupCourseRep
end NativeLongAsk.IterativeCollapseTerms

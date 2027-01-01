import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedHandlerSubstitution
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawTreeEntryGenericSub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
variable {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty}

theorem lookupCourseStepSub {s : Nat→Term} {v : IndexView g Δ Γ} {w : IndexView g Δ Γ'}
    (r : ViewSub s v w) : (lookupCourseStep v).term.sub s=(lookupCourseStep w).term := by
  unfold lookupCourseStep
  rw [finiteRawStepExact,finiteRawStepExact,rawFiniteStepSub]
  rw [r.cmp]
  rw [generatedPackageSub s (v.lookup.app v.top) v.mask v.cmp (w.lookup.app w.top) w.mask w.cmp (by simp only [Tm.app,Term.sub,r.lookup,r.top]) r.mask r.cmp]

theorem collapsedLookupCourseSub {s : Nat→Term} {v : IndexView g Δ Γ} {w : IndexView g Δ Γ'}
    (r : ViewSub s v w) : (collapsedLookupCourse v).term.sub s=(collapsedLookupCourse w).term := by
  rw [collapsedLookupCourseExact,collapsedLookupCourseExact,rawCollapsedLookupSub,lookupCourseStepSub r]
  simp only [rawBranchTableExact,rawBranchTableSub,rawCoverTableExact,rawCoverTableSub,rawDomainTableExact,rawDomainTableSub,
    rawCompareFn,cmpFnTerm,rawCmpFnSub,r.lookup,r.cmp,r.bottom,r.top]
  have hz : (zeroFn (g:=g) (Δ:=Δ) (Γ:=Γ)).term.sub s=(zeroFn (g:=g) (Δ:=Δ) (Γ:=Γ')).term := by
    change (zeroFn (g:=g) (Δ:=[]) (Γ:=[])).term.sub s=(zeroFn (g:=g) (Δ:=[]) (Γ:=[])).term
    exact closedTmSub _ _
  rw [hz]

theorem collapseIndexViewCourseSub {s : Nat→Term} {v : IndexView g Δ Γ} {w : IndexView g Δ Γ'}
    (r : ViewSub s v w) : ViewSub s (collapseIndexViewCourse v) (collapseIndexViewCourse w) := by
  have hm : (dynamicCollapsedMask v).term.sub s=(dynamicCollapsedMask w).term := by
    simp only [dynamicMaskTerm,rawDynamicMaskSub,r.mask,r.cmp,r.bottom]
  have hc : (rawCollapsedCmp v).term.sub s=(rawCollapsedCmp w).term := by
    simp only [rawCollapsedCmp,cmpFnTerm,rawCmpFnSub,r.mask,r.cmp]
  refine ⟨?_,?_,hm,?_,collapsedLookupCourseSub r⟩
  · change (cn 1 : Tm g Δ Γ CN).term.sub s=(cn 1 : Tm g Δ Γ' CN).term
    simp only [cnTerm,canonicalNumeralSub]
  · change (cn 0 : Tm g Δ Γ CN).term.sub s=(cn 0 : Tm g Δ Γ' CN).term
    simp only [cnTerm,canonicalNumeralSub]
  · change (cmpFn (General.pad .cmp .mask) (dynamicCollapsedMask v) (rawCollapsedCmp v)).term.sub s=
      (cmpFn (General.pad .cmp .mask) (dynamicCollapsedMask w) (rawCollapsedCmp w)).term
    simp only [cmpFnTerm,rawCmpFnSub,hm,hc]

theorem pureTCourseSub (s : Nat→Term) (t : Tm g Δ Γ IndexTy) (u : Tm g Δ Γ' IndexTy)
    (h : t.term.sub s=u.term) : (pureTCourse t).term.sub s=(pureTCourse u).term :=
  (collapseIndexViewCourseSub (unpackSub s t u h)).pack

theorem pureGCourseBeta (x : Tm 0 [] [] IndexTy) (hx : Value x.term) :
    Silent (.app pureGCourseClosed.term x.term) (pureTCourse (prependOneTerm x)).term := by
  let y : Tm 0 [] [IndexTy] IndexTy := Tm.var 0 rfl (indexTyG _ _)
  let body := pureTCourse (prependOneTerm y)
  have h := silentBeta IndexTy body.term hx
  change Silent (.app pureGCourseClosed.term x.term) (body.term.plug x.term) at h
  have he : body.term.plug x.term=(pureTCourse (prependOneTerm x)).term := by
    unfold body Term.plug
    exact pureTCourseSub _ _ _ (prependOneTermSub _ y x rfl)
  rw [he] at h
  exact h

#print axioms pureGCourseBeta
end NativeLongAsk.IterativeCollapseTerms

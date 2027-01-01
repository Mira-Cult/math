import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GCourseViewSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PrependLookupSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCoverSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DynamicCollapseSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping
open NativeLongAsk.ParametricPR NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ Γ' : List Ty}

theorem rawMaskFnSub (p : Expr 1) (v c : Term) (s : Nat→Term) :
    (rawMaskFn p v c).sub s=rawMaskFn p (v.sub s) (c.sub s) := by
  unfold rawMaskFn
  simp only [Term.sub,rawCompileSub,termSubLift,Term.upSub]

theorem rawCmpFnSub (p : Expr 2) (v c : Term) (s : Nat→Term) :
    (rawCmpFn p v c).sub s=rawCmpFn p (v.sub s) (c.sub s) := by
  unfold rawCmpFn
  simp only [Term.sub,rawCompileSub,termSubLift]
  congr 3
  funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i

theorem rawDynamicMaskSub (v c b : Term) (s : Nat→Term) :
    (rawDynamicMask v c b).sub s=rawDynamicMask (v.sub s) (c.sub s) (b.sub s) := by
  unfold rawDynamicMask
  simp only [Term.sub,rawCompileSub,termSubLift]
  congr 2
  funext i
  exact Fin.cases rfl (fun j=>by simp only [Fin.cases_succ,termSubLift]) i

theorem rawPrependLookupSub (g : Nat) (m l : Term) (s : Nat→Term) :
    (rawPrependLookup g m l).sub s=rawPrependLookup g (m.sub s) (l.sub s) := by
  unfold rawPrependLookup
  simp only [Term.sub,rawChooseSub,rawJLeafSub,rawEqZeroSub,rawPrependDecorationSub,rawUnshiftSub,termSubLift,canonicalNumeralSub,Term.upSub]

theorem rawDomainTableSub (g : Nat) (i c : Term) (s : Nat→Term) :
    (rawDomainTable g i c).sub s=rawDomainTable g (i.sub s) (c.sub s) := by
  unfold rawDomainTable
  simp only [Term.sub,rawCourseAtSub,rawDomainEmpty,rawPairCN,rawPairSub,canonicalNumeralSub,termSubLift,rawDomainStepSub,Term.upSub]

theorem rawBranchTableSub (g : Nat) (i c b : Term) (s : Nat→Term) :
    (rawBranchTable g i c b).sub s=rawBranchTable g (i.sub s) (c.sub s) (b.sub s) := by
  unfold rawBranchTable
  simp only [Term.sub,rawCourseAtSub,rawZeroBranch,canonicalNumeralSub,termSubLift,rawBranchStepSub,rawDomainTableSub,Term.upSub]

theorem rawCoverTableSub (g : Nat) (i d : Term) (s : Nat→Term) :
    (rawCoverTable g i d).sub s=rawCoverTable g (i.sub s) (d.sub s) := by
  unfold rawCoverTable
  simp only [Term.sub,rawCourseAtSub,canonicalNumeralSub,termSubLift,rawCoverStepSub,Term.upSub]

theorem rawCollapsedRootSub (st br cv cp b t : Term) (s : Nat→Term) :
    (rawCollapsedRoot st br cv cp b t).sub s=
     rawCollapsedRoot (st.sub s) (br.sub s) (cv.sub s) (cp.sub s) (b.sub s) (t.sub s) := by
  simp only [rawCollapsedRoot,rawJLimitSub,canonicalNumeralSub,Term.sub,rawCollapsedChildSub,rawTopChildCodeSub,termSubLift,Term.upSub]

theorem rawCollapsedLookupSub (st br cv cp b t : Term) (s : Nat→Term) :
    (rawCollapsedLookup st br cv cp b t).sub s=
     rawCollapsedLookup (st.sub s) (br.sub s) (cv.sub s) (cp.sub s) (b.sub s) (t.sub s) := by
  simp only [rawCollapsedLookup,Term.sub,rawChooseSub,rawCollapsedRootSub,rawCollapsedChildSub,rawClosedUnarySub,termSubLift,Term.upSub]

structure ViewSub (s : Nat→Term) (v : IndexView g Δ Γ) (w : IndexView g Δ Γ') : Prop where
  bottom : v.bottom.term.sub s=w.bottom.term
  top : v.top.term.sub s=w.top.term
  mask : v.mask.term.sub s=w.mask.term
  cmp : v.cmp.term.sub s=w.cmp.term
  lookup : v.lookup.term.sub s=w.lookup.term

theorem ViewSub.pack {s : Nat→Term} {v : IndexView g Δ Γ} {w : IndexView g Δ Γ'} (r : ViewSub s v w) :
    v.pack.term.sub s=w.pack.term := by
  simp only [indexPackTerm,rawRecordSub,List.map_cons,List.map_nil,r.bottom,r.top,r.mask,r.cmp,r.lookup]

theorem unpackSub (s : Nat→Term) (t : Tm g Δ Γ IndexTy) (u : Tm g Δ Γ' IndexTy) (h : t.term.sub s=u.term) :
    ViewSub s (IndexView.unpack t) (IndexView.unpack u) := by
  constructor <;> simp only [indexUnpackBottom,indexUnpackTop,indexUnpackMask,indexUnpackCmp,indexUnpackLookup,
    rawProjectSub _ _ 4 _ _ (by decide : 4<IndexFields.length),rawProjectSub _ _ 3 _ _ (by decide : 3<IndexFields.length),
    rawProjectSub _ _ 2 _ _ (by decide : 2<IndexFields.length),rawProjectSub _ _ 1 _ _ (by decide : 1<IndexFields.length),
    rawProjectSub _ _ 0 _ _ (by decide : 0<IndexFields.length),h]

theorem prependOneViewSub {s : Nat→Term} {v : IndexView g Δ Γ} {w : IndexView g Δ Γ'} (r : ViewSub s v w) :
    ViewSub s (prependOneView v) (prependOneView w) := by
  have mask : (prependOneView v).mask.term.sub s=(prependOneView w).mask.term := by
    change (maskFn (General.prependTopValid .mask 1) v.mask v.cmp).term.sub s=_
    change _=(maskFn (General.prependTopValid .mask 1) w.mask w.cmp).term
    simp only [maskFnTerm,rawMaskFnSub,r.mask,r.cmp]
  have cmp : (prependOneView v).cmp.term.sub s=(prependOneView w).cmp.term := by
    change (cmpFn (General.prependTopCmp .cmp .mask 1) v.mask v.cmp).term.sub s=_
    change _=(cmpFn (General.prependTopCmp .cmp .mask 1) w.mask w.cmp).term
    simp only [cmpFnTerm,rawCmpFnSub,r.mask,r.cmp]
  refine ⟨?_,?_,mask,cmp,?_⟩
  · change (cn prependBottom : Tm g Δ Γ CN).term.sub s=(cn prependBottom : Tm g Δ Γ' CN).term
    simp only [cnTerm,canonicalNumeralSub]
  · change (cn 0 : Tm g Δ Γ CN).term.sub s=(cn 0 : Tm g Δ Γ' CN).term
    simp only [cnTerm,canonicalNumeralSub]
  · rw [rawPrependLookupExact,rawPrependLookupExact,rawPrependLookupSub,mask,r.lookup]

theorem prependOneTermSub (s : Nat→Term) (t : Tm g Δ Γ IndexTy) (u : Tm g Δ Γ' IndexTy) (h : t.term.sub s=u.term) :
    (prependOneTerm t).term.sub s=(prependOneTerm u).term :=
  (prependOneViewSub (unpackSub s t u h)).pack

#print axioms prependOneTermSub
end NativeLongAsk.IterativeCollapseTerms

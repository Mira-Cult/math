import OrdinalAnalysisAdaptersPAClockReflection436.ProperRLocalExist
import OrdinalAnalysisAdaptersPAClockReflection436.ProperILocalPrincipal
import OrdinalAnalysisAdaptersPAClockReflection436.ProperELocalCut
import OrdinalAnalysisAdaptersPAClockReflection436.ProperCutLocal
import OrdinalAnalysisAdaptersPAClockReflection436.SheetScan
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- Only source tag-7 families require a supplied local proof. All
finite proper structural nodes, including R/E/I and their exact
successor debt receipts, are derived by the theorem below. -/
def SourceLeafLocal (L:CoreLeafOps)(leaf cap grow:PR 1):Prop:=
  ∀ q j:M, properCore leaf q → tM q=lit 7 → at1 leaf q=O →
    localPoint leaf cap grow q j (resultM (at2 L.rule q j) (at2 L.next q j) (at2 L.receipt q j))
      (resultM (at2 L.rule q Z) (at2 L.next q Z) (at2 L.receipt q Z))

/-- The induction predicate is a literal finite Boolean scan of
the actual numerical sheet, not unrestricted quantified induction
over a family of proof-theoretic interpretations. -/
def localSheetPR (L:CoreLeafOps)(leaf cap grow:PR 1):PR 2:=
  ltIf (.proj 1) (.proj 0) (constant 1)
    (eqIf (one (properCorePR leaf) (.proj 0)) (constant 1)
      (sheetEvery L (localPointPR leaf cap grow)) (constant 1))

theorem localSheetExact (L:CoreLeafOps)(leaf cap grow:PR 1)(q N:M)(hN:O≤ₚN):
    at2 (localSheetPR L leaf cap grow) q N=O↔
    (q≤ₚN → properCore leaf q → ∀ j, j≤ₚN →
      localPoint leaf cap grow q j (fixedCell L N q j) (fixedCell L N q Z)) := by
  unfold localSheetPR at2
  by_cases h:q≤ₚN
  · rw [ltIfNo _ _ _ _ _ (by simp only [Equations.proj];exact h)]
    rw [eqIfE',oneE,Equations.proj,constE]
    change (if properCore leaf q then at2 (sheetEvery L (localPointPR leaf cap grow)) q N else (O:M))=O↔_
    by_cases hp:properCore leaf q
    · rw [ite_eq_left hp,sheetEveryExact _ _ _ _ hN]
      exact ⟨fun e _ _ j hj=>(localPointExact _ _ _ _ _ _ _ _).mp (e j hj),
        fun e j hj=>(localPointExact _ _ _ _ _ _ _ _).mpr (e h hp j hj)⟩
    · rw [ite_eq_right hp]
      exact ⟨fun _ _ e=>False.elim (hp e),fun _=>rfl⟩
  · have lt:N<ₚq:=(leOrLt _ _).resolve_left h
    rw [ltIfYes _ _ _ _ _ (by simp only [Equations.proj];exact lt),constE]
    exact ⟨fun _ e=>False.elim (h e),fun _=>rfl⟩

/-- Complete structural local correctness over every admitted
finite proof code in any PRA model. Both numerical recursion
indices are bounded before invoking the actual course induction. -/
theorem localSheet (L:CoreLeafOps)(leaf cap grow:PR 1)
    (gg:GrowLaw (M:=M) grow)(source:SourceLeafLocal (M:=M) L leaf cap grow)
    (N:M)(hN:O≤ₚN):
    ∀ q j, q≤ₚN → j≤ₚN → properCore leaf q →
      localPoint leaf cap grow q j (fixedCell L N q j) (fixedCell L N q Z) := by
  have H:∀ q, at2 (localSheetPR L leaf cap grow) q N=O := by
    apply strongBool
    intro q ih
    apply (localSheetExact L leaf cap grow q N hN).mpr
    intro hq hp j hj
    have prev (p:M)(lt:p<ₚq)(ok:properCore leaf p)(k:M)(hk:k≤ₚN):
        localPoint leaf cap grow p k (fixedCell L N p k) (fixedCell L N p Z) :=
      (localSheetExact L leaf cap grow p N hN).mp (ih p lt) (leTrans (leTrans (leStep _) lt) hq) ok k hk
    cases properCoreRead leaf q hp with
    | resource t _ _ =>
      exact localResource L leaf cap grow N q j hp t
    | acc t _ _ _ _ =>
      exact localAcc L leaf cap grow N q j hp t gg
    | cut t _ _ _ _ _ _ _ =>
      exact localCut L leaf cap grow N q j hp t gg
    | invert t earlier hp0 v tags eq =>
      have ub:uM q≤ₚN:=leTrans (invertAuxLe q eq) hq
      have h:=prev (lM q) earlier hp0 j hj
      have hu:=prev (lM q) earlier hp0 (uM q) ub
      rw [fixedCellInvert L N q j t earlier ub hj,
        fixedCellInvert L N q Z t earlier ub (leZ _)]
      by_cases pr:iPrincipal (dM q) (getRule (fixedCell L N (lM q) j))
      · have pr0:= (iPrincipalStable (dM q) _ _ h.2.1).mp pr
        rw [iPickExact,ite_eq_left pr,iPickExact,ite_eq_left pr0]
        have e:=localIPrincipal leaf cap grow gg (uM q) (dM q) (lM q) j
          (fixedCell L N (lM q) j) (fixedCell L N (lM q) Z) (fixedCell L N (lM q) (uM q)) hp0 v tags h hu pr
        rw [←eq] at e
        exact e
      · have pr0:¬iPrincipal (dM q) (getRule (fixedCell L N (lM q) Z)) :=
          fun e=>pr ((iPrincipalStable (dM q) _ _ h.2.1).mpr e)
        rw [iPickExact,ite_eq_right pr,iPickExact,ite_eq_right pr0]
        have e:=localIPass leaf cap grow gg (uM q) (dM q) (lM q) j
          (fixedCell L N (lM q) j) (fixedCell L N (lM q) Z) hp0 v tags h pr
        rw [←eq] at e
        exact e
    | reduce t _ earlier hl hr v deg tags mesh eq =>
      have h:=prev (rM q) earlier hr j hj
      have h0:=prev (rM q) earlier hr Z (leZ _)
      have h1:=prev (rM q) earlier hr O hN
      rw [fixedCellReduce L N q j t earlier hN hj,fixedCellReduce L N q Z t earlier hN (leZ _)]
      have e:=localR leaf cap grow gg (dM q) (lM q) (rM q) j
        (fixedCell L N (rM q) j) (fixedCell L N (rM q) Z) (fixedCell L N (rM q) O)
        hl hr v deg tags mesh h h0 h1
      rw [←eq] at e
      exact e
    | elim t earlier hp0 eq =>
      have h:=prev (lM q) earlier hp0 j hj
      have h0:=prev (lM q) earlier hp0 Z (leZ _)
      have h1:=prev (lM q) earlier hp0 O hN
      rw [fixedCellElim L N q j t earlier hN hj,fixedCellElim L N q Z t earlier hN (leZ _)]
      have e:=localE leaf cap grow gg (lM q) j (fixedCell L N (lM q) j)
        (fixedCell L N (lM q) Z) (fixedCell L N (lM q) O) hp0 h h0 h1
      rw [←eq] at e
      exact e
    | source t ok =>
      rw [fixedCellSource L N q j t,fixedCellSource L N q Z t]
      exact source q j hp t ok
  intro q j hq hj hp
  exact (localSheetExact L leaf cap grow q N hN).mp (H q) hq hp j hj

/-- Literal released Rule/Pred/Step tuple at each actual numerical
input; sheet width is code size only, never a resource cap. -/
def dispatchResult (L:CoreLeafOps)(q j:M):M:=
  resultM (at2 (coreRulePR L) q j) (at2 (corePredPR L) q j) (at2 (coreStepPR L) q j)
theorem dispatchResultRead (L:CoreLeafOps)(q j:M):dispatchResult L q j=fixedCell L (S (q⊕ₚj)) q j := by
  unfold dispatchResult
  have f:=dispatchFields L q j
  rw [f.1,f.2.1,f.2.2,resultReconstruct]

theorem actualCoreLocal (L:CoreLeafOps)(leaf cap grow:PR 1)
    (gg:GrowLaw (M:=M) grow)(source:SourceLeafLocal (M:=M) L leaf cap grow)
    (q j:M)(hp:properCore leaf q):
    localPoint leaf cap grow q j (dispatchResult L q j) (dispatchResult L q Z) := by
  let N:=S (q⊕ₚj)
  let N0:=S (q⊕ₚZ)
  have hn:O≤ₚN:=leSucc (leZ _)
  have hn0:O≤ₚN0:=leSucc (leZ _)
  have hq:q≤ₚN:=by
    have e:=leAddLeft q (leZ j)
    rw [addZ] at e
    exact leTrans e (leStep _)
  have hq0:q≤ₚN0:=by change q≤ₚS (q⊕ₚZ);rw [addZ];exact leStep _
  have hj:j≤ₚN:=by
    have e:=leAddRight (leZ q) j
    rw [addZero] at e
    exact leTrans e (leStep _)
  have co:=fixedCellCoherent L leaf N N0 hn hn0 q Z hq hq0 (leZ _) (leZ _) hp
  rw [dispatchResultRead,dispatchResultRead]
  change localPoint leaf cap grow q j (fixedCell L N q j) (fixedCell L N0 q Z)
  rw [←co]
  exact localSheet L leaf cap grow gg source N hn q j hq hj hp
theorem dispatchResultRaw (L:CoreLeafOps)(q j:M):
    dispatchResult L q j=at2 (dispatchPR L) q j := by
  unfold dispatchResult coreRulePR corePredPR coreStepPR at2
  simp only [oneE,readResultRule,readResultNext,readResultReceipt]
  exact resultReconstruct _

theorem actualCoreRawLocal (L:CoreLeafOps)(leaf cap grow:PR 1)
    (gg:GrowLaw (M:=M) grow)(source:SourceLeafLocal (M:=M) L leaf cap grow)
    (q j:M)(hp:properCore leaf q):
    localPoint leaf cap grow q j (at2 (dispatchPR L) q j) (at2 (dispatchPR L) q Z) := by
  rw [←dispatchResultRaw,←dispatchResultRaw]
  exact actualCoreLocal L leaf cap grow gg source q j hp
#print axioms actualCoreRawLocal
#print axioms localSheet
#print axioms actualCoreLocal
end PALogic.Spec.PA.Signed.Preproof

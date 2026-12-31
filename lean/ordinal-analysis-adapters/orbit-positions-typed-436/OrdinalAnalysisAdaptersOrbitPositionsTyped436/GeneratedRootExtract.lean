import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualOccurrenceRoster
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedNodeLaws
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedVector
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderFormation OrderGradedTyping NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed (MaskRep CmpRep)
open Abstract
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawExtractBody (v c a fallback : Term) : Term := rawChooseLazy L
    (.app ((rawContainsFn v c a).ren (·+2)) (.var 1)) rawLZero
    (rawChooseLazy L (rawEqZero (.var 1) (a.ren (·+2))) (rawTop (.var 0)) fallback)

theorem rawExtractShape (valid : Tm g Δ Γ ValidTy) (before : Tm g Δ Γ BeforeTy)
    (tag : Tm g Δ Γ CN) (root : Tm g Δ Γ J) (seed : Tm g Δ Γ L) (child : Tm g Δ Γ ChildTy) :
    ∃ fallback,(nodeFields valid before tag root seed child).extract.term =
      .lam CN (.lam PL (rawExtractBody valid.term before.term tag.term fallback)) := by
  let y : Tm g Δ (PL::CN::Γ) CN := (Tm.var 0 rfl (cnGraded _ _) : Tm g Δ (CN::Γ) CN).weak PL
  let p : Tm g Δ (PL::CN::Γ) PL := Tm.var 0 rfl (PLG _ _)
  refine ⟨(childExtract ((weakenPrefix child [PL,CN]).app y) y p).term,?_⟩
  change Term.lam CN (Term.lam PL (rawChooseLazy L
    (.app (((rawContainsFn valid.term before.term tag.term).ren (·+1)).ren (·+1)) (.var 1)) rawLZero
    (rawChooseLazy L (rawEqZero (.var 1) ((tag.term.ren (·+1)).ren (·+1))) (rawTop (.var 0))
      (childExtract ((weakenPrefix child [PL,CN]).app y) y p).term))) = _
  simp only [termRen_comp]
  rfl

theorem rawExtractBodySub (v c a fallback : Term) (σ : Nat→Term) :
    (Term.lam CN (.lam PL (rawExtractBody v c a fallback))).sub σ =
      .lam CN (.lam PL (rawExtractBody (v.sub σ) (c.sub σ) (a.sub σ) (fallback.sub (Term.upSub (Term.upSub σ))))) := by
  change (lams [CN,PL] (rawExtractBody v c a fallback)).sub σ = _
  rw [lamsSub]
  unfold rawExtractBody
  simp only [rawChooseSub,Term.sub,rawEqZeroSub,rawTop,rawProjectSub [.arr CN W,L] L 0 _ _ (by decide),List.length_cons,List.length_nil]
  rw [shiftedSub,shiftedSub,rawContainsFnSub]
  have h0 : rawLZero.sub (liftEnv 2 σ)=rawLZero := closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) _
  rw [h0]
  rfl

theorem rawExtractRootRun (v c a fallback k p : Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (i : Nat)
    (hp : MaskRep P v) (hr : CmpRep R c) (ha : NumRep i a) (hi : P i≠0)
    (hk : NumRep i k) (vp : Value p) :
    Silent (.app (.app (.lam CN (.lam PL (rawExtractBody v c a fallback))) k) p) (rawTop p) := by
  obtain ⟨kv,ke,kvv⟩:=hk
  refine silentTrans (telescopePending [CN,PL] [k,p] [kv,p] _ rfl (.cons ke kvv.1 (.cons (.refl _) vp .nil))) ?_
  simp only [rawChooseSub,rawEqZeroSub,rawTop,rawProjectSub [.arr CN W,L] L 0 _ _ (by decide),Term.sub,termSubRen,termSubId]
  have envShift : (fun i=>env [kv,p].reverse (i+2))=Term.var := rfl
  rw [envShift,termSubId,termSubId]
  have h0 : rawLZero.sub (env [kv,p].reverse)=rawLZero:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) _
  rw [h0]
  have h1 : NumRep 1 (.app (rawContainsFn v c a) kv) := by
    have h:=rawContainsFnRep v c a P R i hp hr ha i kv ⟨kv,.refl _,kvv⟩
    simpa [containsValue,hi] using h
  have h2 : NumRep 0 (rawEqZero kv a) := by simpa using rawEqZeroRep kv a ⟨kv,.refl _,kvv⟩ ha
  refine silentTrans (rawChooseLazyRun L _ _ _ h1) ?_
  exact rawChooseLazyRun L _ _ _ h2

theorem rawExtractRootRunPending (v c a fallback k p pv : Term) (P : Nat→Nat) (R : Nat→Nat→Nat) (i : Nat)
    (hp : MaskRep P v) (hr : CmpRep R c) (ha : NumRep i a) (hi : P i≠0)
    (hk : NumRep i k) (pe : Silent p pv) (vp : Value pv) :
    Silent (.app (.app (.lam CN (.lam PL (rawExtractBody v c a fallback))) k) p) (rawTop pv) := by
  obtain ⟨kv,ke,kvv⟩:=hk
  refine silentTrans (telescopePending [CN,PL] [k,p] [kv,pv] _ rfl (.cons ke kvv.1 (.cons pe vp .nil))) ?_
  simp only [rawChooseSub,rawEqZeroSub,rawTop,rawProjectSub [.arr CN W,L] L 0 _ _ (by decide),Term.sub,termSubRen,termSubId]
  have envShift : (fun i=>env [kv,pv].reverse (i+2))=Term.var := rfl
  rw [envShift,termSubId,termSubId]
  have h0 : rawLZero.sub (env [kv,pv].reverse)=rawLZero:=closedTmSub (lZero (g:=0) (Δ:=[]) (Γ:=[])) _
  rw [h0]
  have h1 : NumRep 1 (.app (rawContainsFn v c a) kv) := by
    have h:=rawContainsFnRep v c a P R i hp hr ha i kv ⟨kv,.refl _,kvv⟩
    simpa [containsValue,hi] using h
  have h2 : NumRep 0 (rawEqZero kv a) := by simpa using rawEqZeroRep kv a ⟨kv,.refl _,kvv⟩ ha
  refine silentTrans (rawChooseLazyRun L _ _ _ h1) ?_
  exact rawChooseLazyRun L _ _ _ h2

#print axioms rawExtractShape
#print axioms rawExtractRootRun
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseSuccSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics
variable {I : Type u} {lt : I→I→Prop} (wf : WellFounded lt) {g : Nat} (sys : RawOccurrences I lt g)
variable [DecidableEq I] [DecidableRel lt]

theorem rawCollapseRepeatAtRep (seed : ∀ j,ClassTree wf j) (F : CollapseFields wf sys seed) (b : I) (o : sys.Occ)
    (ho : sys.contains o b) (t : ClassTree wf b) (x n : Term) (k : Nat) (hn : NumRep k n)
    (hx : STree wf sys b t x) : STree wf sys b (ClassTree.repeatTree wf t k)
      (rawCollapseRepeatAt PL L (sys.package o) n x) := by
  let m:=(sys.package o)
  let z:=fieldAt L 8 m
  have rz:=F.zeroRep b o ho
  obtain ⟨zv,ze,zval,zr⟩:=(streeEq wf sys b _ _).mp rz
  have R : ∀ k,∃ v,ValueIteration (rawCollapseRepeatStep PL L m x) k zv v ∧ Value v ∧
      STree wf sys b (ClassTree.repeatTree wf t k) v := by
    intro k; induction k with
    | zero=>exact ⟨zv,.zero _ zval,zval,(streeEq wf sys b _ _).mpr ⟨zv,.refl _,zval,zr⟩⟩
    | succ k ih=>
      obtain ⟨v,iv,vv,vr⟩:=ih
      have h:=F.addRep b o ho _ _ v x vr hx
      obtain ⟨w,ew,wv,wr⟩:=(streeEq wf sys b _ _).mp h
      exact ⟨w,.succ iv (silentTrans (rawCollapseRepeatStepApply m x v vv) ew) wv,wv,
        (streeEq wf sys b _ _).mpr ⟨w,.refl _,wv,wr⟩⟩
  obtain ⟨v,iv,vval,vr⟩:=R k
  exact streePrefix wf sys b _ (numEliminateTerms hn L (.refl _) (.lam _ _) ze zval iv) vr

#print axioms rawCollapseRepeatAtRep
end NativeLongAsk.IterativeCollapseTerms.Abstract

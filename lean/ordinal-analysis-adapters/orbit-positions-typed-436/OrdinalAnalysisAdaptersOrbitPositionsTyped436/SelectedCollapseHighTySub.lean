import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighSub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem closedCNSub (s : Nat→Ty) : CN.sub s=CN:=Ty.subClosed Ty.cnClosed (fun _ h=>by omega)
theorem closedWSub (s : Nat→Ty) : W.sub s=W := by
  simp only [W,Ty.sub,mSub,Ty.upSub]
  rfl

theorem rawThunkTySub (t : Term) (s : Nat→Ty) : (rawThunkA t).tySub s=rawThunkA (t.tySub s) := by
  unfold rawThunkA
  simp only [Term.tySub,termTySubTermRen]
  rfl

theorem rawChooseTySub (A : Ty) (n z x : Term) (s : Nat→Ty) :
    (rawChooseLazy A n z x).tySub s=rawChooseLazy (A.sub s) (n.tySub s) (z.tySub s) (x.tySub s) := by
  unfold rawChooseLazy
  simp only [Term.tySub,rawThunkTySub,termTySubTermRen,Ty.sub]
  rfl

theorem diagonalStepTySub (x b : Term) (s : Nat→Ty) : (diagonalStep x b).tySub s=diagonalStep (x.tySub s) (b.tySub s) := by
  simp only [diagonalStep,Term.tySub,termTySubTermRen,closedWSub]

theorem diagonalIterTySub (n x b z : Term) (s : Nat→Ty) :
    (diagonalIter n x b z).tySub s=diagonalIter (n.tySub s) (x.tySub s) (b.tySub s) (z.tySub s) := by
  simp only [diagonalIter,Term.tySub,diagonalStepTySub,closedWSub]

theorem retainCallbackTySub (P A : Ty) (m x j p : Term) (s : Nat→Ty) :
    (retainCallback P A m x j p).tySub s=retainCallback (P.sub s) (A.sub s) (m.tySub s) (x.tySub s) (j.tySub s) (p.tySub s) := by
  simp only [retainCallback,Term.tySub,rawExtractTySub,rawWApplyTySub,termTySubTermRen]

theorem retainAtTySub (P A : Ty) (m b x j p : Term) (s : Nat→Ty) :
    (retainAt P A m b x j p).tySub s=retainAt (P.sub s) (A.sub s) (m.tySub s) (b.tySub s) (x.tySub s) (j.tySub s) (p.tySub s) := by
  simp only [retainAt,Term.tySub,rawPackageFieldTySub,retainCallbackTySub,arrowsSub,Ty.sub,List.map_cons,List.map_nil,closedCNSub]

theorem diagonalCallbackTySub (P A : Ty) (m b x j : Term) (s : Nat→Ty) :
    (diagonalCallback P A m b x j).tySub s=diagonalCallback (P.sub s) (A.sub s) (m.tySub s) (b.tySub s) (x.tySub s) (j.tySub s) := by
  simp only [diagonalCallback,Term.tySub,rawExtractTySub,rawWApplyTySub,diagonalIterTySub,rawOneWTySub,termTySubTermRen,closedCNSub]

theorem diagonalAtTySub (P A : Ty) (m b x j : Term) (s : Nat→Ty) :
    (diagonalAt P A m b x j).tySub s=diagonalAt (P.sub s) (A.sub s) (m.tySub s) (b.tySub s) (x.tySub s) (j.tySub s) := by
  simp only [diagonalAt,Term.tySub,rawPackageFieldTySub,diagonalCallbackTySub,Ty.sub,closedCNSub]

theorem rawHighAtTySub (P A : Ty) (m b x j c p : Term) (s : Nat→Ty) :
    (rawHighAt P A m b x j c p).tySub s=rawHighAt (P.sub s) (A.sub s) (m.tySub s) (b.tySub s) (x.tySub s) (j.tySub s) (c.tySub s) (p.tySub s) := by
  simp only [rawHighAt,Term.tySub,rawPackageFieldTySub,rawChooseTySub,diagonalAtTySub,retainAtTySub,Ty.sub]

#print axioms rawHighAtTySub
end NativeLongAsk.IterativeCollapseTerms

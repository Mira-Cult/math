import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseRepeatSemantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

theorem rawCollapseRepeatStepSub (P A : Ty) (m x : Term) (f : Nat→Term) :
    (rawCollapseRepeatStep P A m x).sub f=rawCollapseRepeatStep P A (m.sub f) (x.sub f) := by
  unfold rawCollapseRepeatStep
  simp only [Term.sub,rawPackageFieldSub P A _ 5 _ _ (by decide),termSubRen,Term.upSub,termRenSub]

theorem rawCollapseRepeatAtSub (P A : Ty) (m n x : Term) (f : Nat→Term) :
    (rawCollapseRepeatAt P A m n x).sub f=rawCollapseRepeatAt P A (m.sub f) (n.sub f) (x.sub f) := by
  simp only [rawCollapseRepeatAt,Term.sub,rawCollapseRepeatStepSub,rawPackageFieldSub P A _ 8 m f (by decide)]

theorem rawSuccBranchSub (P A : Ty) (m x j : Term) (f : Nat→Term) :
    (rawSuccBranch P A m x j).sub f=rawSuccBranch P A (m.sub f) (x.sub f) (j.sub f) := by
  unfold rawSuccBranch
  simp only [Term.sub,rawCollapseRepeatAtSub,rawSuccSub,termSubLift]
  rfl

theorem rawSuccBodySub (P A : Ty) (m x j : Term) (f : Nat→Term) :
    (rawSuccBody P A m x j).sub f=rawSuccBody P A (m.sub f) (x.sub f) (j.sub f) := by
  simp only [rawSuccBody,Term.sub,rawPackageFieldSub P A _ 2 m f (by decide),rawPackageFieldSub P A _ 6 m f (by decide),rawSuccBranchSub]

theorem rawSuccTySub (t : Term) (s : Nat→Ty) : (rawSucc t).tySub s=rawSucc (t.tySub s) := by
  unfold rawSucc
  simp only [Term.tySub,termTySubTermRen,termTySubLift]
  rfl

theorem rawCollapseRepeatStepTySub (P A : Ty) (m x : Term) (s : Nat→Ty) :
    (rawCollapseRepeatStep P A m x).tySub s=rawCollapseRepeatStep (P.sub s) (A.sub s) (m.tySub s) (x.tySub s) := by
  simp only [rawCollapseRepeatStep,Term.tySub,rawPackageFieldTySub,termTySubTermRen,arrowsSub,List.map_cons,List.map_nil]

theorem rawCollapseRepeatAtTySub (P A : Ty) (m n x : Term) (s : Nat→Ty) :
    (rawCollapseRepeatAt P A m n x).tySub s=rawCollapseRepeatAt (P.sub s) (A.sub s) (m.tySub s) (n.tySub s) (x.tySub s) := by
  simp only [rawCollapseRepeatAt,Term.tySub,rawCollapseRepeatStepTySub,rawPackageFieldTySub]

theorem rawSuccBranchTySub (P A : Ty) (m x j : Term) (s : Nat→Ty) :
    (rawSuccBranch P A m x j).tySub s=rawSuccBranch (P.sub s) (A.sub s) (m.tySub s) (x.tySub s) (j.tySub s) := by
  have cn : CN.sub s=CN:=Ty.subClosed Ty.cnClosed (fun _ h=>by omega)
  simp only [rawSuccBranch,Term.tySub,rawCollapseRepeatAtTySub,rawSuccTySub,termTySubTermRen,rawExtractTySub,rawWApplyTySub,cn]

theorem rawSuccBodyTySub (P A : Ty) (m x j : Term) (s : Nat→Ty) :
    (rawSuccBody P A m x j).tySub s=rawSuccBody (P.sub s) (A.sub s) (m.tySub s) (x.tySub s) (j.tySub s) := by
  have cn : CN.sub s=CN:=Ty.subClosed Ty.cnClosed (fun _ h=>by omega)
  simp only [rawSuccBody,Term.tySub,rawPackageFieldTySub,rawSuccBranchTySub,Ty.sub,cn]

#print axioms rawSuccBodySub
#print axioms rawSuccBodyTySub
end NativeLongAsk.IterativeCollapseTerms

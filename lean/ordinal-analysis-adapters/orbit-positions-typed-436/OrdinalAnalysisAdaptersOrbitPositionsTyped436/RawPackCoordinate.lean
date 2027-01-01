import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawTransportTableSub
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawPackBody (Ps As Pt At : Ty) (ms p j mt : Term) : Term :=
  let maps := rawTransportTable Ps As Pt At (.app (rawPackageField Ps As (.arr CN J) 9 ms) j) ms mt
  let forward := rawForward As At (.app maps j)
  let old := rawExtractAt Ps As ms j p
  let good := Term.app (rawPackageField Pt At (.arr At Pt) 2 mt) (.app forward old)
  let default := Term.app (rawPackageField Pt At (.arr At Pt) 2 mt) (rawPackageField Pt At At 8 mt)
  rawChooseLazy Pt (.app (rawPackageField Pt At (.arr CN CN) 10 mt) j) default good

def rawPackCoordinateAt (P A : Ty) (m p j : Term) : Term := rawWAbstract
  (rawPackBody ((P.ren (·+1)).ren (·+1)) ((A.ren (·+1)).ren (·+1)) (.var 1) (.var 0)
    (lexShift m) (lexShift p) (lexShift j) (.var 0))

variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A : Ty}
theorem rawPackCoordinateTerm (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star)
    (p : Tm g Δ Γ P) (j : Tm g Δ Γ CN) :
    (packCoordinate m hp ha p j).term=rawPackCoordinateAt P A m.term p.term j.term := by
  unfold packCoordinate rawPackCoordinateAt rawWAbstract rawPackBody
  simp only [wAbstract,Tm.gen,Tm.lam,chooseNumeral,chooseLazyTerm,rawTransportTableTerm,rawForwardTerm,
    Tm.app,Tm.var,Tm.weak,Tm.rename,Tm.weakType,weakenPackage,castTerm,lexShift,package_index_raw,package_extract_raw,package_vec_raw,package_zero_raw,package_contains_raw]
  rfl

theorem rawPackBodySub (Ps As Pt At : Ty) (m p j n : Term) (s : Nat→Term) :
    (rawPackBody Ps As Pt At m p j n).sub s=rawPackBody Ps As Pt At (m.sub s) (p.sub s) (j.sub s) (n.sub s) := by
  simp only [rawPackBody,Term.sub,rawChooseSub,rawPackageFieldSub Ps As _ 9 _ _ (by decide),
    rawPackageFieldSub Pt At _ 2 _ _ (by decide),rawPackageFieldSub Pt At _ 8 _ _ (by decide),rawPackageFieldSub Pt At _ 10 _ _ (by decide),
    rawTransportTableSub,rawForwardSub,rawExtractSub]

theorem lexShiftSubRaw (t : Term) (s : Nat→Term) :
    (lexShift t).sub (Term.upSub (fun i=>((s i).tyRen (·+1)).tyRen (·+1)))=lexShift (t.sub s) := by
  unfold lexShift
  rw [termSubLift,termTyRenSub,termTyRenSub]

theorem rawPackCoordinateSub (P A : Ty) (m p j : Term) (s : Nat→Term) :
    (rawPackCoordinateAt P A m p j).sub s=rawPackCoordinateAt P A (m.sub s) (p.sub s) (j.sub s) := by
  simp only [rawPackCoordinateAt,rawWAbstract,Term.sub,rawPackBodySub,lexShiftSubRaw]
  rfl

theorem rawPackBodyTySub (Ps As Pt At : Ty) (m p j n : Term) (s : Nat→Ty) :
    (rawPackBody Ps As Pt At m p j n).tySub s=rawPackBody (Ps.sub s) (As.sub s) (Pt.sub s) (At.sub s) (m.tySub s) (p.tySub s) (j.tySub s) (n.tySub s) := by
  have Jsub : J.sub s=J := by apply Ty.subClosed (d:=0) (by simp [J,arrows,CN,Ty.ClosedAt]);omega
  simp only [rawPackBody,Term.tySub,rawChooseTySub,rawPackageFieldTySub,rawTransportTableTySub,rawForwardTySub,rawExtractTySub,Ty.sub,closedCNSub,Jsub]

theorem rawPackCoordinateTySub (P A : Ty) (m p j : Term) (s : Nat→Ty) :
    (rawPackCoordinateAt P A m p j).tySub s=rawPackCoordinateAt (P.sub s) (A.sub s) (m.tySub s) (p.tySub s) (j.tySub s) := by
  have h (a : Ty) (s : Nat→Ty) : (a.ren (·+1)).sub (Ty.upSub s)=(a.sub s).ren (·+1):=by rw [Ty.sub_ren,Ty.ren_sub];rfl
  simp only [rawPackCoordinateAt,rawWAbstract,Term.tySub,mSub,rawPackBodyTySub,h,lexShift,termTySubTermRen,termTySubLift,Ty.sub,Ty.upSub]
  rfl

#print axioms rawPackCoordinateTerm
#print axioms rawPackCoordinateSub
#print axioms rawPackCoordinateTySub
end NativeLongAsk.IterativeCollapseTerms

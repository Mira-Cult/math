import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseHighSyntax
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def retainCallback (P A : Ty) (m f j pack : Term) : Term := .lam P
  (rawExtractAt P A (m.ren (·+1)) (j.ren (·+1))
    (rawWApplyAt P A (.app (.app (f.ren (·+1)) pack) (j.ren (·+1))) (m.ren (·+1))))
def retainAt (P A : Ty) (m b f j pack : Term) : Term :=
  .app (.app (rawPackageField P A (arrows [CN,.arr P A] A) 3 m) b) (retainCallback P A m f j pack)
def diagonalCallback (P A : Ty) (m b f j : Term) : Term := .lam CN
  (rawExtractAt P A (m.ren (·+1)) (j.ren (·+1))
    (rawWApplyAt P A (.app (.app (f.ren (·+1))
      (diagonalIter (.var 0) (f.ren (·+1)) (b.ren (·+1)) (rawWAbstract rawOneBody))) (j.ren (·+1))) (m.ren (·+1))))
def diagonalAt (P A : Ty) (m b f j : Term) : Term :=
  .app (rawPackageField P A (.arr (.arr CN A) A) 6 m) (diagonalCallback P A m b f j)
def rawHighAt (P A : Ty) (m b f j cmp pack : Term) : Term :=
  .app (rawPackageField P A (.arr A P) 2 m) (rawChooseLazy A (.app (.app cmp b) j)
    (diagonalAt P A m b f j) (retainAt P A m b f j pack))

theorem rawHighBodyExact (g : Nat) (cmp : Term) : rawHighBody g cmp =
    rawHighAt (.var 1) (.var 0) (.var 0) (.var 3) (.var 2) (.var 1) cmp (highPackTemplate g) := rfl

theorem rawOneWSub (f : Nat→Term) : (rawWAbstract rawOneBody).sub f = rawWAbstract rawOneBody := by
  simp only [rawWAbstract,rawOneBody,Term.sub,rawPackageFieldSub (.var 1) (.var 0) _ 2 _ _ (by decide),
    rawPackageFieldSub (.var 1) (.var 0) _ 7 _ _ (by decide),rawPackageFieldSub (.var 1) (.var 0) _ 8 _ _ (by decide),Term.upSub]

theorem rawOneWTySub (s : Nat→Ty) : (rawWAbstract rawOneBody).tySub s=rawWAbstract rawOneBody := by
  simp only [rawWAbstract,rawOneBody,Term.tySub,rawPackageFieldTySub,Ty.sub,Ty.upSub,mSub]
  rfl

theorem diagonalStepSub (x b : Term) (f : Nat→Term) : (diagonalStep x b).sub f=diagonalStep (x.sub f) (b.sub f) := by
  simp only [diagonalStep,Term.sub,Term.upSub,termSubRen,termRenSub]

theorem diagonalIterSub (n x b z : Term) (s : Nat→Term) :
    (diagonalIter n x b z).sub s=diagonalIter (n.sub s) (x.sub s) (b.sub s) (z.sub s) := by
  simp only [diagonalIter,Term.sub,diagonalStepSub]

theorem retainCallbackSub (P A : Ty) (m x j p : Term) (s : Nat→Term) :
    (retainCallback P A m x j p).sub s=retainCallback P A (m.sub s) (x.sub s) (j.sub s) (p.sub (Term.upSub s)) := by
  simp only [retainCallback,Term.sub,rawExtractSub,rawWApplySub,Term.upSub,termSubRen,termRenSub]

theorem retainAtSub (P A : Ty) (m b x j p : Term) (s : Nat→Term) :
    (retainAt P A m b x j p).sub s=retainAt P A (m.sub s) (b.sub s) (x.sub s) (j.sub s) (p.sub (Term.upSub s)) := by
  simp only [retainAt,Term.sub,rawPackageFieldSub P A _ 3 m s (by decide),retainCallbackSub]

theorem diagonalCallbackSub (P A : Ty) (m b x j : Term) (s : Nat→Term) :
    (diagonalCallback P A m b x j).sub s=diagonalCallback P A (m.sub s) (b.sub s) (x.sub s) (j.sub s) := by
  simp only [diagonalCallback,Term.sub,rawExtractSub,rawWApplySub,diagonalIterSub,rawOneWSub,Term.upSub,termSubRen,termRenSub]

theorem diagonalAtSub (P A : Ty) (m b x j : Term) (s : Nat→Term) :
    (diagonalAt P A m b x j).sub s=diagonalAt P A (m.sub s) (b.sub s) (x.sub s) (j.sub s) := by
  simp only [diagonalAt,Term.sub,rawPackageFieldSub P A _ 6 m s (by decide),diagonalCallbackSub]

theorem rawHighAtSub (P A : Ty) (m b x j c p : Term) (s : Nat→Term) :
    (rawHighAt P A m b x j c p).sub s=rawHighAt P A (m.sub s) (b.sub s) (x.sub s) (j.sub s) (c.sub s) (p.sub (Term.upSub s)) := by
  simp only [rawHighAt,Term.sub,rawPackageFieldSub P A _ 2 m s (by decide),rawChooseSub,diagonalAtSub,retainAtSub]

#print axioms rawHighBodyExact
#print axioms rawHighAtSub
end NativeLongAsk.IterativeCollapseTerms

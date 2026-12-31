import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseZeroRep
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawWApplyAt (P A : Ty) (w m : Term) : Term := .app (.spec (.spec w P) A) m
def rawExtractAt (P A : Ty) (m k z : Term) : Term := .app (.app (rawPackageField P A (arrows [CN,P] A) 1 m) k) z

def rawNumBranch (P A : Ty) (m f j : Term) : Term := .lam CN
  (rawExtractAt P A (m.ren (·+1)) (j.ren (·+1))
    (rawWApplyAt P A (.app (.app (f.ren (·+1)) (.var 0)) (j.ren (·+1))) (m.ren (·+1))))
def rawNumBody (P A : Ty) (m f j : Term) : Term := .app (rawPackageField P A (.arr A P) 2 m)
  (.app (rawPackageField P A (.arr (.arr CN A) A) 6 m) (rawNumBranch P A m f j))

theorem collapseNumRaw (g : Nat) : (collapseNum (g:=g) (Δ:=[]) (Γ:=[])).term =
    .lam (.arr CN CollapseR) (.lam CN (rawWAbstract (rawNumBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1)))) := rfl

/- These syntactic lemmas pass through arbitrary open annotated terms,
not merely closed Church numerals. -/
theorem rawExtractSub (P A : Ty) (m k z : Term) (f : Nat→Term) :
    (rawExtractAt P A m k z).sub f = rawExtractAt P A (m.sub f) (k.sub f) (z.sub f) := by
  simp only [rawExtractAt,Term.sub,rawPackageFieldSub P A _ 1 m f (by decide)]
theorem rawWApplySub (P A : Ty) (w m : Term) (f : Nat→Term) :
    (rawWApplyAt P A w m).sub f = rawWApplyAt P A (w.sub f) (m.sub f) := rfl

theorem rawNumBranchSub (P A : Ty) (m x j : Term) (f : Nat→Term) :
    (rawNumBranch P A m x j).sub f = rawNumBranch P A (m.sub f) (x.sub f) (j.sub f) := by
  unfold rawNumBranch
  simp only [Term.sub,rawExtractSub,rawWApplySub,termSubRen,Term.upSub,termRenSub]

theorem rawNumBodySub (P A : Ty) (m x j : Term) (f : Nat→Term) :
    (rawNumBody P A m x j).sub f = rawNumBody P A (m.sub f) (x.sub f) (j.sub f) := by
  simp only [rawNumBody,Term.sub,rawPackageFieldSub P A _ 2 m f (by decide),rawPackageFieldSub P A _ 6 m f (by decide),rawNumBranchSub]

theorem rawNumBranchApply (m f j k : Term) (hk : Value k) :
    Silent (.app (rawNumBranch PL L m f j) k)
      (rawExtractAt PL L m j (rawWApplyAt PL L (.app (.app f k) j) m)) := by
  unfold rawNumBranch
  have e:=silentBeta CN (rawExtractAt PL L (m.ren (·+1)) (j.ren (·+1)) (rawWApplyAt PL L (.app (.app (f.ren (·+1)) (.var 0)) (j.ren (·+1))) (m.ren (·+1)))) hk
  unfold Term.plug at e
  rw [rawExtractSub,rawWApplySub] at e
  simp only [Term.sub,termSubRen,termSubId] at e
  exact e

#print axioms collapseNumRaw
#print axioms rawNumBranchApply
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedCollapseNumRep
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawSelectedLAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawCollapseRepeatStep (P A : Ty) (m t : Term) : Term := .lam A
  (.app (.app (rawPackageField P A (arrows [A,A] A) 5 (m.ren (·+1))) (.var 0)) (t.ren (·+1)))
def rawCollapseRepeatAt (P A : Ty) (m n t : Term) : Term :=
  .app (.app (.spec n A) (rawCollapseRepeatStep P A m t)) (rawPackageField P A A 8 m)
def rawSuccBranch (P A : Ty) (m child j : Term) : Term :=
  let r:=rawExtractAt P A m j (rawWApplyAt P A (.app child j) m)
  .lam CN (rawCollapseRepeatAt P A (m.ren (·+1)) (rawSucc (.var 0)) (r.ren (·+1)))
def rawSuccBody (P A : Ty) (m child j : Term) : Term :=
  .app (rawPackageField P A (.arr A P) 2 m)
    (.app (rawPackageField P A (.arr (.arr CN A) A) 6 m) (rawSuccBranch P A m child j))

theorem collapseSuccRaw (g : Nat) : (collapseSucc (g:=g) (Δ:=[]) (Γ:=[])).term =
    .lam CollapseR (.lam CN (rawWAbstract (rawSuccBody (.var 1) (.var 0) (.var 0) (.var 2) (.var 1)))) := rfl

theorem rawCollapseRepeatStepApply (m t a : Term) (ha : Value a) :
    Silent (.app (rawCollapseRepeatStep PL L m t) a)
      (.app (.app (fieldAt (arrows [L,L] L) 5 m) a) t) := by
  unfold rawCollapseRepeatStep
  have e:=silentBeta L (.app (.app (rawPackageField PL L (arrows [L,L] L) 5 (m.ren (·+1))) (.var 0)) (t.ren (·+1))) ha
  unfold Term.plug at e
  simp only [Term.sub,rawPackageFieldSub PL L _ 5 _ _ (by decide),termSubRen,termSubId] at e
  exact e

#print axioms collapseSuccRaw
#print axioms rawCollapseRepeatStepApply
end NativeLongAsk.IterativeCollapseTerms

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.CollapseFoldTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedExistentials
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedLConstructors
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNumeralTransport
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000
universe u
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeQuery.NativeSelectedSemantics

def rawPackageField (P A B : Ty) (i : Nat) (m : Term) : Term := rawProject (MFields P A) B i m

def rawWAbstract (body : Term) : Term := .gen .star (.gen .star (.lam (M (.var 1) (.var 0)) body))
def rawZeroBody (j : Term) : Term :=
  .app (rawPackageField (.var 1) (.var 0) (.arr (.var 0) (.var 1)) 2 (.var 0))
    (.app (rawPackageField (.var 1) (.var 0) (.arr CN (.var 0)) 0 (.var 0)) j)
def rawOneBody : Term :=
  .app (rawPackageField (.var 1) (.var 0) (.arr (.var 0) (.var 1)) 2 (.var 0))
    (.app (rawPackageField (.var 1) (.var 0) (.arr (.var 0) (.var 0)) 7 (.var 0))
      (rawPackageField (.var 1) (.var 0) (.var 0) 8 (.var 0)))

theorem collapseZeroRaw (g : Nat) : (collapseZero (g:=g) (Δ:=[]) (Γ:=[])).term = .lam CN (rawWAbstract (rawZeroBody (.var 1))) := rfl
theorem oneWRaw (g : Nat) : (oneW (g:=g) (Δ:=[]) (Γ:=[])).term = rawWAbstract rawOneBody := rfl

theorem rawZeroApply (g : Nat) (k : Term) (hk : Value k) :
    Silent (.app (collapseZero (g:=g) (Δ:=[]) (Γ:=[])).term k)
      (rawWAbstract (rawZeroBody (((k.tyRen (·+1)).tyRen (·+1)).ren (·+1)))) := by
  rw [collapseZeroRaw]
  have e:=silentBeta CN (rawWAbstract (rawZeroBody (.var 1))) hk
  unfold Term.plug at e
  unfold rawWAbstract rawZeroBody rawPackageField rawProject at e ⊢
  simp only [Term.sub,Term.tyRen,Term.ren,lamsSub,Term.upSub,termSubId] at e ⊢
  rw [liftEnvBound _ _ _ (by decide),liftEnvBound _ _ _ (by decide)] at e
  exact e

theorem rawOneApply (g : Nat) (m : Term) (hm : Value m) :
    Silent (Abstract.rawWApply (oneW (g:=g) (Δ:=[]) (Γ:=[])).term m)
      (.app (rawPackageField PL L (.arr L PL) 2 m)
        (.app (rawPackageField PL L (.arr L L) 7 m) (rawPackageField PL L L 8 m))) := by
  rw [oneWRaw]
  have e:=lexicalSilent rawOneBody PL L m hm
  unfold Abstract.rawWApply rawWAbstract
  convert e using 1
  unfold hiddenBody rawOneBody rawPackageField rawProject
  simp only [Term.tySub,Term.sub,lamsTySub,lamsSub,Term.upSub,termSubId]
  rfl

#print axioms collapseZeroRaw
#print axioms oneWRaw
#print axioms rawZeroApply
#print axioms rawOneApply
end NativeLongAsk.IterativeCollapseTerms

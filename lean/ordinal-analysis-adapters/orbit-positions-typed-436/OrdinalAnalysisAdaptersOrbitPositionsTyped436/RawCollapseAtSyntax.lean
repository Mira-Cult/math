import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCollapseFoldSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawLiftSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.FiniteRawTreeCourse
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawSelectedLAddition
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open IterativeCollapseTypes OrderPotential OrderFormation OrderGradedTyping NativeLazyReceipt
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}
def rawCollapseAtBody (g : Nat) (a c j : Term) : Term :=
  .app (rawLiftFnAt (.var 1) (.var 0) (.var 0)) (rawExtractAt (.var 1) (.var 0) (.var 0) (lexShift j)
    (rawWApplyAt (.var 1) (.var 0) (lexShift (.app (rawCollapseFold g a c) j)) (.var 0)))
def rawCollapseAt (g : Nat) (u c j a : Term) : Term :=
  .app (.spec u L) (rawWAbstract (rawCollapseAtBody g a c j))

theorem collapseAtTerm (u : Tm g Δ Γ U) (c : Tm g Δ Γ CTy) (j : Tm g Δ Γ CN) (a : Tm g Δ Γ L) :
    (collapseAt u c j a).term=rawCollapseAt g u.term c.term j.term a.term := by
  unfold collapseAt rawCollapseAt rawCollapseAtBody rawWAbstract rawExtractAt rawWApplyAt
  simp only [uUnpack,receiverAbs,Tm.gen,Tm.lam,Tm.app,Tm.spec,castTerm,rawLiftPackageTerm,wPackage,wPackageTerm,package_extract_raw,wApply,intoWBody,Tm.weak,Tm.rename,Tm.weakType,Tm.var,collapseFoldTerm,lexShift]

def rawTreeEntryTerm (g : Nat) (u c n table : Term) : Term :=
  let j:=rawClosedUnary nodeTagPR n
  let a:=Term.app table (rawClosedUnary nodeArgPR n)
  let t:=Term.app table (rawClosedUnary nodeTailPR n)
  rawChooseLazy L n rawLZero (rawLAdd (rawCollapseAt g u c j a) t)

theorem rawTreeEntryExact (u : Tm g Δ Γ U) (c : Tm g Δ Γ CTy) (n : Tm g Δ Γ CN) (tab : Tm g Δ Γ (.arr CN L)) :
    (rawTreeEntry u c n tab).term=rawTreeEntryTerm g u.term c.term n.term tab.term := by
  unfold rawTreeEntry rawTreeEntryTerm chooseNumeral
  simp only [chooseLazyTerm,rawLAddTerm,collapseAtTerm,codeUnaryTermRaw,Tm.app,rawLZeroTerm]

#print axioms collapseFoldTerm
#print axioms collapseAtTerm
#print axioms rawTreeEntryExact
end NativeLongAsk.IterativeCollapseTerms

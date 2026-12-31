import OrdinalAnalysisAdaptersOrbitPositionsTyped436.FiniteRawTreeCourse
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TopChildCodeSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecorateAnswerNumeric
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawSelectedLAddition
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open NativeLongAsk.OrderSemantic.OrbitPosition
open Abstract
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open Aperture.Code
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def lookupCourseStep (v : IndexView g Δ Γ) : Tm g Δ Γ (arrows [CN,.arr CN L] L) :=
  finiteRawStep (generatedPackage (v.lookup.app v.top) v.mask v.cmp) v.cmp

/-- Same independent collapsed lookup as the earlier typed construction,
but one shared curried finite raw-entry step is captured under both
lexical child binders. This makes the verified course combinator's
partial representation theorem directly applicable. -/
def collapsedLookupCourse (v : IndexView g Δ Γ) : Tm g Δ Γ IndexFn := by
  let step:=lookupCourseStep v
  let branch:=branchTable v.lookup v.cmp v.bottom
  let cover:=coverTable v.lookup (domainTable v.lookup v.cmp)
  let rawCmp:=rawCompareFn v.cmp
  let root : Tm g Δ Γ J := by
    let id : Tm g Δ Γ CoverFn:=Tm.lam (cnGraded _ _) (Tm.var 0 rfl (cnGraded _ _))
    let n : Tm g Δ (CN::Γ) CN:=Tm.var 0 rfl (cnGraded _ _)
    let raw:=topChildCode (v.bottom.weak CN) (v.top.weak CN) n
    let value:=courseAt lZero (step.weak CN) raw (LG _ _)
    let dec:=decorateRaw value (branch.weak CN) (cover.weak CN) (rawCmp.weak CN)
    exact jLimit (cn 0) id (Tm.lam (cnGraded _ _) (dec.app raw))
  let n : Tm g Δ (CN::Γ) CN:=Tm.var 0 rfl (cnGraded _ _)
  let raw:=codeUnary pred n
  let value:=courseAt lZero (step.weak CN) raw (LG _ _)
  let dec:=decorateRaw value (branch.weak CN) (cover.weak CN) (rawCmp.weak CN)
  exact Tm.lam (cnGraded _ _) (chooseNumeral n (root.weak CN) (dec.app raw) (JG _ _))

def collapseIndexViewCourse (v : IndexView g Δ Γ) : IndexView g Δ Γ :=
  let w:=collapseIndexView v
  ⟨w.bottom,w.top,w.mask,w.cmp,collapsedLookupCourse v⟩

def pureTCourse (v : Tm g Δ Γ IndexTy) : Tm g Δ Γ IndexTy :=
  (collapseIndexViewCourse (IndexView.unpack v)).pack

def pureGCourseClosed : Tm 0 [] [] (.arr IndexTy IndexTy) :=
  Tm.lam (indexTyG _ _) (pureTCourse (prependOneTerm (Tm.var 0 rfl (indexTyG _ _))))

theorem pureGCourseFormation : GTyped 0 [] [] pureGCourseClosed.term (.arr IndexTy IndexTy) :=
  pureGCourseClosed.typed
theorem pureGCoursePure : Pure pureGCourseClosed.term := pureGCourseClosed.pure

def rawCollapsedChild (step branch cover cmp raw : Term) : Term :=
  .app (rawDecorate (rawCourseAt L rawLZero step raw) branch cover cmp) raw

def rawCollapsedRoot (step branch cover cmp bottom top : Term) : Term :=
  let lift:=fun (t:Term)=>t.ren (·+1)
  let child:=rawCollapsedChild (lift step) (lift branch) (lift cover) (lift cmp)
    (rawTopChildCode (lift bottom) (lift top) (.var 0))
  rawJLimit (NativeLongAsk.numeral 0) (.lam CN (.var 0)) (.lam CN child)

def rawCollapsedLookup (step branch cover cmp bottom top : Term) : Term :=
  let root:=rawCollapsedRoot step branch cover cmp bottom top
  let lift:=fun (t:Term)=>t.ren (·+1)
  .lam CN (rawChooseLazy J (.var 0) (lift root)
    (rawCollapsedChild (lift step) (lift branch) (lift cover) (lift cmp)
      (rawClosedUnary pred (.var 0))))

theorem collapsedLookupCourseExact (v : IndexView g Δ Γ) :
    (collapsedLookupCourse v).term=rawCollapsedLookup (lookupCourseStep v).term
      (branchTable v.lookup v.cmp v.bottom).term
      (coverTable v.lookup (domainTable v.lookup v.cmp)).term
      (rawCompareFn v.cmp).term v.bottom.term v.top.term := by
  simp only [collapsedLookupCourse,rawCollapsedLookup,rawCollapsedRoot,rawCollapsedChild,
    Tm.lam,chooseNumeralTerm,rawJLimitTerm,topChildCodeExact,rawCourseAtExact,
    rawDecorateExact,codeUnaryTermRaw,Tm.app,Tm.weak,Tm.rename,Tm.var,cnTerm]
  rfl

#print axioms pureGCourseFormation
#print axioms pureGCoursePure
#print axioms collapsedLookupCourseExact
end NativeLongAsk.IterativeCollapseTerms

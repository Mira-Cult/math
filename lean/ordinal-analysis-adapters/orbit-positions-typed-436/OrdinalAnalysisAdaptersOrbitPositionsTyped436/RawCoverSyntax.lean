import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawCoverTerms
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeSelectedSemantics
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawCoverBody (g : Nat) (idx domains n tab d : Term) : Term :=
  let i:=rawClosedUnary nodeTagPR n
  let a:=rawClosedUnary nodeArgPR n
  let t:=rawClosedUnary nodeTailPR n
  let k:=rawClosedUnary nodeTagPR d
  let x:=rawClosedUnary nodeArgPR d
  let s:=rawClosedUnary nodeTailPR d
  let zero:=NativeLongAsk.numeral 0
  let tailCase:=rawEqIf CN k i (rawEqIf CN x a (.app (.app tab t) s) zero) zero
  let base:=Term.app (descCoverRaw (rawTagDescriptor g (.app idx i))) k
  let dk:=pairFstTerm CN CN (.app domains a)
  let nonzeroArg:=rawEqIf CN k i
    (rawEqIf CN dk zero zero
      (rawEqIf CN dk (NativeLongAsk.numeral 1) d
        (rawEqIf CN dk (NativeLongAsk.numeral 2) (.app (.app tab a) x) (rawSucc x))))
    zero
  let body:=rawChooseLazy CN t (rawChooseLazy CN a base nonzeroArg) tailCase
  rawChooseLazy CN n zero (rawChooseLazy CN d zero body)

def rawCoverEntry (g : Nat) (idx domains n tab : Term) : Term :=
  .lam CN (rawCoverBody g (idx.ren (·+1)) (domains.ren (·+1)) (n.ren (·+1)) (tab.ren (·+1)) (.var 0))

theorem rawCoverBodySub (g : Nat) (idx domains n tab d : Term) (f : Nat→Term) :
    (rawCoverBody g idx domains n tab d).sub f=
      rawCoverBody g (idx.sub f) (domains.sub f) (n.sub f) (tab.sub f) (d.sub f) := by
  simp only [rawCoverBody,rawEqIf,rawChooseSub,rawEqZeroSub,rawClosedUnarySub,rawTagDescriptorSub,
    descCoverRaw,rawProjectSub _ _ _ _ _ (by decide : 0<DescFields.length),pairFstSub,
    rawSuccSub,Term.sub,canonicalNumeralSub]

theorem rawCoverEntrySub (g : Nat) (idx domains n tab : Term) (f : Nat→Term) :
    (rawCoverEntry g idx domains n tab).sub f=
      rawCoverEntry g (idx.sub f) (domains.sub f) (n.sub f) (tab.sub f) := by
  simp only [rawCoverEntry,Term.sub,rawCoverBodySub,termSubLift]
  rfl

theorem rawCoverEntryExact (idx : Tm g Δ Γ IndexFn) (domains : Tm g Δ Γ DomainFn)
    (n : Tm g Δ Γ CN) (tab : Tm g Δ Γ CoverTable) :
    (coverEntry idx domains n tab).term=rawCoverEntry g idx.term domains.term n.term tab.term := by
  simp only [coverEntry,rawCoverEntry,rawCoverBody,chooseNumeralTerm,eqIfTerm,codeUnaryTermRaw,
    rawTagDescriptorExact,descCoverTerm,numFstTerm,cnTerm,cnSuccTerm,Tm.app,Tm.lam,Tm.weak,Tm.rename]
  rfl

def rawCoverStep (g : Nat) (idx domains : Term) : Term :=
  let lift:=fun (t:Term)=>(t.ren (·+1)).ren (·+1)
  .lam CN (.lam CoverTable (rawCoverEntry g (lift idx) (lift domains) (.var 1) (.var 0)))

theorem rawCoverStepSub (g : Nat) (idx domains : Term) (f : Nat→Term) :
    (rawCoverStep g idx domains).sub f=rawCoverStep g (idx.sub f) (domains.sub f) := by
  simp only [rawCoverStep,Term.sub,rawCoverEntrySub,termSubLift]
  rfl

def rawCoverTable (g : Nat) (idx domains : Term) : Term :=
  .lam CN (rawCourseAt CoverFn (Term.lam CN (NativeLongAsk.numeral 0))
    ((rawCoverStep g idx domains).ren (·+1)) (.var 0))

theorem rawCoverTableExact (idx : Tm g Δ Γ IndexFn) (domains : Tm g Δ Γ DomainFn) :
    (coverTable idx domains).term=rawCoverTable g idx.term domains.term := by
  let step : Tm g Δ Γ (arrows [CN,CoverTable] CoverFn) :=
    Tm.lam (cnGraded _ _) (Tm.lam (coverTableG _ _)
      (coverEntry (weakenPrefix idx [CoverTable,CN]) (weakenPrefix domains [CoverTable,CN])
        (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl (coverTableG _ _))))
  change Term.lam CN (courseAt zeroFn (step.weak CN) (Tm.var 0 rfl (cnGraded _ _))
    (coverFnG _ _)).term=_
  rw [rawCourseAtExact]
  have e : step.term=rawCoverStep g idx.term domains.term := by
    change Term.lam CN (Term.lam CoverTable
      (coverEntry (weakenPrefix idx [CoverTable,CN]) (weakenPrefix domains [CoverTable,CN])
        (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl (coverTableG _ _))).term) = _
    rw [rawCoverEntryExact]
    rfl
  change Term.lam CN (rawCourseAt CoverFn (Term.lam CN (NativeLongAsk.numeral 0)) (step.term.ren (·+1)) (.var 0))=_
  rw [e]
  rfl

#print axioms rawCoverEntryExact
#print axioms rawCoverTableExact
end NativeLongAsk.IterativeCollapseTerms

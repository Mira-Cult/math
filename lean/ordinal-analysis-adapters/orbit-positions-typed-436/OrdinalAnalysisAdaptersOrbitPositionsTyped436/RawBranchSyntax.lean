import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawDomainSyntax
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RepeatCodeSemantics
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open NativeLongAsk.ParametricPR.Typed
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawPrincipalTerm (i a : Term) : Term := rawConsTerm i a (NativeLongAsk.numeral 0)
def rawDiagonalStep (μ af : Term) : Term := .lam CN
  (rawPrincipalTerm (μ.ren (·+1)) (.app (.app (af.ren (·+1)) (NativeLongAsk.numeral 1)) (.var 0)))
def rawDiagonalTerm (i μ af bottom nv : Term) : Term :=
  rawPrincipalTerm i (.app (.app af (NativeLongAsk.numeral 1))
    (.app (.app (.spec nv CN) (rawDiagonalStep μ af)) (rawPrincipalTerm bottom (NativeLongAsk.numeral 0))))

def rawBranchBody (g : Nat) (idx cmp bottom domains n tab k value : Term) : Term :=
  let i:=rawClosedUnary nodeTagPR n
  let a:=rawClosedUnary nodeArgPR n
  let t:=rawClosedUnary nodeTailPR n
  let nv:=rawChooseLazy CN k value (NativeLongAsk.numeral 0)
  let hv:=rawChooseLazy CN k (NativeLongAsk.numeral 0) value
  let dt:=rawTagDescriptor g (.app idx i)
  let base:=rawEqIf CN (descKindRaw dt) (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0)
    (rawEqIf CN (descKindRaw dt) (NativeLongAsk.numeral 1) hv
      (rawPrincipalTerm (.app (descChildrenRaw dt) nv) (NativeLongAsk.numeral 0)))
  let ad:=Term.app domains a
  let dk:=pairFstTerm CN CN ad
  let μ:=pairSndTerm CN CN ad
  let af:=Term.app tab a
  let ordinary:=rawPrincipalTerm i (.app (.app af k) value)
  let repeated:=rawRepeatTerm i (.app (.app af (NativeLongAsk.numeral 0)) (NativeLongAsk.numeral 0)) (rawSucc nv)
  let diag:=rawDiagonalTerm i μ af bottom nv
  let high:=rawBitIf CN (.app (.app cmp μ) i) ordinary diag
  let nonzeroArg:=rawEqIf CN dk (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0)
    (rawEqIf CN dk (NativeLongAsk.numeral 1) repeated
      (rawEqIf CN dk (NativeLongAsk.numeral 2) ordinary high))
  let tailCase:=rawConsTerm i a (.app (.app (.app tab t) k) value)
  let node:=rawChooseLazy CN t (rawChooseLazy CN a base nonzeroArg) tailCase
  rawChooseLazy CN n (NativeLongAsk.numeral 0) node

def rawBranchEntry (g : Nat) (idx cmp bottom domains n tab : Term) : Term :=
  let lift := fun (t:Term)=>(t.ren (·+1)).ren (·+1)
  .lam CN (.lam CN (rawBranchBody g (lift idx) (lift cmp) (lift bottom) (lift domains)
    (lift n) (lift tab) (.var 1) (.var 0)))

theorem rawPrincipalTermSub (i a : Term) (f : Nat→Term) :
    (rawPrincipalTerm i a).sub f=rawPrincipalTerm (i.sub f) (a.sub f) := by
  simp [rawPrincipalTerm,rawConsTermSub,canonicalNumeralSub]

theorem rawRepeatStepSub (i a : Term) (f : Nat→Term) :
    (rawRepeatStep i a).sub f=rawRepeatStep (i.sub f) (a.sub f) := by
  simp only [rawRepeatStep,Term.sub,rawConsTermSub,termSubLift]
  rfl
theorem rawRepeatTermSub (i a n : Term) (f : Nat→Term) :
    (rawRepeatTerm i a n).sub f=rawRepeatTerm (i.sub f) (a.sub f) (n.sub f) := by
  simp only [rawRepeatTerm,Term.sub,rawRepeatStepSub,canonicalNumeralSub]
theorem rawDiagonalStepSub (μ af : Term) (f : Nat→Term) :
    (rawDiagonalStep μ af).sub f=rawDiagonalStep (μ.sub f) (af.sub f) := by
  simp only [rawDiagonalStep,rawPrincipalTermSub,Term.sub,termSubLift,canonicalNumeralSub]
  rfl
theorem rawDiagonalTermSub (i μ af bottom nv : Term) (f : Nat→Term) :
    (rawDiagonalTerm i μ af bottom nv).sub f=
    rawDiagonalTerm (i.sub f) (μ.sub f) (af.sub f) (bottom.sub f) (nv.sub f) := by
  simp only [rawDiagonalTerm,rawPrincipalTermSub,rawDiagonalStepSub,Term.sub,canonicalNumeralSub]

theorem rawBranchBodySub (g : Nat) (idx cmp bottom domains n tab k val : Term) (f : Nat→Term) :
    (rawBranchBody g idx cmp bottom domains n tab k val).sub f=
      rawBranchBody g (idx.sub f) (cmp.sub f) (bottom.sub f) (domains.sub f)
        (n.sub f) (tab.sub f) (k.sub f) (val.sub f) := by
  simp only [rawBranchBody,rawEqIf,rawBitIf,rawChooseSub,rawEqZeroSub,rawClosedUnarySub,
    rawTagDescriptorSub,descKindRaw,descChildrenRaw,
    rawProjectSub _ _ _ _ _ (by decide : 3<DescFields.length),
    rawProjectSub _ _ _ _ _ (by decide : 1<DescFields.length),
    rawPrincipalTermSub,rawRepeatTermSub,rawDiagonalTermSub,pairFstSub,pairSndSub,
    rawConsTermSub,rawSuccSub,Term.sub,canonicalNumeralSub]

theorem rawBranchEntrySub (g : Nat) (idx cmp bottom domains n tab : Term) (f : Nat→Term) :
    (rawBranchEntry g idx cmp bottom domains n tab).sub f=
      rawBranchEntry g (idx.sub f) (cmp.sub f) (bottom.sub f) (domains.sub f) (n.sub f) (tab.sub f) := by
  simp only [rawBranchEntry,Term.sub,rawBranchBodySub,termSubLift]
  rfl

theorem rawConsTypedExact (i a t : Tm g Δ Γ CN) :
    (rawCons i a t).term=rawConsTerm i.term a.term t.term := by
  simp only [rawCons,codeTernary,rawConsTerm,compileTerm,Tm.lam,cnTerm]
  congr 1
  funext k
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun _=>rfl) j) k

theorem rawPrincipalTypedExact (i a : Tm g Δ Γ CN) :
    (rawPrincipal i a).term=rawPrincipalTerm i.term a.term := by
  rw [rawPrincipal,rawConsTypedExact,cnTerm]
  rfl

theorem rawBranchEntryExact (idx : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy)
    (bottom : Tm g Δ Γ CN) (domains : Tm g Δ Γ DomainFn)
    (n : Tm g Δ Γ CN) (tab : Tm g Δ Γ BranchTable) :
    (branchEntry idx cmp bottom domains n tab).term=
      rawBranchEntry g idx.term cmp.term bottom.term domains.term n.term tab.term := by
  simp only [branchEntry,rawBranchEntry,rawBranchBody,rawBitIf,rawEqIf,chooseNumeralTerm,eqIfTerm,bitIfTerm,
    codeUnaryTermRaw,rawTagDescriptorExact,descKindTerm,descChildrenTerm,
    rawPrincipalTypedExact,rawConsTypedExact,repeatCodeTermExact,rawDiagonalTerm,rawDiagonalStep,
    numFstTerm,numSndTerm,cnTerm,cnIterTerm,cnSuccTerm,Tm.app,Tm.lam,Tm.weak,Tm.rename,weakenPrefix]
  rfl

def rawZeroBranch : Term := .lam CN (.lam CN (NativeLongAsk.numeral 0))
def rawBranchStep (g : Nat) (idx cmp bottom domains : Term) : Term :=
  let lift:=fun (t:Term)=>(t.ren (·+1)).ren (·+1)
  .lam CN (.lam BranchTable (rawBranchEntry g (lift idx) (lift cmp) (lift bottom) (lift domains) (.var 1) (.var 0)))

theorem rawBranchStepSub (g : Nat) (idx cmp bottom domains : Term) (f : Nat→Term) :
    (rawBranchStep g idx cmp bottom domains).sub f=
      rawBranchStep g (idx.sub f) (cmp.sub f) (bottom.sub f) (domains.sub f) := by
  simp only [rawBranchStep,Term.sub,rawBranchEntrySub,termSubLift]
  rfl

def rawBranchTable (g : Nat) (idx cmp bottom : Term) : Term :=
  .lam CN (rawCourseAt BranchFn rawZeroBranch
    ((rawBranchStep g idx cmp bottom (rawDomainTable g idx cmp)).ren (·+1)) (.var 0))

theorem rawBranchTableExact (idx : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy) (bottom : Tm g Δ Γ CN) :
    (branchTable idx cmp bottom).term=rawBranchTable g idx.term cmp.term bottom.term := by
  let D:=domainTable idx cmp
  let step : Tm g Δ Γ (arrows [CN,BranchTable] BranchFn) :=
    Tm.lam (cnGraded _ _) (Tm.lam (branchTableG _ _)
      (branchEntry (weakenPrefix idx [BranchTable,CN]) (weakenPrefix cmp [BranchTable,CN])
        (weakenPrefix bottom [BranchTable,CN]) (weakenPrefix D [BranchTable,CN])
        (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl (branchTableG _ _))))
  change Term.lam CN (courseAt zeroBranch (step.weak CN) (Tm.var 0 rfl (cnGraded _ _))
    (branchFnG _ _)).term=_
  rw [rawCourseAtExact]
  have e : step.term=rawBranchStep g idx.term cmp.term bottom.term D.term := by
    change Term.lam CN (Term.lam BranchTable
      (branchEntry (weakenPrefix idx [BranchTable,CN]) (weakenPrefix cmp [BranchTable,CN])
        (weakenPrefix bottom [BranchTable,CN]) (weakenPrefix D [BranchTable,CN])
        (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl (branchTableG _ _))).term) = _
    rw [rawBranchEntryExact]
    rfl
  change Term.lam CN (rawCourseAt BranchFn rawZeroBranch (step.term.ren (·+1)) (.var 0))=_
  rw [e]
  change Term.lam CN (rawCourseAt BranchFn rawZeroBranch
    ((rawBranchStep g idx.term cmp.term bottom.term (domainTable idx cmp).term).ren (·+1)) (.var 0))=_
  rw [rawDomainTableExact]
  rfl

#print axioms rawBranchTableExact

#print axioms rawBranchEntryExact
#print axioms rawBranchBodySub
end NativeLongAsk.IterativeCollapseTerms

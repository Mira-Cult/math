import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DescriptorAnswer
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ClosedPureTerms
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.PartialRawCourse
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.BoundedCoverSemantics
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawBranchTerms
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed
open NativeQuery.NativeChurchBuilders (PairType)
variable {g : Nat} {Δ : List Kind} {Γ : List Ty}

def rawTagDescriptor (g : Nat) (t : Term) : Term := (descriptorAnswer g).run t

theorem rawTagDescriptorExact (j : Tm g Δ Γ J) :
    (tagDescriptor j).term=rawTagDescriptor g j.term := by
  change (tagDescriptor j).term=apps (.spec j.term Desc)
    [(descLeafHandler (g:=g)).term,(descSuccHandler (g:=g)).term,(descLimitHandler (g:=g)).term]
  unfold tagDescriptor
  -- The three closed handler templates are independent of the ambient context.
  rfl

theorem rawTagDescriptorSub (g : Nat) (t : Term) (f : Nat→Term) :
    (rawTagDescriptor g t).sub f=rawTagDescriptor g (t.sub f) := by
  unfold rawTagDescriptor JAnswer.run JAnswer.handlers descriptorAnswer
  rw [appsSub]
  simp only [Term.sub,List.map_cons,List.map_nil,closedTmSub]

theorem rawTagDescriptorRep (g : Nat) (t : Term) (d : Decorated) (h : JRep g d t) :
    DescRep d (rawTagDescriptor g t) := h.fold (descriptorAnswer g)

def rawPairCN (a b : Term) : Term := rawPair CN CN a b
def rawDomainEmpty : Term := rawPairCN (NativeLongAsk.numeral 0) (NativeLongAsk.numeral 0)
def rawDomainNumeric : Term := rawPairCN (NativeLongAsk.numeral 2) (NativeLongAsk.numeral 0)
def rawBitIf (A : Ty) (b yes no : Term) : Term := rawChooseLazy A b no yes
def rawEqIf (A : Ty) (a b yes no : Term) : Term := rawChooseLazy A (rawEqZero a b) yes no

def rawDomainEntry (g : Nat) (idx cmp n tab : Term) : Term :=
  let i := rawClosedUnary nodeTagPR n
  let a := rawClosedUnary nodeArgPR n
  let t := rawClosedUnary nodeTailPR n
  let d := rawTagDescriptor g (.app idx i)
  let base := rawEqIf DomainPair (descKindRaw d) (NativeLongAsk.numeral 0)
    (rawPairCN (NativeLongAsk.numeral 1) (NativeLongAsk.numeral 0))
    (rawEqIf DomainPair (descKindRaw d) (NativeLongAsk.numeral 1)
      (rawPairCN (NativeLongAsk.numeral 3) (descPrevRaw d)) rawDomainNumeric)
  let argdom := Term.app tab a
  let k := pairFstTerm CN CN argdom
  let μ := pairSndTerm CN CN argdom
  let arg := rawEqIf DomainPair k (NativeLongAsk.numeral 0) rawDomainEmpty
    (rawEqIf DomainPair k (NativeLongAsk.numeral 3)
      (rawBitIf DomainPair (.app (.app cmp μ) i) argdom rawDomainNumeric) rawDomainNumeric)
  let node := rawChooseLazy DomainPair t (rawChooseLazy DomainPair a base arg) (.app tab t)
  rawChooseLazy DomainPair n rawDomainEmpty node

theorem codeUnaryTermRaw (p : Aperture.Bridge.PR 1) (n : Tm g Δ Γ CN) :
    (codeUnary p n).term=rawClosedUnary p n.term := by
  exact compileTerm (NativeLongAsk.ParametricPR.embed p) dummyMask dummyCmp (fun _=>n)

theorem descKindTerm (d : Tm g Δ Γ Desc) : (descKind d).term=descKindRaw d.term :=
  rawProjectTerm d (.next (.first CN [CN,.arr CN CN,.arr CN CN])) (descFieldsG _ _)
theorem descPrevTerm (d : Tm g Δ Γ Desc) : (descPrev d).term=descPrevRaw d.term :=
  rawProjectTerm d (.next (.next (.first CN [.arr CN CN,.arr CN CN]))) (descFieldsG _ _)
theorem descChildrenTerm (d : Tm g Δ Γ Desc) : (descChildren d).term=descChildrenRaw d.term :=
  rawProjectTerm d (.next (.next (.next (.first (.arr CN CN) [.arr CN CN])))) (descFieldsG _ _)
theorem descCoverTerm (d : Tm g Δ Γ Desc) : (descCover d).term=descCoverRaw d.term :=
  rawProjectTerm d (.next (.next (.next (.next (.first (.arr CN CN) []))))) (descFieldsG _ _)

theorem chooseNumeralTerm {A : Ty} (n : Tm g Δ Γ CN) (z s : Tm g Δ Γ A)
    (ha : Graded g Δ A .star) : (chooseNumeral n z s ha).term=rawChooseLazy A n.term z.term s.term :=
  chooseLazyTerm n z s ha

theorem numericEqualZeroTerm (x y : Tm g Δ Γ CN) :
    (numericEqualZero x y).term=rawEqZero x.term y.term := by
  let p : NativeLongAsk.ParametricPR.Expr 2:=NativeLongAsk.ParametricPR.Ops.eqIf (.proj 0) (.proj 1) .zero
    (NativeLongAsk.ParametricPR.Ops.inc .zero)
  have h:=compileTerm p dummyMask dummyCmp (Fin.cases x (fun _=>y))
  exact h.trans (by congr 1;funext i;exact Fin.cases rfl (fun _=>rfl) i)

theorem eqIfTerm {A : Ty} (a b : Tm g Δ Γ CN) (y n : Tm g Δ Γ A) (ha : Graded g Δ A .star) :
    (eqIf a b y n ha).term=rawEqIf A a.term b.term y.term n.term := by
  unfold eqIf rawEqIf
  rw [chooseNumeralTerm,numericEqualZeroTerm]
theorem bitIfTerm {A : Ty} (b : Tm g Δ Γ CN) (y n : Tm g Δ Γ A) (ha : Graded g Δ A .star) :
    (bitIf b y n ha).term=rawBitIf A b.term y.term n.term :=
  chooseNumeralTerm b n y ha

theorem domainEntryExact (idx : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy)
    (n : Tm g Δ Γ CN) (tab : Tm g Δ Γ DomainFn) :
    (domainEntry idx cmp n tab).term=rawDomainEntry g idx.term cmp.term n.term tab.term := by
  simp only [domainEntry,rawDomainEntry,chooseNumeralTerm,eqIfTerm,bitIfTerm,
    codeUnaryTermRaw,rawTagDescriptorExact,descKindTerm,descPrevTerm,
    domainEmpty,domainNumeric,rawDomainEmpty,rawDomainNumeric,rawPairCN,numFstTerm,numSndTerm,
    numPairTerm,cnTerm,Tm.app]

theorem rawDomainEntrySub (g : Nat) (idx cmp n tab : Term) (f : Nat→Term) :
    (rawDomainEntry g idx cmp n tab).sub f=rawDomainEntry g (idx.sub f) (cmp.sub f) (n.sub f) (tab.sub f) := by
  simp only [rawDomainEntry,rawBitIf,rawEqIf,rawEqZeroSub,rawChooseSub,rawClosedUnarySub,rawTagDescriptorSub,
    Term.sub,pairFstSub,pairSndSub,rawPairCN,rawDomainEmpty,rawDomainNumeric,rawPairSub,
    canonicalNumeralSub,descKindRaw,descPrevRaw,
    rawProjectSub _ _ _ _ _ (by decide : 3<DescFields.length),
    rawProjectSub _ _ _ _ _ (by decide : 2<DescFields.length)]

def rawDomainStep (g : Nat) (idx cmp : Term) : Term :=
  .lam CN (.lam DomainFn (rawDomainEntry g ((idx.ren (·+1)).ren (·+1))
    ((cmp.ren (·+1)).ren (·+1)) (.var 1) (.var 0)))

theorem rawDomainStepSub (g : Nat) (idx cmp : Term) (f : Nat→Term) :
    (rawDomainStep g idx cmp).sub f=rawDomainStep g (idx.sub f) (cmp.sub f) := by
  simp only [rawDomainStep,Term.sub,rawDomainEntrySub,termSubLift]
  rfl

def rawDomainTable (g : Nat) (idx cmp : Term) : Term :=
  .lam CN (rawCourseAt DomainPair rawDomainEmpty ((rawDomainStep g idx cmp).ren (·+1)) (.var 0))

theorem rawDomainTableExact (idx : Tm g Δ Γ IndexFn) (cmp : Tm g Δ Γ CTy) :
    (domainTable idx cmp).term=rawDomainTable g idx.term cmp.term := by
  let step : Tm g Δ Γ (arrows [CN,DomainFn] DomainPair) :=
    Tm.lam (cnGraded _ _) (Tm.lam (domainFnG _ _)
      (domainEntry (weakenPrefix idx [DomainFn,CN]) (weakenPrefix cmp [DomainFn,CN])
        (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl (domainFnG _ _))))
  change Term.lam CN (courseAt domainEmpty (step.weak CN) (Tm.var 0 rfl (cnGraded _ _))
    (numPairG _ _)).term = _
  rw [rawCourseAtExact]
  have e : step.term=rawDomainStep g idx.term cmp.term := by
    change Term.lam CN (Term.lam DomainFn
      (domainEntry (weakenPrefix idx [DomainFn,CN]) (weakenPrefix cmp [DomainFn,CN])
        (Tm.var 1 rfl (cnGraded _ _)) (Tm.var 0 rfl (domainFnG _ _))).term) = _
    rw [domainEntryExact]
    rfl
  change Term.lam CN (rawCourseAt DomainPair rawDomainEmpty (step.term.ren (·+1)) (.var 0))=_
  rw [e]
  rfl

#print axioms rawTagDescriptorExact
#print axioms domainEntryExact
#print axioms rawDomainTableExact
end NativeLongAsk.IterativeCollapseTerms

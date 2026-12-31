import OrdinalAnalysisAdaptersBuchholzPRA436.SectorPRA
import ParameterFreeReadersCoding.TraceInventory

/-! Exact source arithmetic proof inventory. The classification is a
property of the actual materialized proof tree, not a guessed list of
theorems or a check at a finite sample of parameters. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.PRAModel
open Aperture.PRA.Object
open Buchholz RowRealizability

inductive ArithmeticReady : Formula → Prop where
  | natZero : ArithmeticReady natZeroStatement
  | natSucc : ArithmeticReady natSuccSplitStatement
  | noPred : ArithmeticReady noPredecessorStatement
  | zeroEq : ArithmeticReady zeroEqualityNoPredStatement
  | prefixBound : ArithmeticReady prefixBoundStatement
  | domainLegal : ArithmeticReady domainPrefixLegalStatement
  | domainMember : ArithmeticReady domainPrefixMemberStatement
  | extensionMember : ArithmeticReady domainExtensionMemberStatement
  | appendPrefix : ArithmeticReady appendPrefixStatement
  | repeatBase : ArithmeticReady repeatBaseStatement
  | repeatStep : ArithmeticReady repeatStepStatement
  | head : ArithmeticReady headStatement
  | prefixExistence : ArithmeticReady ObjectID.prefixExistence
  | split : ArithmeticReady splitStatement
  | fLegal (j : Nat) : ArithmeticReady (fLegalStatement j)
  | fNested (l j : Nat) (h : l<j) : ArithmeticReady (fNestedStatement l j)
  | fCode (j : Nat) : ArithmeticReady (fCodeStatement j)
  | fBelow (i j : Nat) (h : i≤j) : ArithmeticReady (fBelowStatement i j)
  | oMono (i j : Nat) (h : i≤j) : ArithmeticReady (oMonoStatement i j)
  | ltTrans : ArithmeticReady ltTransStatement
  | fGZero (j : Nat) : ArithmeticReady (fGZeroStatement j)
  | gZeroNested : ArithmeticReady gZeroNestedStatement
  | gZeroBelow : ArithmeticReady gZeroBelowStatement
  | pairCross (i j : Nat) (h : i<j) : ArithmeticReady (pairCrossStatement i j)
  | pairOrder (i : Nat) : ArithmeticReady (pairOrderStatement i)
  | ltBoundTrans (b : Nat) : ArithmeticReady (ltBoundTransStatement b)
  | gBelowBound (m k : Nat) : ArithmeticReady (gBelowBoundStatement m k)
  | cutTag (m k : Nat) : ArithmeticReady (cutTagStatement m k)
  | cutLegal (m k : Nat) : ArithmeticReady (cutLegalStatement m k)
  | rnTagCover (m k : Nat) : ArithmeticReady (rnTagCoverStatement m k)
  | lowF (i : Nat) : ArithmeticReady (lowFStatement i)
  | highLegal (m k : Nat) : ArithmeticReady (highLegalStatement m k)
  | highF (j m : Nat) (h : j<m) : ArithmeticReady (highFStatement j m)

-- Recursion erases the logical and row leaves, retaining the actual
-- numerical arithmetic leaf formulas for a syntactic coverage proof.
def readyAxiom {m p} : TraceAxiom m p→Prop
  | .arithmetic a=>ArithmeticReady a.formula
  | _=>True

mutual
def readyTrace {m p} : ProofTrace m p→Prop
  | .axiom a=>readyAxiom a
  | .linked _ r=>readyRoster r
  | .direct _ _=>True
  | .app f a=>readyTrace f ∧ readyTrace a
  | .cast _ d=>readyTrace d
def readyRoster {m Γ} : ProofTraceRoster m Γ→Prop
  | .nil=>True
  | .cons h r=>readyTrace h ∧ readyRoster r
end

def readyProgram {m p} (d : RowProgram m p) : Prop := readyTrace d.trace
def readyRowRoster {m Γ} (d : RowRoster m Γ) : Prop := readyRoster d.traces

@[simp] theorem readyArithmetic {m : Nat} (a : ExtendedIDAxiom prefixSignature m) :
    readyTrace (ProofTrace.arithmetic a) ↔ ArithmeticReady a.formula := Iff.rfl

@[simp] theorem readyLinked {m Γ p} (d : ScopedProof Γ p 0) (r : ProofTraceRoster m Γ) :
    readyTrace (ProofTrace.linked d r) ↔ readyRoster r := Iff.rfl

@[simp] theorem readyCons {m p Γ} (h : ProofTrace m p) (r : ProofTraceRoster m Γ) :
    readyRoster (ProofTraceRoster.cons h r) ↔ readyTrace h ∧ readyRoster r := Iff.rfl

@[simp] theorem readyNil (m : Nat) : readyRoster (ProofTraceRoster.nil (grade:=m)) := True.intro

@[simp] theorem readyApp {m p q} (f : ProofTrace m (.imp p q)) (a : ProofTrace m p) :
    readyTrace (ProofTrace.app f a) ↔ readyTrace f ∧ readyTrace a := Iff.rfl

@[simp] theorem readyCast {m p q} (h : p=q) (d : ProofTrace m p) :
    readyTrace (ProofTrace.cast h d) ↔ readyTrace d := Iff.rfl

@[simp] theorem readyDirect {m p} (d : Proof [] p) (h : d.need=0) :
    readyTrace (ProofTrace.direct (grade:=m) d h) := True.intro

@[simp] theorem readyDNE (m n : Nat) (Q : Formula) :
    readyTrace (ProofTrace.dne m n Q) := True.intro
@[simp] theorem readyEq (m n : Nat) (P : Formula) (k e f v w : Nat)
    (h : (e=v ∧ f=w) ∨ (e=w ∧ f=v)) :
    readyTrace (ProofTrace.eqTransport m n P k e f v w h) := True.intro
@[simp] theorem readyInduction (m n : Nat) (Q : Formula) :
    readyTrace (ProofTrace.inductionClose m n Q) := True.intro
@[simp] theorem readyLeast (m i : Nat) (hi : i<m) (Q : Formula) :
    readyTrace (ProofTrace.rowLeastness m i hi Q) := True.intro

-- Complete the finite, nonrecursive source proof schemas first.
@[simp] theorem readyGoodExtension (m : Nat) (M P : Formula) : readyTrace (ProofTrace.goodExtension m M P) := by
  unfold ProofTrace.goodExtension
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyRepeatGlobal (m : Nat) (M G : Formula) : readyTrace (ProofTrace.repeatGlobal m M G) := by
  unfold ProofTrace.repeatGlobal
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyBoundGlobal (m : Nat) (M P : Formula) : readyTrace (ProofTrace.boundGlobal m M P) := by
  unfold ProofTrace.boundGlobal
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyDomainPrefix (m : Nat) (S : Formula) : readyTrace (ProofTrace.domainPrefix m S) := by
  unfold ProofTrace.domainPrefix
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyDomainExtension (m : Nat) (S : Formula) : readyTrace (ProofTrace.domainExtension m S) := by
  unfold ProofTrace.domainExtension
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyRepeatPrefix (m : Nat) (S : Formula) : readyTrace (ProofTrace.repeatPrefix m S) := by
  unfold ProofTrace.repeatPrefix
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyBoundPrefix (m : Nat) (S : Formula) : readyTrace (ProofTrace.boundPrefix m S) := by
  unfold ProofTrace.boundPrefix
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyBoundLegal (m : Nat) (S : Formula) : readyTrace (ProofTrace.boundLegal m S) := by
  unfold ProofTrace.boundLegal
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyZeroGood (m : Nat) (M P : Formula) : readyTrace (ProofTrace.zeroGood m M P) := by
  unfold ProofTrace.zeroGood
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyZeroCase (m : Nat) (M P : Formula) : readyTrace (ProofTrace.zeroCase m M P) := by
  unfold ProofTrace.zeroCase
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyBoundEq (m : Nat) (M P : Formula) : readyTrace (ProofTrace.boundEq m M P) := by
  unfold ProofTrace.boundEq
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyBoundSmall (m : Nat) (S P : Formula) : readyTrace (ProofTrace.boundSmall m S P) := by
  unfold ProofTrace.boundSmall
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyNativeExtension (m : Nat) (S P : Formula) : readyTrace (ProofTrace.nativeExtension m S P) := by
  unfold ProofTrace.nativeExtension
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyNativeRepeat (m : Nat) (S P : Formula) : readyTrace (ProofTrace.nativeRepeat m S P) := by
  unfold ProofTrace.nativeRepeat
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyBoundRepeat (m : Nat) (S P : Formula) : readyTrace (ProofTrace.boundRepeat m S P) := by
  unfold ProofTrace.boundRepeat
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyWordElimination (m : Nat) (S P : Formula) : readyTrace (ProofTrace.wordElimination m S P) := by
  unfold ProofTrace.wordElimination
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyPrincipalBound (m : Nat) (S P : Formula) : readyTrace (ProofTrace.principalBound m S P) := by
  unfold ProofTrace.principalBound
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyWordTI (m : Nat) (S P : Formula) : readyTrace (ProofTrace.wordTI m S P) := by
  unfold ProofTrace.wordTI
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyWordSchema (m : Nat) (S P : Formula) : readyTrace (ProofTrace.wordTISchema m S P) := by
  unfold ProofTrace.wordTISchema
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readySliceTI (m i : Nat) (D Q : Formula) : readyTrace (ProofTrace.sliceTI m i D Q) := by
  unfold ProofTrace.sliceTI
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readySectorCross (m i j : Nat) (hij : i<j) (D E : Formula) : readyTrace (ProofTrace.sectorCross m i j hij D E) := by
  unfold ProofTrace.sectorCross
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyOrderedUnion (m : Nat) (A B L P : Formula) : readyTrace (ProofTrace.orderedUnion m A B L P) := by
  unfold ProofTrace.orderedUnion
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

@[simp] theorem readyRowTI (m i : Nat) (hi : i<m) (Q : Formula) : readyTrace (ProofTrace.rowTI m i hi Q) := by
  unfold ProofTrace.rowTI
  repeat' first | apply And.intro | exact True.intro | constructor | assumption


theorem readyImp {m p q} (f : RowProgram m (.imp p q)) (a : RowProgram m p)
    (hf : readyProgram f) (ha : readyProgram a) : readyProgram (f.impE a) := ⟨hf,ha⟩

theorem readyLogic {m p} (d : ScopedProof [] p 0) : readyProgram (RowProgram.logic (m:=m) d) := True.intro

theorem readyCompile {m Γ p} (d : ScopedProof Γ p 0) (r : RowRoster m Γ)
    (h : readyRowRoster r) : readyProgram (RowRoster.compile d r) := h

theorem readyRowCons {m p Γ} (d : RowProgram m p) (r : RowRoster m Γ)
    (h : readyProgram d) (k : readyRowRoster r) : readyRowRoster (RowRoster.cons d r) := ⟨h,k⟩

theorem readyRowNil (m : Nat) : readyRowRoster (RowRoster.nil m) := True.intro

theorem readyMapNat (m : Nat) (F : Nat→Formula) (P : Nat→Prop)
    (f : ∀ i, P i→RowProgram m (F i)) (h : ∀ i hi, readyProgram (f i hi))
    (xs : List Nat) (hs : ∀ i∈xs,P i) :
    readyRowRoster (RowRoster.mapNat m F P f xs hs) := by
  induction xs with
  | nil=>exact readyRowNil _
  | cons i xs ih=>
    rw [RowRoster.mapNat]
    exact readyRowCons _ _ (h _ _) (ih _)

theorem readyArithProgram (m : Nat) (a : ExtendedIDAxiom rowPrefixSignature m)
    (hb : a.numericBounded prefixLimit) (h : ArithmeticReady a.formula) :
    readyProgram (RowProgram.arithmetic m a hb) := h

theorem readyDNEProgram (m n : Nat) (Q : Formula) : readyProgram (RowProgram.dne m n Q) := True.intro
theorem readySliceLift (m i : Nat) (D Q : Formula) : readyProgram (RowProgram.sliceLift m i D Q) := readySliceTI m i D Q
theorem readyUnionLift (m : Nat) (A B L P : Formula) : readyProgram (RowProgram.unionLift m A B L P) := readyOrderedUnion m A B L P
theorem readyCrossSector (m i j : Nat) (h : i<j) (D E : Formula) : readyProgram (RowProgram.crossSector m i j h D E) :=
  readySectorCross m i j h D E
theorem readyEmptySector (m : Nat) (L P : Formula) : readyProgram (RowProgram.emptySector m L P) := ⟨True.intro,True.intro⟩
theorem readyRowTIProgram (m i : Nat) (hi : i<m) (Q : Formula) : readyProgram (RowProgram.rowTI m i hi Q) := readyRowTI m i hi Q
theorem readyWordLift (m : Nat) (S P : Formula) (d : RowProgram m (transfinite S principalLtAtom (boundInvariant (wordDomain S) P)))
    (h : readyProgram d) : readyProgram (RowProgram.wordLift m S P d) := ⟨readyWordSchema m S P,h⟩
theorem readyConjLeft (m : Nat) (A B : Formula) : readyProgram (RowProgram.conjLeftSub m A B) := ⟨True.intro,True.intro⟩
theorem readyConjRight (m : Nat) (A B : Formula) : readyProgram (RowProgram.conjRightSub m A B) := ⟨True.intro,True.intro⟩
theorem readyRestrict (m : Nat) (A B L P : Formula) (hsub : RowProgram m (subset A B))
    (hti : RowProgram m (transfinite B L (.imp A P)))
    (hs : readyProgram hsub) (ht : readyProgram hti) : readyProgram (RowProgram.restrict m A B L P hsub hti) :=
  ⟨⟨True.intro,ht⟩,hs⟩
theorem readySubsetTrans (m : Nat) (A B C : Formula) (h1 : RowProgram m (subset A B)) (h2 : RowProgram m (subset B C))
    (ha : readyProgram h1) (hb : readyProgram h2) : readyProgram (RowProgram.subsetTrans m A B C h1 h2) :=
  ⟨⟨True.intro,ha⟩,hb⟩

theorem readySectorCrossAll (m : Nat) (D : Nat→Formula) (j : Nat) (E : Formula)
    (n : Nat) (hn : n≤j) : readyProgram (sectorCrossAll m D j E n hn) := by
  induction n with
  | zero=>exact readyLogic _
  | succ n ih=>
    rw [sectorCrossAll]
    exact readyImp _ _ (readyImp _ _ (readyLogic _) (ih _)) (readyCrossSector _ _ _ _ _ _)

theorem readySectorSumTI (m : Nat) (D : Nat→Formula) (Q : Formula) (n : Nat)
    (h : ∀ i, i<n→RowProgram m (transfinite (D i) wordLtAtom (pullbackFormula i Q)))
    (hh : ∀ i hi, readyProgram (h i hi)) :
    readyProgram (sectorSumTI m D Q n h) := by
  induction n with
  | zero=>exact readyEmptySector _ _ _
  | succ n ih=>
    rw [sectorSumTI]
    apply readyImp
    · apply readyImp
      · apply readyImp
        · exact readyUnionLift _ _ _ _ _
        · exact readySectorCrossAll _ _ _ _ _ _
      · apply ih
        intro i hi
        exact hh _ _
    · exact readyImp _ _ (readySliceLift _ _ _ _) (hh _ _)

theorem readyPriorProjection (grade i n : Nat) (hi : i<n) : readyProgram (priorProjection grade i n hi) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [priorProjection]
    split <;> rename_i h
    · subst i; exact readyConjRight _ _ _
    · exact readySubsetTrans _ _ _ _ _ _ (readyConjLeft _ _ _) (ih (by omega))

theorem readyHighPriorStep (grade j m : Nat) (hj : j<m) :
    readyProgram (highPriorStepProgram grade j m hj) := by
  unfold highPriorStepProgram readyProgram
  repeat' first | apply And.intro | exact True.intro | apply readyPriorProjection | constructor | assumption

theorem readyHighPrior (grade m n : Nat) (hn : n≤m) :
    readyProgram (highPriorProgram grade m n hn) := by
  induction n with
  | zero=>exact readyLogic _
  | succ n ih=>
    rw [highPriorProgram]
    exact readyImp _ _ (readyImp _ _ (readyLogic _) (ih _)) (readyHighPriorStep _ _ _ _)

theorem readyNestedPriorStep (grade l j : Nat) (hl : l<j) :
    readyProgram (nestedPriorStepProgram grade l j hl) := by
  unfold nestedPriorStepProgram readyProgram
  repeat' first | apply And.intro | exact True.intro | apply readyPriorProjection | constructor | assumption

theorem readyNestedPrior (grade j n : Nat) (hn : n≤j) :
    readyProgram (nestedPriorProgram grade j n hn) := by
  induction n with
  | zero=>exact readyLogic _
  | succ n ih=>
    rw [nestedPriorProgram]
    exact readyImp _ _ (readyImp _ _ (readyLogic _) (ih _)) (readyNestedPriorStep _ _ _ _)


theorem readyAllRowsProjection (grade i n : Nat) (hi : i<n) : readyProgram (allRowsProjection grade i n hi) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [allRowsProjection]
    split <;> rename_i h
    · subst i; exact readyConjRight _ _ _
    · exact readySubsetTrans _ _ _ _ _ _ (readyConjLeft _ _ _) (ih (by omega))

theorem readyPriorPrefix (grade i n : Nat) (hi : i≤n) : readyProgram (priorPrefix grade i n hi) := by
  induction n with
  | zero=>
    have h : i=0 := by omega
    subst i; exact readyLogic _
  | succ n ih=>
    rw [priorPrefix]
    split <;> rename_i h
    · subst i; exact readyLogic _
    · exact readySubsetTrans _ _ _ _ _ _ (readyConjLeft _ _ _) (ih (by omega))

theorem readyRowAppend {m Γ Δ} (r : RowRoster m Γ) (s : RowRoster m Δ)
    (h : readyRowRoster r) (k : readyRowRoster s) : readyRowRoster (r.append s) := by
  induction r with
  | empty=>exact k
  | push d r ih=>exact ⟨h.1,ih h.2⟩

theorem readySmallProjection (grade m i : Nat) (hi : i<m) :
    readyProgram (smallProjectionProgram grade m i hi) := by
  unfold smallProjectionProgram
  apply readyCompile
  apply readyRowAppend
  · apply readyMapNat; intro i h; exact readyDNEProgram _ _ _
  · apply readyMapNat; intro i h; exact readyDNEProgram _ _ _

theorem readySmallPriorLow (m i j : Nat) (hj : j<i) : readyProgram (smallPriorLowProgram m i j hj) := by
  unfold smallPriorLowProgram
  apply readyCompile
  exact readyRowCons _ _ (readyPriorProjection _ _ _ _) (readyRowCons _ _
    (readyDNEProgram _ _ _) (readyRowCons _ _ (readyDNEProgram _ _ _) (readyRowNil _)))

theorem readySmallPriorHigh (m i j : Nat) (hij : i≤j) (hj : j<m) :
    readyProgram (smallPriorHighProgram m i j hij hj) := by
  unfold smallPriorHighProgram
  apply readyCompile
  repeat' first | apply readyRowCons | apply readyArithProgram | apply readyNestedPrior | apply readySmallProjection |
    apply readyDNEProgram | apply readyRowNil | constructor | assumption

theorem readySmallPriorStep (m i j : Nat) (hj : j<m) : readyProgram (smallPriorStepProgram m i j hj) := by
  unfold smallPriorStepProgram
  split <;> rename_i h
  · exact readySmallPriorLow _ _ _ _
  · exact readySmallPriorHigh _ _ _ _ _

theorem readySmallPrior (m i n : Nat) (hn : n≤m) : readyProgram (smallPriorProgram m i n hn) := by
  induction n with
  | zero=>exact readyLogic _
  | succ n ih=>
    rw [smallPriorProgram]
    exact readyImp _ _ (readyImp _ _ (readyLogic _) (ih _)) (readySmallPriorStep _ _ _ _)

theorem readyUnionLeft (grade : Nat) (A B : Formula) : readyProgram (RowProgram.unionLeftSub grade A B) := ⟨True.intro,True.intro⟩
theorem readySectorContains (grade : Nat) (D : Nat→Formula) (i n : Nat) (hi : i<n) :
    readyProgram (sectorContains grade D i n hi) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    rw [sectorContains]
    split <;> rename_i h
    · subst i; exact readyLogic _
    · exact readySubsetTrans _ _ _ _ _ _ (ih (by omega)) (readyUnionLeft _ _ _)

theorem readyLowMember (grade m k i : Nat) (hi : i<m) :
    readyProgram (rnLowMemberProgram grade m k i hi) := by
  unfold rnLowMemberProgram readyProgram
  repeat' first | apply And.intro | exact True.intro | apply readyPriorProjection | constructor | assumption

theorem readyHighMember (grade m k : Nat) : readyProgram (rnHighMemberProgram grade m k) := by
  unfold rnHighMemberProgram readyProgram
  repeat' first | apply And.intro | exact True.intro | apply readyHighPrior | constructor | assumption

theorem readyTransport {m p q} (h : p=q) (d : RowProgram m p) (hd : readyProgram d) :
    readyProgram (h ▸ d) := by subst q; exact hd

theorem readyMpr {m p q} (h : RowProgram m q=RowProgram m p) (e : q=p)
    (d : RowProgram m p) (hd : readyProgram d) : readyProgram (Eq.mpr h d) := by
  subst q
  have he : h=rfl := Subsingleton.elim _ _
  rw [he]
  exact hd

theorem readySectorMember (grade m k i : Nat) (hi : i≤m) : readyProgram (rnSectorMemberProgram grade m k i hi) := by
  unfold rnSectorMemberProgram
  split <;> rename_i h
  · repeat' (apply readyMpr <;> try simp [rnAlphabet,h,rnLowMemberExact])
    exact readyLowMember _ _ _ _ _
  · have he : i=m := by omega
    subst i
    repeat' (apply readyMpr <;> try simp [rnAlphabet,rnHighMemberExact])
    exact readyHighMember _ _ _

theorem readyMemberSum (grade m k i : Nat) (hi : i<m+1) : readyProgram (rnMemberSumProgram grade m k i hi) := by
  unfold rnMemberSumProgram
  exact readyImp _ _ (readyImp _ _ (readyLogic _) (readySectorMember _ _ _ _ _)) (readySectorContains _ _ _ _ _)

theorem readyMemberPrograms (grade m k : Nat) : readyRowRoster (rnMemberPrograms grade m k) := by
  unfold rnMemberPrograms
  apply readyMapNat
  intro i hi
  exact readyMemberSum _ _ _ _ _

theorem readyCoverage (grade m k : Nat) : readyProgram (rnCoverageProgram grade m k) := by
  unfold rnCoverageProgram
  apply readyCompile
  repeat' first | apply readyRowCons | apply readyArithProgram | apply readyDNEProgram | apply readyMemberPrograms | constructor | assumption

theorem readyBaseSubset (grade m : Nat) : readyProgram (rnBaseSubsetProgram grade m) := by
  unfold rnBaseSubsetProgram readyProgram
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

theorem readyBaseTI (grade m : Nat) (P : Formula) : readyProgram (rnBaseTI grade m P) := by
  unfold rnBaseTI
  repeat' first | apply readyRestrict | apply readyBaseSubset | apply readyEmptySector

theorem readyRnTI (m k : Nat) (P : Formula) : readyProgram (rnTI m k P) := by
  induction k generalizing P with
  | zero=>exact readyBaseTI _ _ _
  | succ k ih=>
    rw [rnTI]
    apply readyRestrict
    · exact readyCoverage _ _ _
    · apply readyWordLift
      apply readySectorSumTI
      intro i hi
      split <;> rename_i h
      · repeat' (apply readyMpr <;> try simp [rnAlphabet,h])
        exact readyRowTIProgram _ _ _ _
      · have he : i=m := by omega
        subst i
        repeat' (apply readyMpr <;> try simp [rnAlphabet])
        apply readyRestrict
        · exact readyConjLeft _ _ _
        · exact ih _


theorem readySmallClosure (m k i : Nat) (hi : i<m) :
    readyProgram (smallClosureProgram m k i hi) := by
  unfold smallClosureProgram
  apply readyCompile
  repeat' first | apply readyRowCons | apply readySmallPrior | apply readyArithProgram |
    apply readyAllRowsProjection | apply readyDNEProgram | apply readyRowNil | constructor | assumption

theorem readySmallProgress (m k : Nat) : readyProgram (smallProgressProgram m k) := by
  unfold smallProgressProgram
  apply readyCompile
  apply readyMapNat
  intro i hi
  exact readySmallClosure _ _ _ _

theorem readyStrongNatUniversal (m : Nat) (Q : Formula) : readyProgram (strongNatUniversalProgram m Q) := by
  unfold strongNatUniversalProgram readyProgram
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

theorem readyStrongNat (m : Nat) (Q : Formula) : readyProgram (strongNatProgram m Q) := by
  unfold strongNatProgram readyProgram
  repeat' first | apply And.intro | exact True.intro | constructor | assumption

theorem readyRowClosure (m i : Nat) (hi : i<m) : readyProgram (RowProgram.rowClosure m i hi) := True.intro

theorem readyAllRowsMember (m k i : Nat) (hi : i<m) :
    readyProgram (allRowsMemberProgram m k i hi) := by
  unfold allRowsMemberProgram
  apply readyCompile
  repeat' first | apply readyRowCons | apply readyRowClosure | apply readyPriorPrefix |
    apply readySmallProjection | apply readyDNEProgram | apply readyRowNil

theorem readyAllRowsFromSmall (m k : Nat) : readyProgram (allRowsFromSmallProgram m k) := by
  unfold allRowsFromSmallProgram
  apply readyCompile
  apply readyMapNat
  intro i hi
  exact readyAllRowsMember _ _ _ _

theorem readyRnAllRowsProgress (m k : Nat) : readyProgram (rnAllRowsProgressProgram m k) := by
  unfold rnAllRowsProgressProgram
  apply readyCompile
  exact readyRowCons _ _ (readySmallProgress m k) (readyRowCons _ _
    (readyStrongNatUniversal m (smallAll m)) (readyRowCons _ _ (readyAllRowsFromSmall m k) (readyRowNil m)))

theorem readyRnAllRows (m k : Nat) : readyProgram (rnAllRowsProgram m k) := by
  unfold rnAllRowsProgram
  exact readyImp _ _ (readyRnTI _ _ _) (readyRnAllRowsProgress _ _)

theorem readyInternalClause (m k i : Nat) (hi : i<m)
    (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m)))
    (h : readyProgram hAll) : readyProgram (internalClauseProgram m k i hi hAll) := by
  unfold internalClauseProgram
  apply readyCompile
  repeat' first | apply readyRowCons | apply readyArithProgram | exact h | apply readyAllRowsProjection |
    apply readyDNEProgram | apply readyRowNil | constructor | assumption

theorem readyInternalRN (m k : Nat)
    (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m))) (h : readyProgram hAll) :
    readyProgram (internalRNProgram m k hAll) := by
  unfold internalRNProgram
  apply readyImp
  · exact readyStrongNat _ _
  · apply readyCompile
    apply readyMapNat
    intro i hi
    exact readyInternalClause _ _ _ _ _ h

theorem readyCutMember (m k : Nat) (hm : 0<m)
    (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m))) (h : readyProgram hAll) :
    readyProgram (cutMemberProgram m k hm hAll) := by
  unfold cutMemberProgram
  apply readyCompile
  repeat' first | apply readyRowCons | apply readyArithProgram | exact h | apply readyInternalRN |
    apply readyAllRowsProjection | apply readyDNEProgram | apply readyRowNil | constructor | assumption

theorem readyCutCoverage (m k : Nat) (hm : 0<m)
    (hAll : RowProgram m (subset (RNFormula m k) (allRowsConclusion m))) (h : readyProgram hAll) :
    readyProgram (cutCoverageProgram m k hm hAll) := by
  unfold cutCoverageProgram
  apply readyCompile
  exact readyRowCons _ _ (readyArithProgram _ _ _ (ArithmeticReady.cutTag m k))
    (readyRowCons _ _ (readyCutMember m k hm hAll h)
      (readyRowCons _ _ (readyDNEProgram _ _ _) (readyRowCons _ _ (readyDNEProgram _ _ _)
        (readyRowCons _ _ (readyDNEProgram _ _ _) (readyRowNil _)))))

theorem readyFiniteCut (m k : Nat) (hm : 0<m) (P : Formula) :
    readyTrace (finiteCutProofTrace m k hm P) := by
  unfold finiteCutProofTrace finiteCutTIProgram
  change readyProgram (finiteCutProgramFromAllRows m k hm P (rnAllRowsProgram m k))
  unfold finiteCutProgramFromAllRows
  apply readyRestrict
  · exact readyCutCoverage _ _ _ _ (readyRnAllRows _ _)
  · apply readyWordLift
    exact readyImp _ _ (readySliceLift _ _ _ _) (readyRowTIProgram _ _ _ _)

theorem readyTraceLeaves {m p} (d : ProofTrace m p) (h : readyTrace d) :
    ∀ a∈d.leaves, readyAxiom a.2 := by
  refine @ProofTrace.rec m
    (fun p d=>readyTrace d→∀ a∈d.leaves,readyAxiom a.2)
    (fun Γ r=>readyRoster r→∀ a∈r.leaves,readyAxiom a.2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ p d h
  · intro p a h b hb
    have he : b=⟨p,a⟩ := by simpa [ProofTrace.leaves] using hb
    subst b; exact h
  · intro Γ p d r ih h a ha
    exact ih h a ha
  · intro p d he h a ha; simp [ProofTrace.leaves] at ha
  · intro p q d e ih jh h a ha
    rcases List.mem_append.mp ha with hf|hg
    · exact ih h.1 a hf
    · exact jh h.2 a hg
  · intro p q he d ih h a ha
    exact ih h a ha
  · intro h a ha; simp [ProofTraceRoster.leaves] at ha
  · intro p Γ d r ih jh h a ha
    rcases List.mem_append.mp ha with hf|hg
    · exact ih h.1 a hf
    · exact jh h.2 a hg

theorem finiteCutArithmeticReady (m k : Nat) (hm : 0<m) (P : Formula)
    (a : ExtendedIDAxiom prefixSignature m) (ha : a∈finiteCutArithmeticRoster m k hm P) :
    ArithmeticReady a.formula := by
  unfold finiteCutArithmeticRoster ProofTrace.numericLeaves at ha
  obtain ⟨b,hb,he⟩ := List.mem_filterMap.mp ha
  have h := readyTraceLeaves _ (readyFiniteCut m k hm P) b hb
  obtain ⟨p,b⟩ := b
  cases b <;> simp [numericLeaf] at he
  rename_i c
  subst c
  exact h

#print axioms finiteCutArithmeticReady
end ParameterFreeReaders.ObjectID.PRAModel

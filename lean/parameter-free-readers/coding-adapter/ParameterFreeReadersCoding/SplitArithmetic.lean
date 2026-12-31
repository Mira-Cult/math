import ParameterFreeReadersCoding.RepeatArithmetic

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.Code Buchholz RowRealizability

theorem prefixRelationTruth (v z : Nat) :
    prefixTruth 0 [10,v,z] ↔ test prefixPR v z=1 := by
  rw [prefixTagged _ _ (by simp) (by decide),prefixDispatch]
  change test (packedBinaryPredPR prefixPR) (Aperture.KB.pack [v,z]) 0=1 ↔ _
  rw [packedBinaryPredExact]

/-- u,a,z,n,v,b,t, with the suffix t in register zero. The negative
disjunction says that if the repeated prefix is not z itself, its
remaining suffix starts with a strictly smaller principal. -/
def splitBoundMatrix : Formula :=
  .imp (.atom 0 [.lit 8,.var 5,.var 6,.var 4])
    (.imp (legalAtom (.var 4))
      ((repeatGraph (.var 6) (.var 5) (.var 3) (.var 2)).conj
        ((Formula.atom 0 [.lit 10,.var 2,.var 4]).conj
          (.imp (.imp (eqGraph 0 0 (.var 4) (.var 2)) .bot)
            ((Formula.atom 0 [.lit 2,.var 1,.var 5]).conj
              (.atom 0 [.lit 7,.var 2,.var 1,.var 0,.var 4]))))))

-- Fix the witness indexing: after u,a,z,n,v,b,t, n=3 and v=2.
def splitStatement : Formula :=
  .all (.all (.all (existsF (existsF (existsF (existsF splitBoundMatrix))))))

theorem splitBoundMatrixCorrect (ν : Nat → Nat)
    (hn : ν 3=eval3 splitCountPR (ν 6) (ν 5) (ν 4))
    (hv : ν 2=eval3 splitPrefixPR (ν 6) (ν 5) (ν 4))
    (hb : ν 1=eval3 splitHeadPR (ν 6) (ν 5) (ν 4))
    (ht : ν 0=eval3 splitTailPR (ν 6) (ν 5) (ν 4)) :
    formulaTruth prefixTruth ν splitBoundMatrix := by
  intro hExt hLegal hneg
  change prefixTruth 0 [8,ν 5,ν 6,ν 4] at hExt
  change unary legalPR (ν 4)=1 at hLegal
  have h := splitBoundWitness (uncode (ν 6)) (uncode (ν 4)) (principalDecode (ν 5))
    ((legalPRExact _).mp hLegal)
    (by simpa only [code_uncode,codePrincipalDecode] using (prefixBoundTruth _ _ _).mp hExt)
  dsimp only at h
  simp only [code_uncode,codePrincipalDecode,← hn,← hv,← hb,← ht] at h
  apply hneg
  · exact (repeatPrefixTruth _ _ _ _).mpr h.1
  · intro hneg'
    apply hneg'
    · exact (prefixRelationTruth _ _).mpr h.2.1
    · intro hneq hneg''
      rcases h.2.2 with he|⟨hsmall,hgraph⟩
      · exact hneq ((extTruthEq prefixOtherPR _ _).mpr he)
      · apply hneg''
        · apply (prefixPrincipalTruth _ _).mpr
          exact (principalCompareExact (principalDecode (ν 1)) (principalDecode (ν 5))).mp
            (by simpa only [codePrincipalDecode] using hsmall)
        · exact (prefixExtensionTruth _ _ _ _).mpr hgraph

theorem splitCountSlot (u a z : Nat) :
    prefixOp 3 u (encode a z)=eval3 splitCountPR u a z := by
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  change test (splitWitnessSlotPR splitCountPR) u (encode a z)=_
  exact splitWitnessSlotExact _ _ _ _

theorem splitPrefixSlot (u a z : Nat) :
    prefixOp 4 u (encode a z)=eval3 splitPrefixPR u a z := by
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  change test (splitWitnessSlotPR splitPrefixPR) u (encode a z)=_
  exact splitWitnessSlotExact _ _ _ _

theorem splitHeadSlot (u a z : Nat) :
    prefixOp 5 u (encode a z)=eval3 splitHeadPR u a z := by
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  change test (splitWitnessSlotPR splitHeadPR) u (encode a z)=_
  exact splitWitnessSlotExact _ _ _ _

theorem splitTailSlot (u a z : Nat) :
    prefixOp 6 u (encode a z)=eval3 splitTailPR u a z := by
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  change test (splitWitnessSlotPR splitTailPR) u (encode a z)=_
  exact splitWitnessSlotExact _ _ _ _

def splitWitnessTerm (p : Formula) (f : PR 3) (slot u a z : Nat)
    (hc : ∀ u a z, prefixOp slot u (encode a z)=eval3 f u a z)
    (hu : u∈(Formula.all p).vars) (ha : a∈(Formula.all p).vars) (hz : z∈(Formula.all p).vars) :
    WitnessTerm prefixOp p where
  term ρ := .prim slot (.var (ρ u)) (.prim (prefixSource.length+5) (.var (ρ a)) (.var (ρ z)))
  witness ν := eval3 f (ν u) (ν a) (ν z)
  typed := by
    intro ρ Γ h
    exact .prim (.var (h u hu) (natAtLevel 0))
      (.prim (.var (h a ha) (natAtLevel 0)) (.var (h z hz) (natAtLevel 0)))
  eval := by
    intro ρ ν E h
    rw [← hc,← prefixPairSlot]
    exact .prim (.var (h u hu)) (.prim (.var (h a ha)) (.var (h z hz)))

def splitCountWitness : WitnessTerm prefixOp (existsF (existsF (existsF splitBoundMatrix))) :=
  splitWitnessTerm _ splitCountPR 3 2 1 0 splitCountSlot (by decide) (by decide) (by decide)
def splitPrefixWitness : WitnessTerm prefixOp (existsF (existsF splitBoundMatrix)) :=
  splitWitnessTerm _ splitPrefixPR 4 3 2 1 splitPrefixSlot (by decide) (by decide) (by decide)
def splitHeadWitness : WitnessTerm prefixOp (existsF splitBoundMatrix) :=
  splitWitnessTerm _ splitHeadPR 5 4 3 2 splitHeadSlot (by decide) (by decide) (by decide)
def splitTailWitness : WitnessTerm prefixOp splitBoundMatrix :=
  splitWitnessTerm _ splitTailPR 6 5 4 3 splitTailSlot (by decide) (by decide) (by decide)

/-- Actual four-existential arithmetic witness plan. All outputs use
the finite PR split operations; no truth oracle supplies witnesses. -/
def splitPlan : SkolemPlan prefixOp prefixTruth splitStatement (fun _ => True) := by
  apply SkolemPlan.all
  apply SkolemPlan.all
  apply SkolemPlan.all
  apply SkolemPlan.exists splitCountWitness
  apply SkolemPlan.exists splitPrefixWitness
  apply SkolemPlan.exists splitHeadWitness
  apply SkolemPlan.exists splitTailWitness
  exact .qf (by simp [splitBoundMatrix,Formula.qf,Formula.conj,Formula.neg,repeatGraph,eqGraph,legalAtom])
    (fun ν h => splitBoundMatrixCorrect ν h.1.1.1.2 h.1.1.2 h.1.2 h.2)

def splitAxiom (m : Nat) : ExtendedIDAxiom prefixSignature m :=
  .skolem splitStatement (by decide) (by decide) splitPlan

theorem splitProgramReal (R : Candidate) (ν : Nat → Nat) :
    LevelTyped 0 [] (splitAxiom 0).program
      (splitStatement.readerType (rowAtomType arithmeticBaseTy 0)) ∧
    RealComp prefixOp (splitStatement.real prefixOp R
      (rowInterpretation prefixOp R prefixSignature.base 0) ν) (splitAxiom 0).program [] :=
  ⟨(splitAxiom 0).programLevelTyped,(splitAxiom 0).programReal R ν⟩

#print axioms splitBoundMatrixCorrect
#print axioms splitProgramReal

end ParameterFreeReaders.ObjectID

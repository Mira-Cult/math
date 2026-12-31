import ParameterFreeReadersCoding.PrefixArithmetic

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.Code Buchholz RowRealizability

theorem repeatPrefixTruth (u a n w : Nat) :
    prefixTruth 0 [9,u,a,n,w] ↔ eval3 repeatPrefixPR u a n=w := by
  rw [prefixTagged _ _ (by simp) (by decide),prefixDispatch]
  change test (packedTernaryGraphPR repeatPrefixPR) (Aperture.KB.pack [u,a,n,w]) 0=1 ↔ _
  exact packedTernaryGraphExact _ _ _ _ _

def repeatGraph (u a n w : Argument) : Formula := .atom 0 [.lit 9,u,a,n,w]

def repeatBaseMatrix : Formula :=
  .imp (repeatGraph (.var 2) (.var 1) (.lit 0) (.var 0))
    (eqGraph 0 0 (.var 0) (.var 2))

def repeatBaseStatement : Formula := .all (.all (.all repeatBaseMatrix))

theorem repeatBaseTruth (ν : Nat → Nat) : formulaTruth prefixTruth ν repeatBaseStatement := by
  intro u a w h
  change prefixTruth 0 [9,u,a,0,w] at h
  change prefixTruth 0 [0,w,u]
  have h' := (repeatPrefixTruth _ _ _ _).mp h
  rw [repeatPrefixZero] at h'
  exact (extTruthEq prefixOtherPR _ _).mpr h'.symm

/-- u,a,n,j,w,v: for a successor index j and its supplied repeated
prefix w, compute the previous repeated prefix v. -/
def repeatStepMatrix : Formula :=
  .imp (succGraph 0 (.var 3) (.var 2))
    (.imp (repeatGraph (.var 5) (.var 4) (.var 2) (.var 1))
      ((repeatGraph (.var 5) (.var 4) (.var 3) (.var 0)).conj
        (.atom 0 [.lit 6,.var 0,.var 4,.var 1])))

def repeatStepStatement : Formula := .all (.all (.all (.all (.all (existsF repeatStepMatrix)))))

theorem repeatStepMatrixCorrect (ν : Nat → Nat)
    (h : ν 0=eval3 repeatPrefixPR (ν 5) (ν 4) (ν 3)) :
    formulaTruth prefixTruth ν repeatStepMatrix := by
  intro hs hw hn
  change ν 2=ν 3+1 at hs
  change prefixTruth 0 [9,ν 5,ν 4,ν 2,ν 1] at hw
  change prefixTruth 0 [9,ν 5,ν 4,ν 3,ν 0] → ¬prefixTruth 0 [6,ν 0,ν 4,ν 1] at hn
  have hw' := (repeatPrefixTruth _ _ _ _).mp hw
  apply hn ((repeatPrefixTruth _ _ _ _).mpr h.symm)
  apply (prefixAppendOneTruth _ _ _).mpr
  rw [h,repeatPrefixStep,← hs,hw']

theorem repeatPrefixSlot (u a n : Nat) :
    prefixOp 2 u (encode a n)=eval3 repeatPrefixPR u a n := by
  unfold prefixOp
  rw [Numeric.dispatcherExact]
  change test repeatPrefixWitnessPR u (encode a n)=_
  exact repeatPrefixWitnessExact _ _ _

theorem prefixPairSlot (a n : Nat) :
    prefixOp (prefixSource.length+5) a n=encode a n := by
  have h := (extendedDispatchAppend prefixSource prefixOtherPR).base 5 (by decide) a n
  unfold prefixOp
  rw [h]
  exact pairPRExact a n

def repeatPrefixWitness : QFWitnessGenerator prefixOp prefixTruth repeatStepMatrix where
  term ρ := .prim 2 (.var (ρ 4)) (.prim (prefixSource.length+5) (.var (ρ 3)) (.var (ρ 2)))
  witness ν := eval3 repeatPrefixPR (ν 4) (ν 3) (ν 2)
  typed := by
    intro ρ Γ h
    exact .prim (.var (h 4 (by decide)) (natAtLevel 0))
      (.prim (.var (h 3 (by decide)) (natAtLevel 0)) (.var (h 2 (by decide)) (natAtLevel 0)))
  eval := by
    intro ρ ν E h
    rw [← repeatPrefixSlot,← prefixPairSlot]
    exact .prim (.var (h 4 (by decide)))
      (.prim (.var (h 3 (by decide))) (.var (h 2 (by decide))))
  correct := fun ν => repeatStepMatrixCorrect (numExtend _ ν) rfl

def repeatStepPlan : WitnessPlan prefixOp prefixTruth repeatStepStatement :=
  .all (.all (.all (.all (.all (.exists
    (by simp [repeatStepMatrix,Formula.qf,repeatGraph,Formula.conj,Formula.neg,succGraph])
    repeatPrefixWitness)))))

def repeatBaseAxiom (m : Nat) : ExtendedIDAxiom prefixSignature m :=
  .universal repeatBaseStatement
    (by simp [repeatBaseStatement,repeatBaseMatrix,Formula.universalQF,Formula.qf,repeatGraph,eqGraph])
    (by decide) (by decide) repeatBaseTruth

def repeatStepAxiom (m : Nat) : ExtendedIDAxiom prefixSignature m :=
  .witnessed repeatStepStatement (by decide) (by decide) repeatStepPlan

theorem repeatStepProgramReal (R : Candidate) (ν : Nat → Nat) :
    LevelTyped 0 [] (repeatStepAxiom 0).program
      (repeatStepStatement.readerType (rowAtomType arithmeticBaseTy 0)) ∧
    RealComp prefixOp (repeatStepStatement.real prefixOp R
      (rowInterpretation prefixOp R prefixSignature.base 0) ν) (repeatStepAxiom 0).program [] :=
  ⟨(repeatStepAxiom 0).programLevelTyped,(repeatStepAxiom 0).programReal R ν⟩

#print axioms repeatStepMatrixCorrect
#print axioms repeatStepProgramReal

end ParameterFreeReaders.ObjectID

import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.RNInduction

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code Buchholz RowRealizability

def natLTAtom (u t : Argument) : Formula := .atom 0 [.lit 13,u,t]
def fullGeneratorAtom (i : Nat) (t u : Argument) : Formula := .atom 0 [.lit 14,t,.lit i,u]

theorem rowNatLTTruth (u t : Nat) : rowPrefixTruth 0 [13,u,t] ↔ u<t := by
  rw [rowPrefixTagged _ _ (by simp) (by decide),rowPrefixDispatch]
  change test (packedBinaryPredPR (ltIf (.proj 0) (.proj 1) (inc .zero) .zero)) (pack [u,t]) 0=1 ↔ _
  rw [packedBinaryPredExact]
  unfold test
  rw [runLt]
  change (if u<t then 1 else 0)=1 ↔ u<t
  by_cases h : u<t <;> simp [h]

theorem rowGTruth (i t u : Nat) : rowPrefixTruth 0 [14,t,i,u] ↔ uncode u∈G i (uncode t) := by
  rw [rowPrefixTagged _ _ (by simp) (by decide),rowPrefixDispatch]
  change test (packedTernaryPredPR generatorPR) (pack [t,i,u]) 0=1 ↔ _
  rw [packedTernaryPredExact,generatorPRExact]
  by_cases h : uncode u∈G i (uncode t) <;> simp [h]

def natZeroStatement : Formula := .all (.imp (natLTAtom (.var 0) (.lit 0)) .bot)

theorem natZeroTruth (ν : Nat → Nat) : formulaTruth rowPrefixTruth ν natZeroStatement := by
  intro n h
  exact Nat.not_lt_zero n ((rowNatLTTruth _ _).mp h)

def natZeroAxiom (m : Nat) : ExtendedIDAxiom rowPrefixSignature m :=
  .universal natZeroStatement
    (by simp [natZeroStatement,Formula.universalQF,Formula.qf,natLTAtom]) (by decide) (by decide) natZeroTruth

def natSuccSplitBody : Formula :=
  .imp (succGraph 0 (.var 2) (.var 1))
    (.imp (natLTAtom (.var 0) (.var 1))
      (.imp (.imp (natLTAtom (.var 0) (.var 2)) .bot) (eqGraph 0 0 (.var 0) (.var 2))))
def natSuccSplitStatement : Formula := allClose 3 natSuccSplitBody

theorem natSuccSplitTruth (ν : Nat → Nat) : formulaTruth rowPrefixTruth ν natSuccSplitStatement := by
  intro n s t hs ht hn
  change s=n+1 at hs
  change rowPrefixTruth 0 [13,t,s] at ht
  change ¬rowPrefixTruth 0 [13,t,n] at hn
  change rowPrefixTruth 0 [0,t,n]
  have h1 := (rowNatLTTruth t s).mp ht
  have h2 : ¬t<n := fun h => hn ((rowNatLTTruth _ _).mpr h)
  exact (extTruthEq rowPrefixOtherPR _ _).mpr (by omega)

def natSuccSplitAxiom (m : Nat) : ExtendedIDAxiom rowPrefixSignature m :=
  .universal natSuccSplitStatement
    (by simp [natSuccSplitStatement,allClose,natSuccSplitBody,Formula.universalQF,Formula.qf,
      succGraph,natLTAtom,eqGraph]) (by decide) (by decide) natSuccSplitTruth

def belowNat (Q : Formula) : Formula :=
  .all (.imp (natLTAtom (.var 0) (.var 1)) (unaryAt Q 2 0))

def strongNatProgress (Q : Formula) : Formula := .all (.imp (belowNat Q) Q)
def strongNatStatement (Q : Formula) : Formula := .imp (strongNatProgress Q) (.all Q)

theorem belowNatZero (Q : Formula) :
    (belowNat Q).atNumeral 0=.all (.imp (natLTAtom (.var 0) (.lit 0)) Q) := by
  unfold belowNat Formula.atNumeral
  simp only [Formula.subst]
  rw [unaryAtUnderNumeral Q 1 0 (by decide),unaryAtOne]
  rfl

theorem belowNatShift (Q : Formula) :
    (belowNat Q).shift=.all (.imp (natLTAtom (.var 0) (.var 2)) (unaryAt Q 3 0)) := by
  unfold belowNat Formula.shift
  simp only [Formula.rename]
  have h : (unaryAt Q 2 0).rename (liftRen Nat.succ)=unaryAt Q 3 0 :=
    unaryAtRename Q _ rfl (fun i => by rfl)
  rw [h]
  rfl

theorem belowNatUnderY (Q : Formula) :
    underY (belowNat Q)=.all (.imp (natLTAtom (.var 0) (.var 1)) (unaryAt Q 3 0)) := by
  unfold belowNat underY
  simp only [Formula.rename]
  have h : (unaryAt Q 2 0).rename (liftRen (liftRen Nat.succ))=unaryAt Q 3 0 :=
    unaryAtRename Q _ rfl (fun i => by rfl)
  rw [h]
  rfl

def strongNatDNE1 (Q : Formula) : Formula := allClose 1 (dneStatement Q)
def strongNatDNE3 (Q : Formula) : Formula := allClose 3 (dneStatement (unaryAt Q 3 0))
def strongNatEq (Q : Formula) : Formula :=
  allClose 3 (eqTransportFormula 0 Q 3 0 2 2 0)

def strongNatRoster (Q : Formula) : List Formula :=
  [natZeroStatement,natSuccSplitStatement,strongNatDNE1 Q,strongNatDNE3 Q,strongNatEq Q,
    inductionStatement 0 (belowNat Q),strongNatProgress Q]

namespace ScopedProof

/-- Ordinary arithmetic strong induction built from the literal
successor-induction program. The finite source proof performs the
single boundary equality split, not a transfinite induction call. -/
def strongNatProof (Q : Formula) :
    ScopedProof (strongNatRoster Q) (.all Q) 0 := by
  let Γ := strongNatRoster Q
  let X := belowNat Q
  have hbase : ScopedProof Γ (X.atNumeral 0) 0 := by
    rw [belowNatZero]
    apply ScopedProof.allI
    apply ScopedProof.impI
    let Γ0 := natLTAtom (.var 0) (.lit 0)::Γ.map Formula.shift
    change ScopedProof Γ0 Q 1
    have hd := weakenLeft (q:=natLTAtom (.var 0) (.lit 0)) (openShifted
      (show ScopedProof Γ (strongNatDNE1 Q) 0 from .hyp 2 rfl))
    have hn := weakenLeft (q:=natLTAtom (.var 0) (.lit 0)) (openShifted
      (show ScopedProof Γ natZeroStatement 0 from .hyp 0 rfl))
    exact exfalso hd (.impE hn (.hyp 0 rfl))
  have hstep : ScopedProof Γ (inductionStep 0 X) 0 := by
    apply ScopedProof.allI
    apply ScopedProof.allI
    apply ScopedProof.impI
    apply ScopedProof.impI
    rw [belowNatUnderY]
    apply ScopedProof.allI
    apply ScopedProof.impI
    let S := succGraph 0 (.var 1) (.var 0)
    let H := X.shift
    let Γs := H::S::shiftContext 2 Γ
    let L := natLTAtom (.var 0) (.var 1)
    let Γt := L::Γs.map Formula.shift
    change ScopedProof Γt (unaryAt Q 3 0) 3
    have hIH : ScopedProof Γt (.all (.imp (natLTAtom (.var 0) (.var 3)) (unaryAt Q 4 0))) 3 := by
      have h : ScopedProof Γt X.shift.shift 3 :=
        weakenLeft (shift (show ScopedProof Γs H 2 from .hyp 0 rfl))
      rw [belowNatShift] at h
      unfold Formula.shift at h
      simp only [Formula.rename] at h
      have h1 : (unaryAt Q 3 0).rename (liftRen Nat.succ)=unaryAt Q 4 0 :=
        unaryAtRename Q _ rfl (fun i => by rfl)
      rw [h1] at h
      exact h
    have hPred := allE 0 (by decide) hIH
    have he : (Formula.imp (natLTAtom (.var 0) (.var 3)) (unaryAt Q 4 0)).inst 0 =
      .imp (natLTAtom (.var 0) (.var 2)) (unaryAt Q 3 0) := by
      change Formula.imp ((natLTAtom (.var 0) (.var 3)).inst 0) ((unaryAt Q 4 0).inst 0)=_
      rw [unaryAtInst]
      rfl
    rw [he] at hPred
    let open3 {q} (h : ScopedProof Γ (allClose 3 q) 0) : ScopedProof Γt q 3 :=
      weakenLeft (openShifted (weakenLeft (weakenLeft (openShifted (openShifted h)))))
    have hd := open3 (show ScopedProof Γ (strongNatDNE3 Q) 0 from .hyp 3 rfl)
    have hsplit := open3 (show ScopedProof Γ natSuccSplitStatement 0 from .hyp 1 rfl)
    have hEq := open3 (show ScopedProof Γ (strongNatEq Q) 0 from .hyp 4 rfl)
    have hp : ScopedProof Γt (shiftedFormula 3 (strongNatProgress Q)) 3 := by
      rw [← shiftedFormulaSucc,← shiftTwiceFormula]
      exact weakenLeft (shift (weakenLeft (weakenLeft (shift (shift
        (show ScopedProof Γ (strongNatProgress Q) 0 from .hyp 6 rfl))))))
    have hp' := specializeShifted [2] (by decide) hp
    have hm : shiftedSpecializeMap 3 [2]=unaryMap 3 2 := by
      funext i; cases i with
      | zero => rfl
      | succ i => exact shiftedSpecializeAbove 3 [2] i
    rw [hm] at hp'
    have hx : ScopedProof Γt (unaryAt X 3 2) 3 := by
      have h : ScopedProof Γt X.shift.shift 3 := weakenLeft (shift
        (show ScopedProof Γs H 2 from .hyp 0 rfl))
      rw [shiftTwiceFormula] at h
      have he : shiftedFormula 2 X=unaryAt X 3 2 := by
        unfold shiftedFormula unaryAt
        congr 1
        funext i
        cases i <;> rfl
      rwa [he] at h
    have hQn : ScopedProof Γt (unaryAt Q 3 2) 3 := .impE hp' hx
    apply ScopedProof.impE hd
    apply ScopedProof.impI
    let ΓN := (.imp (unaryAt Q 3 0) .bot)::Γt
    have hn : ScopedProof ΓN (.imp (unaryAt Q 3 0) .bot) 3 := .hyp 0 rfl
    have hNot : ScopedProof ΓN (.imp (natLTAtom (.var 0) (.var 2)) .bot) 3 := by
      apply ScopedProof.impI
      exact .impE (weakenLeft hn) (.impE (weakenLeft (weakenLeft hPred)) (.hyp 0 rfl))
    have hEqn := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE (weakenLeft hsplit)
      (show ScopedProof ΓN (succGraph 0 (.var 2) (.var 1)) 3 from .hyp 3 rfl)) (.hyp 1 rfl)) hNot
    exact .impE hn (.impE (.impE (weakenLeft hEq) hEqn) (weakenLeft hQn))
  have hAll : ScopedProof Γ (.all X) 0 :=
    .impE (.impE (show ScopedProof Γ (inductionStatement 0 X) 0 from .hyp 5 rfl) hbase) hstep
  apply ScopedProof.allI
  have hProg := openShifted (show ScopedProof Γ (strongNatProgress Q) 0 from .hyp 6 rfl)
  exact .impE hProg (openShifted hAll)

end ScopedProof

namespace RowProgram

def ordinaryInduction (m : Nat) (Q : Formula) : RowProgram m (inductionStatement 0 Q) where
  trace := ProofTrace.inductionClose m 0 Q
  level := by
    apply inductionStatementLevelTyped (rowAtomType arithmeticBaseTy m)
      (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
    have he := rowAtomTypeStable arithmeticBaseTy (i:=0) (n:=m) (s:=0) (Nat.zero_le _) (by decide)
    change LevelTyped m [] trueAtomTerm (rowAtomType arithmeticBaseTy m 0)
    rw [he]
    exact trueAtomLevelTyped m
  real Mdl R ν := inductionStatementReal Mdl.op R _ 0 Q ν Mdl.signature.succCode
    trueAtomTerm Mdl.signature.succCorrect (fun i E => Mdl.signature.expandedSuccReal Mdl.external R m i E) []

end RowProgram

def strongNatAxioms (Q : Formula) : List Formula :=
  [natZeroStatement,natSuccSplitStatement,strongNatDNE1 Q,strongNatDNE3 Q,strongNatEq Q,
    inductionStatement 0 (belowNat Q)]

def strongNatScoped (Q : Formula) : ScopedProof (strongNatAxioms Q) (strongNatStatement Q) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.weaken _ (ScopedProof.strongNatProof Q)
  intro p hp
  simp [strongNatRoster,strongNatAxioms] at hp ⊢
  rcases hp with h|h|h|h|h|h|h <;> simp [h]

def strongNatEqProgram (m : Nat) (Q : Formula) : RowProgram m (strongNatEq Q) :=
  ⟨ProofTrace.eqTransport m 3 Q 3 0 2 2 0 (Or.inr ⟨rfl,rfl⟩),closedEqTransportLevel m 3 Q 3 0 2 2 0,
    fun Mdl R ν => closedEqTransportReal m 3 Q 3 0 2 2 0 (Or.inr ⟨rfl,rfl⟩) Mdl R ν⟩

/-- Executable strong numerical induction, derived only from the
ordinary successor recursion and actual numeric comparison. -/
def strongNatProgram (m : Nat) (Q : Formula) : RowProgram m (strongNatStatement Q) :=
  RowRoster.compile (strongNatScoped Q)
    (RowRoster.cons (RowProgram.arithmetic m (natZeroAxiom m) (by prefix_bounded))
      (RowRoster.cons (RowProgram.arithmetic m (natSuccSplitAxiom m) (by prefix_bounded))
        (RowRoster.cons (RowProgram.dne m 1 Q)
          (RowRoster.cons (RowProgram.dne m 3 (unaryAt Q 3 0))
            (RowRoster.cons (strongNatEqProgram m Q)
              (RowRoster.cons (RowProgram.ordinaryInduction m (belowNat Q)) (RowRoster.nil m)))))))

#print axioms strongNatProgram
#print axioms ScopedProof.strongNatProof
#print axioms rowNatLTTruth
#print axioms rowGTruth

end ParameterFreeReaders.ObjectID

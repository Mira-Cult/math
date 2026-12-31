import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.RowPrefixABI
import ParameterFreeReadersCoding.OrderedUnionTI

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code Buchholz RowRealizability

def pairCrossBody (i j : Nat) : Formula :=
  .imp (principalPairAtom i (.var 3) (.var 1))
    (.imp (principalPairAtom j (.var 2) (.var 0))
      (.imp (.atom 0 [.lit 2,.var 0,.var 1]) .bot))
def pairCrossStatement (i j : Nat) : Formula := allClose 4 (pairCrossBody i j)

theorem pairCrossTruth (i j : Nat) (hij : i<j) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (pairCrossStatement i j) := by
  intro t u p q hp hq hlt
  exact principalPairCrossExact i j t u p q
    ((rowPrincipalPairTruth _ _ _).mp hp) ((rowPrincipalPairTruth _ _ _).mp hq) hij
    ((rowPrincipalCompareTruth _ _).mp hlt)

def pairCrossAxiom (m i j : Nat) (hij : i<j) : ExtendedIDAxiom rowPrefixSignature m :=
  .universal (pairCrossStatement i j)
    (by simp [pairCrossStatement,allClose,pairCrossBody,Formula.universalQF,Formula.qf,principalPairAtom])
    (by simp [pairCrossStatement,allClose,pairCrossBody,Formula.vars,Argument.vars,principalPairAtom])
    (by simp [pairCrossStatement,allClose,pairCrossBody,AvoidFrom,rowSymbol,principalPairAtom])
    (pairCrossTruth i j hij)

def crossPairFirstDNE (i : Nat) : Formula :=
  allClose 4 (dneStatement (principalPairAtom i (.var 1) (.var 3)))
def crossPairSecondDNE (j : Nat) : Formula :=
  allClose 4 (dneStatement (principalPairAtom j (.var 0) (.var 2)))

namespace ScopedProof

/-- Earlier and later existential principal sectors cannot cross in
the wrong direction, by literal unpacking of their actual pair codes. -/
def sectorCross (i j : Nat) (D E : Formula) :
    ScopedProof [pairCrossStatement i j,crossPairFirstDNE i,crossPairSecondDNE j]
      (crossStatement (sliceFormula i D) (sliceFormula j E) principalLtAtom) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [pairCrossStatement i j,crossPairFirstDNE i,crossPairSecondDNE j]
  let A := sliceFormula i D
  let B := sliceFormula j E
  let L := principalLtAtom
  let Γy := underY B::L::A.shift::shiftContext 2 Γ
  change ScopedProof Γy .bot 2
  have hA : ScopedProof Γy (sliceAt i D 2 1) 2 := by
    rw [← sliceFormulaAt,← unaryAtShiftSelf]
    exact .hyp 2 rfl
  apply existsElim (botDNE Γy 2) hA
  let Γt := sliceBody i D 2 1::Γy.map Formula.shift
  change ScopedProof Γt .bot 3
  have hB : ScopedProof Γt (sliceAt j E 3 1) 3 := by
    rw [← sliceFormulaAt,← unaryAtShift,← underYUnaryAt]
    exact weakenLeft (shift (show ScopedProof Γy (underY B) 2 from .hyp 0 rfl))
  apply existsElim (botDNE Γt 3) hB
  let Γu := sliceBody j E 3 1::Γt.map Formula.shift
  change ScopedProof Γu .bot 4
  let lift2 {q} (h : ScopedProof (shiftContext 2 Γ) q 2) : ScopedProof Γy q 2 :=
    weakenLeft (weakenLeft (weakenLeft h))
  let open4 {q} (h : ScopedProof Γ (allClose 4 q) 0) : ScopedProof Γu q 4 :=
    weakenLeft (openShifted (weakenLeft (openShifted (lift2 (openShifted (openShifted h))))))
  have hc2 : ScopedProof Γu ((principalPairAtom j (.var 0) (.var 2)).conj (unaryAt E 4 0)) 4 :=
    .hyp 0 rfl
  have hc1 : ScopedProof Γu ((principalPairAtom i (.var 1) (.var 3)).conj (unaryAt D 4 1)) 4 := by
    have h : ScopedProof Γu (sliceBody i D 2 1).shift 4 :=
      weakenLeft (shift (show ScopedProof Γt (sliceBody i D 2 1) 3 from .hyp 0 rfl))
    change ScopedProof Γu (((principalPairAtom i (.var 0) (.var 2)).conj (unaryAt D 3 0)).shift) 4 at h
    change ScopedProof Γu ((principalPairAtom i (.var 1) (.var 3)).conj ((unaryAt D 3 0).shift)) 4 at h
    rw [unaryAtShift] at h
    exact h
  have hP := conjLeft (open4 (show ScopedProof Γ (crossPairFirstDNE i) 0 from .hyp 1 rfl)) hc1
  have hQ := conjLeft (open4 (show ScopedProof Γ (crossPairSecondDNE j) 0 from .hyp 2 rfl)) hc2
  have hL : ScopedProof Γu (.atom 0 [.lit 2,.var 2,.var 3]) 4 :=
    shiftTwoHyp (b:=sliceBody i D 2 1) (c:=sliceBody j E 3 1)
      (show ScopedProof Γy L 2 from .hyp 1 rfl)
  have hC : ScopedProof Γu (shiftedFormula 4 (pairCrossStatement i j)) 4 := by
    rw [← shiftedFormulaSucc,← shiftedFormulaSucc]
    exact shiftTwoHyp (b:=sliceBody i D 2 1) (c:=sliceBody j E 3 1)
      (lift2 (shiftTimes (show ScopedProof Γ (pairCrossStatement i j) 0 from .hyp 0 rfl) 2))
  have hC' : ScopedProof Γu (.imp (principalPairAtom i (.var 1) (.var 3))
    (.imp (principalPairAtom j (.var 0) (.var 2))
      (.imp (.atom 0 [.lit 2,.var 2,.var 3]) .bot))) 4 :=
    specializeShifted [1,0,3,2] (by decide) hC
  exact .impE (.impE (.impE hC' hP) hQ) hL

end ScopedProof

def sectorCrossProgram (m i j : Nat) (hij : i<j) (D E : Formula) : ParameterFreeReaders.Term :=
  (ScopedProof.sectorCross i j D E).proof.linked [(pairCrossAxiom m i j hij).program,
    closedDNEProgram 4 (principalPairAtom i (.var 1) (.var 3)),
    closedDNEProgram 4 (principalPairAtom j (.var 0) (.var 2))]

theorem sectorCrossProgramLevel (m i j : Nat) (hij : i<j) (D E : Formula) :
    LevelTyped m [] (sectorCrossProgram m i j hij D E)
      ((crossStatement (sliceFormula i D) (sliceFormula j E) principalLtAtom).readerType
        (rowAtomType arithmeticBaseTy m)) := by
  apply (ScopedProof.sectorCross i j D E).proof.linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.sectorCross i j D E).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨(pairCrossAxiom m i j hij).programLevelTyped,?_,?_,True.intro⟩
  all_goals apply closedDNELevel
  all_goals intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem sectorCrossProgramReal (m i j : Nat) (hij : i<j) (D E : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((crossStatement (sliceFormula i D) (sliceFormula j E) principalLtAtom).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (sectorCrossProgram m i j hij D E) [] := by
  apply (ScopedProof.sectorCross i j D E).proof.linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.sectorCross i j D E).need)
  exact ⟨Mdl.axiomReal (pairCrossAxiom m i j hij) (by prefix_bounded) R ν,closedDNEReal Mdl.op R _ 4 _ ν,
    closedDNEReal Mdl.op R _ 4 _ ν,True.intro⟩

#print axioms sectorCrossProgramLevel
#print axioms sectorCrossProgramReal

end ParameterFreeReaders.ObjectID

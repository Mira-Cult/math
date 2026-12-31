import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.SectorCross
import ParameterFreeReadersCoding.SourceProofTracePrograms

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def crossJoinStatement (A B C L : Formula) : Formula :=
  .imp (crossStatement A C L) (.imp (crossStatement B C L)
    (crossStatement (unionFormula A B) C L))

namespace ScopedProof

def crossJoin (A B C L : Formula) : ScopedProof [] (crossJoinStatement A B C L) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [crossStatement B C L,crossStatement A C L]
  let U := unionFormula A B
  let Γy := underY C::L::U.shift::shiftContext 2 Γ
  change ScopedProof Γy .bot 2
  let lift2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γy q 2 :=
    weakenLeft (weakenLeft (weakenLeft (openShifted (openShifted h))))
  have hA : ScopedProof Γy (.imp A.shift (.imp L (.imp (underY C) .bot))) 2 :=
    lift2 (show ScopedProof Γ (crossStatement A C L) 0 from .hyp 1 rfl)
  have hB : ScopedProof Γy (.imp B.shift (.imp L (.imp (underY C) .bot))) 2 :=
    lift2 (show ScopedProof Γ (crossStatement B C L) 0 from .hyp 0 rfl)
  have hNA : ScopedProof Γy (.imp A.shift .bot) 2 := by
    apply ScopedProof.impI
    exact .impE (.impE (.impE (weakenLeft hA) (.hyp 0 rfl)) (.hyp 2 rfl)) (.hyp 1 rfl)
  exact .impE (.impE (.impE hB (.impE (.hyp 2 rfl) hNA)) (.hyp 1 rfl)) (.hyp 0 rfl)

def crossEmpty (C L : Formula) : ScopedProof [] (crossStatement .bot C L) 0 :=
  .allI (.allI (.impI (.impI (.impI (.hyp 2 rfl)))))

def emptyTI (L P : Formula) :
    ScopedProof [dneAll P] (transfinite .bot L P) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := Formula.bot::[progress .bot L P,dneAll P].map Formula.shift
  change ScopedProof Γ P 1
  have hd : ScopedProof Γ (dneStatement P) 1 :=
    weakenLeft (openShifted (show ScopedProof [progress .bot L P,dneAll P] (dneAll P) 0 from .hyp 1 rfl))
  exact exfalso hd (.hyp 0 rfl)

end ScopedProof

/-- A materialized theorem program and its actual type and realization
proof. No rank or accessibility certificate is a constructor field. -/
structure RowProgram (m : Nat) (p : Formula) where
  trace : ProofTrace m p
  level : LevelTyped m [] trace.term (p.readerType (rowAtomType arithmeticBaseTy m))
  real : ∀ (Mdl : PrefixModel) R ν, RealComp Mdl.op (p.real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) trace.term []

namespace RowProgram

def term {m p} (d : RowProgram m p) : ParameterFreeReaders.Term := d.trace.term

def impE {m p q} (f : RowProgram m (.imp p q)) (a : RowProgram m p) : RowProgram m q where
  trace := .app f.trace a.trace
  level := .app f.level a.level
  real Mdl R ν := evalApp (f.real Mdl R ν) (a.real Mdl R ν)

def logic {m p} (f : ScopedProof [] p 0) : RowProgram m p where
  trace := .linked f .nil
  level := f.proof.linkedLevelTyped (Nat.eq_zero_of_le_zero f.need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m) True.intro
  real _Mdl _R _ν := f.proof.linkedReal (Nat.eq_zero_of_le_zero f.need) True.intro

def sliceLift (m i : Nat) (D Q : Formula) : RowProgram m (sliceTIStatement i D Q) :=
  ⟨ProofTrace.sliceTI m i D Q,sliceTIProgramLevel m i D Q,sliceTIProgramReal m i D Q⟩

def unionLift (m : Nat) (A B L P : Formula) : RowProgram m (orderedUnionTIStatement A B L P) where
  trace := ProofTrace.orderedUnion m A B L P
  level := orderedUnionProgramLevel m (rowBaseType arithmeticBaseTy m)
    (fun s => ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
      ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩) A B L P
  real Mdl R ν := orderedUnionProgramReal Mdl.op R (rowBase Mdl.op R Mdl.base m) A B L P ν

def crossSector (m i j : Nat) (hij : i<j) (D E : Formula) :
    RowProgram m (crossStatement (sliceFormula i D) (sliceFormula j E) principalLtAtom) :=
  ⟨ProofTrace.sectorCross m i j hij D E,sectorCrossProgramLevel m i j hij D E,sectorCrossProgramReal m i j hij D E⟩

def emptySector (m : Nat) (L P : Formula) : RowProgram m (transfinite .bot L P) where
  trace := .linked (ScopedProof.emptyTI L P) traceRoster![ProofTrace.dne m 1 P]
  level := by
    apply (ScopedProof.emptyTI L P).proof.linkedLevelTyped
      (Nat.eq_zero_of_le_zero (ScopedProof.emptyTI L P).need)
      (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
    refine ⟨?_,True.intro⟩
    apply closedDNELevel
    intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
      ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩
  real Mdl R ν := (ScopedProof.emptyTI L P).proof.linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.emptyTI L P).need)
    ⟨closedDNEReal Mdl.op R _ 1 P ν,True.intro⟩

end RowProgram

def sectorSum (D : Nat → Formula) : Nat → Formula
  | 0 => .bot
  | n+1 => unionFormula (sectorSum D n) (sliceFormula n (D n))

/-- Actual finite recursion combining all earlier cross-sector
theorems; each arithmetic pair comparison is proved by the checker. -/
def sectorCrossAll (m : Nat) (D : Nat → Formula) (j : Nat) (E : Formula) :
    (n : Nat) → n≤j → RowProgram m
      (crossStatement (sectorSum D n) (sliceFormula j E) principalLtAtom)
  | 0,_ => RowProgram.logic (ScopedProof.crossEmpty _ _)
  | n+1,h =>
    (RowProgram.logic (ScopedProof.crossJoin (sectorSum D n) (sliceFormula n (D n))
      (sliceFormula j E) principalLtAtom)).impE (sectorCrossAll m D j E n (by omega)) |>.impE
      (RowProgram.crossSector m n j (by omega) (D n) E)

/-- Actual finite recursion producing TI for a sum of principal
sectors from one translated term-TI instance for each sector. -/
def sectorSumTI (m : Nat) (D : Nat → Formula) (Q : Formula) :
    (n : Nat) → (∀ i, i<n → RowProgram m (transfinite (D i) wordLtAtom (pullbackFormula i Q))) →
      RowProgram m (transfinite (sectorSum D n) principalLtAtom Q)
  | 0,_ => RowProgram.emptySector m principalLtAtom Q
  | n+1,h =>
    (RowProgram.unionLift m (sectorSum D n) (sliceFormula n (D n)) principalLtAtom Q).impE
      (sectorCrossAll m D n (D n) n (Nat.le_refl _)) |>.impE
      (sectorSumTI m D Q n (fun i hi => h i (by omega))) |>.impE
      ((RowProgram.sliceLift m n (D n) Q).impE (h n (Nat.lt_succ_self _)))

#print axioms sectorCrossAll
#print axioms sectorSumTI

end ParameterFreeReaders.ObjectID

import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.SectorSumTI
import ParameterFreeReadersCoding.BuchholzTIFormulas

namespace ParameterFreeReaders.ObjectID
open RowRealizability

namespace RowProgram

def restrict (m : Nat) (A B L P : Formula)
    (hsub : RowProgram m (subset A B))
    (hTI : RowProgram m (transfinite B L (.imp A P))) :
    RowProgram m (transfinite A L P) :=
  (logic (ScopedProof.discharge ⟨ProofData.restrictTI A B L P,
    Nat.le_of_eq (restrictTINeed A B L P)⟩)).impE hTI |>.impE hsub

def rowTI (m i : Nat) (hi : i<m) (Q : Formula) :
    RowProgram m (transfinite (rowAtom i (.var 0)) wordLtAtom Q) where
  trace := ProofTrace.rowTI m i hi Q
  level := literalTIReaderLevelTyped arithmeticBaseTy arithmeticBaseTyProperties hi Q
  real Mdl R ν := literalTIReaderReal Mdl.op R Mdl.base hi Q ν

def wordLift (m : Nat) (S P : Formula)
    (h : RowProgram m (transfinite S principalLtAtom (boundInvariant (wordDomain S) P))) :
    RowProgram m (transfinite (wordDomain S) wordLtAtom P) :=
  (show RowProgram m (.imp (transfinite S principalLtAtom (boundInvariant (wordDomain S) P))
      (transfinite (wordDomain S) wordLtAtom P)) from
    ⟨ProofTrace.wordTISchema m S P,wordTISchemaLevel m S P,wordTISchemaReal m S P⟩).impE h

def conjLeftSub (m : Nat) (A B : Formula) : RowProgram m (subset (A.conj B) A) where
  trace := .linked (show ScopedProof [dneAll A] (subset (A.conj B) A) 0 from
    .allI (.impI (ScopedProof.conjLeft (ScopedProof.weakenLeft
      (ScopedProof.openShifted (.hyp 0 rfl))) (.hyp 0 rfl)))) traceRoster![ProofTrace.dne m 1 A]
  level := by
    apply Proof.linkedLevelTyped
    · exact Nat.eq_zero_of_le_zero (show ScopedProof [dneAll A] (subset (A.conj B) A) 0 from
        .allI (.impI (ScopedProof.conjLeft (ScopedProof.weakenLeft
          (ScopedProof.openShifted (.hyp 0 rfl))) (.hyp 0 rfl)))).need
    · exact rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m
    · refine ⟨?_,True.intro⟩
      apply closedDNELevel
      intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
        ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
        rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩
  real Mdl R ν := by
    apply Proof.linkedReal
    · exact Nat.eq_zero_of_le_zero (show ScopedProof [dneAll A] (subset (A.conj B) A) 0 from
        .allI (.impI (ScopedProof.conjLeft (ScopedProof.weakenLeft
          (ScopedProof.openShifted (.hyp 0 rfl))) (.hyp 0 rfl)))).need
    · exact ⟨closedDNEReal Mdl.op R _ 1 A ν,True.intro⟩

end RowProgram

def RNBaseRoster (m : Nat) : List Formula :=
  [noPredecessorStatement,dneAll ((priorRows m).conj (ltAtom (.var 0) (.lit (Buchholz.code (Buchholz.B m 0))))),
    dneAll (ltAtom (.var 0) (.lit (Buchholz.code (Buchholz.B m 0))))]

namespace ScopedProof

def rnBaseEmpty (m : Nat) :
    ScopedProof (RNBaseRoster m) (subset (RNFormula m 0) .bot) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  let Γ := RNBaseRoster m
  let C := RNFormula m 0
  let Q := ltAtom (.var 0) (.lit (Buchholz.code (Buchholz.B m 0)))
  let U := (priorRows m).conj Q
  let Γt := C::Γ.map Formula.shift
  change ScopedProof Γt .bot 1
  have hC : ScopedProof Γt ((legalAtom (.var 0)).conj U) 1 := .hyp 0 rfl
  have hdU : ScopedProof Γt (dneStatement U) 1 :=
    weakenLeft (openShifted (show ScopedProof Γ (dneAll U) 0 from .hyp 1 rfl))
  have hdQ : ScopedProof Γt (dneStatement Q) 1 :=
    weakenLeft (openShifted (show ScopedProof Γ (dneAll Q) 0 from .hyp 2 rfl))
  have hQ := conjRight hdQ (conjRight hdU hC)
  have hn : ScopedProof Γt (.imp Q .bot) 1 :=
    weakenLeft (openShifted (show ScopedProof Γ noPredecessorStatement 0 from .hyp 0 rfl))
  exact .impE hn hQ

end ScopedProof

def rnBaseSubsetProgram (grade m : Nat) : RowProgram grade (subset (RNFormula m 0) .bot) where
  trace := .linked (ScopedProof.rnBaseEmpty m) traceRoster![ProofTrace.arithmetic (noPredecessorAxiom grade),
    ProofTrace.dne grade 1 ((priorRows m).conj (ltAtom (.var 0) (.lit (Buchholz.code (Buchholz.B m 0))))),
    ProofTrace.dne grade 1 (ltAtom (.var 0) (.lit (Buchholz.code (Buchholz.B m 0))))]
  level := by
    apply (ScopedProof.rnBaseEmpty m).proof.linkedLevelTyped
      (Nat.eq_zero_of_le_zero (ScopedProof.rnBaseEmpty m).need)
      (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties grade)
    refine ⟨(noPredecessorAxiom grade).programLevelTyped,?_,?_,True.intro⟩
    all_goals apply closedDNELevel
    all_goals intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
      ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) grade s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) grade s⟩
  real Mdl R ν := (ScopedProof.rnBaseEmpty m).proof.linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.rnBaseEmpty m).need)
    ⟨Mdl.axiomReal (noPredecessorAxiom grade) (by prefix_bounded) R ν,closedDNEReal Mdl.op R _ 1 _ ν,
      closedDNEReal Mdl.op R _ 1 _ ν,True.intro⟩

def rnBaseTI (grade m : Nat) (P : Formula) : RowProgram grade (transfinite (RNFormula m 0) wordLtAtom P) :=
  RowProgram.restrict grade (RNFormula m 0) .bot wordLtAtom P (rnBaseSubsetProgram grade m)
    (RowProgram.emptySector grade wordLtAtom (.imp (RNFormula m 0) P))

#print axioms RowProgram.wordLift
#print axioms RowProgram.rowTI
#print axioms rnBaseTI

end ParameterFreeReaders.ObjectID

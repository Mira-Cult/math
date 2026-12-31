import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.HeadArithmetic
import ParameterFreeReadersCoding.WordDomainPrograms

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- The zero word has no predecessors in the actual native relation,
independently of the domain and predicate used in the induction. -/
def zeroGood (M P : Formula) : Formula :=
  .all (.imp (ltAtom (.var 0) (.lit 0)) (.imp M P))

def zeroGoodDNE (P : Formula) : Formula := .all (dneStatement P)

namespace ScopedProof

def exfalso {Γ q n} (hd : ScopedProof Γ (dneStatement q) n) (hb : ScopedProof Γ .bot n) :
    ScopedProof Γ q n :=
  .impE hd (.impI (.weakenLeft hb))

def zeroGoodProof (M P : Formula) :
    ScopedProof [noPredecessorStatement,zeroGoodDNE P] (zeroGood M P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let L := ltAtom (.var 0) (.lit 0)
  let Γ := M::L::([noPredecessorStatement,zeroGoodDNE P].map Formula.shift)
  change ScopedProof Γ P 1
  have hL : ScopedProof Γ (.imp L .bot) 1 :=
    weakenLeft (weakenLeft (openShifted (show ScopedProof [noPredecessorStatement,zeroGoodDNE P]
      noPredecessorStatement 0 from .hyp 0 rfl)))
  have hd : ScopedProof Γ (dneStatement P) 1 :=
    weakenLeft (weakenLeft (openShifted (show ScopedProof [noPredecessorStatement,zeroGoodDNE P]
      (zeroGoodDNE P) 0 from .hyp 1 rfl)))
  exact exfalso hd (.impE hL (.hyp 1 rfl))

end ScopedProof

def zeroGoodSource (M P : Formula) :
    Proof [noPredecessorStatement,zeroGoodDNE P] (zeroGood M P) :=
  (ScopedProof.zeroGoodProof M P).proof

def zeroGoodProgram (m : Nat) (M P : Formula) : Term :=
  (zeroGoodSource M P).linked [(noPredecessorAxiom m).program, closedDNEProgram 1 P]

theorem zeroGoodProgramLevel (m : Nat) (M P : Formula) :
    LevelTyped m [] (zeroGoodProgram m M P)
      ((zeroGood M P).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (zeroGoodSource M P).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.zeroGoodProof M P).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨(noPredecessorAxiom m).programLevelTyped, ?_, True.intro⟩
  apply closedDNELevel
  intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem zeroGoodProgramReal (m : Nat) (M P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((zeroGood M P).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (zeroGoodProgram m M P) [] := by
  apply (zeroGoodSource M P).linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.zeroGoodProof M P).need)
  exact ⟨Mdl.axiomReal (noPredecessorAxiom m) (by prefix_bounded) R ν,
    closedDNEReal Mdl.op R _ 1 _ ν,True.intro⟩

#print axioms zeroGoodProgramLevel
#print axioms zeroGoodProgramReal

end ParameterFreeReaders.ObjectID

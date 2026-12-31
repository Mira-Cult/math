import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.PrefixClosureProof

namespace ParameterFreeReaders.ObjectID
open RowRealizability

theorem unaryAtShiftFour (P : Formula) (k v : Nat) :
    shifted4 (unaryAt P k v)=unaryAt P (k+4) (v+4) := by
  unfold shifted4
  rw [unaryAtShift,unaryAtShift,unaryAtShift,unaryAtShift]

def boundPrefixGlobal (S : Formula) : Formula :=
  .all (boundDomainPrepared (wordDomain S))

namespace ScopedProof

def boundPrefixClosure (S : Formula) :
    ScopedProof [domainPrefixConclusion S] (boundPrefixGlobal S) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  rw [unaryAtShiftFour]
  let Γ := [domainPrefixConclusion S]
  let Γ' := shiftContext 7 Γ
  change ScopedProof Γ' (.imp splitLocalPrefix
    (.imp (unaryAt (wordDomain S) 7 4) (unaryAt (wordDomain S) 7 2))) 7
  have h := shiftTimes (show ScopedProof Γ (domainPrefixConclusion S) 0 from .hyp 0 rfl) 7
  exact prefixClosureAt 2 4 (by decide) (by decide) h

end ScopedProof

def boundPrefixSource (S : Formula) :
    Proof [domainPrefixConclusion S] (boundPrefixGlobal S) :=
  (ScopedProof.boundPrefixClosure S).proof

def boundPrefixProgram (m : Nat) (S : Formula) : Term :=
  (boundPrefixSource S).linked [domainPrefixProgram m S]

theorem boundPrefixProgramLevel (m : Nat) (S : Formula) :
    LevelTyped m [] (boundPrefixProgram m S)
      ((boundPrefixGlobal S).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (boundPrefixSource S).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.boundPrefixClosure S).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  exact ⟨domainPrefixProgramLevel m S,True.intro⟩

theorem boundPrefixProgramReal (m : Nat) (S : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((boundPrefixGlobal S).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (boundPrefixProgram m S) [] := by
  apply (boundPrefixSource S).linkedReal (Nat.eq_zero_of_le_zero (ScopedProof.boundPrefixClosure S).need)
  exact ⟨domainPrefixProgramReal m S Mdl R ν,True.intro⟩

def boundLegalGlobal (S : Formula) : Formula := .all (boundLegalPrepared (wordDomain S))
def boundLegalDNE : Formula := allClose 3 (dneStatement (legalAtom (.var 0)))

namespace ScopedProof

def boundLegalClosure (S : Formula) :
    ScopedProof [boundLegalDNE] (boundLegalGlobal S) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  rw [unaryWordDomain]
  apply ScopedProof.impI
  let Γ := [boundLegalDNE]
  let Γ' := wordDomainAt S 3 0::shiftContext 3 Γ
  change ScopedProof Γ' (legalAtom (.var 0)) 3
  have hd : ScopedProof Γ' (dneStatement (legalAtom (.var 0))) 3 :=
    weakenLeft (openThree (show ScopedProof Γ boundLegalDNE 0 from .hyp 0 rfl))
  exact conjLeft hd (.hyp 0 rfl)

end ScopedProof

def boundLegalSource (S : Formula) :
    Proof [boundLegalDNE] (boundLegalGlobal S) :=
  (ScopedProof.boundLegalClosure S).proof

def boundLegalProgram (_m : Nat) (S : Formula) : Term :=
  (boundLegalSource S).linked [closedDNEProgram 3 (legalAtom (.var 0))]

theorem boundLegalProgramLevel (m : Nat) (S : Formula) :
    LevelTyped m [] (boundLegalProgram m S)
      ((boundLegalGlobal S).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (boundLegalSource S).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.boundLegalClosure S).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨?_,True.intro⟩
  apply closedDNELevel
  intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem boundLegalProgramReal (m : Nat) (S : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((boundLegalGlobal S).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (boundLegalProgram m S) [] := by
  apply (boundLegalSource S).linkedReal (Nat.eq_zero_of_le_zero (ScopedProof.boundLegalClosure S).need)
  exact ⟨closedDNEReal Mdl.op R _ 3 _ ν,True.intro⟩

#print axioms boundPrefixProgramLevel
#print axioms boundPrefixProgramReal
#print axioms boundLegalProgramLevel
#print axioms boundLegalProgramReal

end ParameterFreeReaders.ObjectID

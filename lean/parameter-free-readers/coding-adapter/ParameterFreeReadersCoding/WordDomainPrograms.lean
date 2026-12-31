import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.WordDomainProof
import ParameterFreeReaders.ClosedLogic

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def domainPrefixSource (S : Formula) :
    Proof (domainPrefixContext S) (domainPrefixConclusion S) :=
  (ScopedProof.domainPrefixProof S).proof

def domainPrefixProgram (m : Nat) (S : Formula) : Term :=
  (domainPrefixSource S).linked [
    (domainPrefixLegalAxiom m).program, (domainPrefixMemberAxiom m).program,
    closedDNEProgram 2 (legalAtom (.var 0)),
    closedDNEProgram 2 (wordMembersAt S 2 0)]

theorem domainPrefixProgramLevel (m : Nat) (S : Formula) :
    LevelTyped m [] (domainPrefixProgram m S)
      ((domainPrefixConclusion S).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (domainPrefixSource S).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.domainPrefixProof S).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨(domainPrefixLegalAxiom m).programLevelTyped,
    (domainPrefixMemberAxiom m).programLevelTyped, ?_, ?_, True.intro⟩
  all_goals apply closedDNELevel
  all_goals intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s => ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem domainPrefixProgramReal (m : Nat) (S : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((domainPrefixConclusion S).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (domainPrefixProgram m S) [] := by
  apply (domainPrefixSource S).linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.domainPrefixProof S).need)
  exact ⟨Mdl.axiomReal (domainPrefixLegalAxiom m) (by prefix_bounded) R ν,
    Mdl.axiomReal (domainPrefixMemberAxiom m) (by prefix_bounded) R ν,
    closedDNEReal Mdl.op R _ 2 _ ν,closedDNEReal Mdl.op R _ 2 _ ν,True.intro⟩

def domainExtensionSource (S : Formula) :
    Proof (domainExtensionContext S) (domainExtensionConclusion S) :=
  (ScopedProof.domainExtensionProof S).proof

def domainExtensionProgram (m : Nat) (S : Formula) : Term :=
  (domainExtensionSource S).linked [(domainExtensionMemberAxiom m).program,
    closedDNEProgram 4 (wordMembersAt S 4 0)]

theorem domainExtensionProgramLevel (m : Nat) (S : Formula) :
    LevelTyped m [] (domainExtensionProgram m S)
      ((domainExtensionConclusion S).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (domainExtensionSource S).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.domainExtensionProof S).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨(domainExtensionMemberAxiom m).programLevelTyped, ?_, True.intro⟩
  apply closedDNELevel
  intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s => ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem domainExtensionProgramReal (m : Nat) (S : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((domainExtensionConclusion S).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (domainExtensionProgram m S) [] := by
  apply (domainExtensionSource S).linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.domainExtensionProof S).need)
  exact ⟨Mdl.axiomReal (domainExtensionMemberAxiom m) (by prefix_bounded) R ν,
    closedDNEReal Mdl.op R _ 4 _ ν,True.intro⟩

#print axioms domainPrefixProgramLevel
#print axioms domainPrefixProgramReal
#print axioms domainExtensionProgramLevel
#print axioms domainExtensionProgramReal

end ParameterFreeReaders.ObjectID

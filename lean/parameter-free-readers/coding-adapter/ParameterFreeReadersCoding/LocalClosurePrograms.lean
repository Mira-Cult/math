import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.WordDomainPrograms

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code Buchholz RowRealizability

/-- The one-letter graph produces a genuine native word prefix. -/
def appendPrefixMatrix : Formula :=
  .imp (atPrefix (.var 2) (.var 1) (.var 0)) (prefixAtom (.var 2) (.var 0))
def appendPrefixStatement : Formula := allClose 3 appendPrefixMatrix

set_option maxHeartbeats 1000000 in
theorem appendPrefixTruth (ν : Nat → Nat) :
    formulaTruth prefixTruth ν appendPrefixStatement := by
  intro u a w h
  change prefixTruth 0 [6,u,a,w] at h
  change prefixTruth 0 [10,u,w]
  have he := (prefixAppendOneTruth _ _ _).mp h
  have he' := appendOneExact (uncode u) (principalDecode a)
  rw [code_uncode,codePrincipalDecode,he] at he'
  apply (prefixRelationTruth _ _).mpr
  have hp := prefixOfAppend (uncode u) [principalDecode a]
  rw [code_uncode,← he'] at hp
  exact hp

def appendPrefixAxiom (m : Nat) : ExtendedIDAxiom prefixSignature m :=
  .universal appendPrefixStatement
    (by simp [appendPrefixStatement,allClose,appendPrefixMatrix,Formula.universalQF,Formula.qf,
      atPrefix,prefixAtom]) (by decide) (by decide) appendPrefixTruth

/-- A reusable universally closed equality transport program, allowing
the equality atom to be stated in either direction. -/
def closedEqTransportProgram (n : Nat) (P : Formula) : ParameterFreeReaders.Term :=
  lamClose n (eqAtTerm P)

theorem closedEqTransportLevel (m n : Nat) (P : Formula) (k e f v w : Nat) :
    LevelTyped m [] (closedEqTransportProgram n P)
      ((allClose n (eqTransportFormula 0 P k e f v w)).readerType
        (rowAtomType arithmeticBaseTy m)) := by
  apply lamCloseLevel
  apply eqTransportLevel
  intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem closedEqTransportReal (m n : Nat) (P : Formula) (k e f v w : Nat)
    (h : (e=v ∧ f=w) ∨ (e=w ∧ f=v)) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((allClose n (eqTransportFormula 0 P k e f v w)).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (closedEqTransportProgram n P) [] := by
  apply lamCloseReal _ n ν []
  intro ν E
  apply eqTransportReal
  intro x hx
  rw [rowBaseStable Mdl.op R Mdl.base (i:=0) (Nat.zero_le _) (by decide)] at hx
  change Mdl.signature.expand Mdl.external 0 _ x at hx
  rw [Mdl.signature.expandLow Mdl.external (by decide)] at hx
  have he := Mdl.signature.eqTruth (ν e) (ν f) hx.2
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he
  · exact he.symm

#print axioms appendPrefixTruth
#print axioms closedEqTransportLevel
#print axioms closedEqTransportReal

end ParameterFreeReaders.ObjectID

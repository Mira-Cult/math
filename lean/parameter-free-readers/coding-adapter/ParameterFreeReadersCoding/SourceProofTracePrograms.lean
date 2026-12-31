import ParameterFreeReadersCoding.SourceProofTrace
import ParameterFreeReadersCoding.SectorCross
import ParameterFreeReadersCoding.OrderedUnionTI

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-! These are precisely the original finite source proof and axiom-roster
assemblies. The typed roster prevents accidental formula substitution;
their executable projection is checked against the already shipped terms. -/
namespace ProofTrace

def goodExtension (m : Nat) (M P : Formula) : ProofTrace m (goodExtensionStatement M P) :=
  .linked (ScopedProof.goodExtensionGlobal M P) traceRoster![arithmetic (prefixExistenceAxiom m)]

def repeatGlobal (m : Nat) (M G : Formula) : ProofTrace m (repeatGlobalStatement M G) :=
  .linked (ScopedProof.repeatGlobalProof M G) traceRoster![arithmetic (repeatBaseAxiom m),
    arithmetic (repeatStepAxiom m), inductionClose m 2 (repeatInvariant M G)]

def boundGlobal (m : Nat) (M P : Formula) : ProofTrace m (boundGlobalStatement M P) :=
  .linked (ScopedProof.boundGlobalProof M P) traceRoster![arithmetic (splitAxiom m)]

def domainPrefix (m : Nat) (S : Formula) : ProofTrace m (domainPrefixConclusion S) :=
  .linked (ScopedProof.domainPrefixProof S) traceRoster![arithmetic (domainPrefixLegalAxiom m),
    arithmetic (domainPrefixMemberAxiom m), dne m 2 (legalAtom (.var 0)), dne m 2 (wordMembersAt S 2 0)]

def domainExtension (m : Nat) (S : Formula) : ProofTrace m (domainExtensionConclusion S) :=
  .linked (ScopedProof.domainExtensionProof S) traceRoster![arithmetic (domainExtensionMemberAxiom m),
    dne m 4 (wordMembersAt S 4 0)]

def repeatPrefix (m : Nat) (S : Formula) : ProofTrace m (repeatPrefixGlobal S) :=
  .linked (ScopedProof.repeatPrefixClosure S) traceRoster![arithmetic (appendPrefixAxiom m),domainPrefix m S]

def boundPrefix (m : Nat) (S : Formula) : ProofTrace m (boundPrefixGlobal S) :=
  .linked (ScopedProof.boundPrefixClosure S) traceRoster![domainPrefix m S]

def boundLegal (m : Nat) (S : Formula) : ProofTrace m (boundLegalGlobal S) :=
  .linked (ScopedProof.boundLegalClosure S) traceRoster![dne m 3 (legalAtom (.var 0))]

def zeroGood (m : Nat) (M P : Formula) : ProofTrace m (ObjectID.zeroGood M P) :=
  .linked (ScopedProof.zeroGoodProof M P) traceRoster![arithmetic (noPredecessorAxiom m),dne m 1 P]

def zeroCase (m : Nat) (M P : Formula) :
    ProofTrace m (.imp (wordProgress M P) (zeroCaseStatement M P)) :=
  .linked (zeroCaseScoped M P) traceRoster![arithmetic (zeroEqualityNoPredAxiom m),
    dne m 2 (unaryAt P 2 0)]

def boundEq (m : Nat) (M P : Formula) :
    ProofTrace m (.imp (wordProgress M P) (boundEqGlobal M P)) :=
  .linked (boundEqScoped M P) traceRoster![eqTransport m 7 (goodTemplate M P) 7 4 2 2 4 (Or.inr ⟨rfl,rfl⟩)]

def boundSmall (m : Nat) (S P : Formula) : ProofTrace m (boundSmallGlobal S P) :=
  .linked (ScopedProof.boundSmallClosure S P) traceRoster![domainExtension m S,arithmetic (prefixBoundAxiom m)]

def nativeExtension (m : Nat) (S P : Formula) :
    ProofTrace m (.imp (wordProgress (wordDomain S) P) (nativeExtensionStatement S P)) :=
  let M := wordDomain S
  .linked (nativeExtensionScoped S P) traceRoster![
    goodExtension m (unaryAt M 4 0) (unaryAt P 4 0),domainExtension m S,
    arithmetic (prefixBoundAxiom m), eqTransport m 4 (goodTemplate M P) 4 0 3 3 0 (Or.inr ⟨rfl,rfl⟩),
    dne m 4 (unaryAt P 4 0),dne m 6 prefixPrincipalClause,dne m 6 prefixGraphClause]

def nativeRepeat (m : Nat) (S P : Formula) :
    ProofTrace m (.imp (wordProgress (wordDomain S) P) (nativeRepeatStatement S P)) :=
  let M := wordDomain S
  let G := goodTemplate M P
  .linked (nativeRepeatScoped S P) traceRoster![repeatGlobal m M G, repeatPrefix m S,
    eqTransport m 3 G 3 0 2 2 0 (Or.inr ⟨rfl,rfl⟩),dne m 5 (unaryAt G 5 0),nativeExtension m S P]

def boundRepeat (m : Nat) (S P : Formula) :
    ProofTrace m (.imp (wordProgress (wordDomain S) P) (boundRepeatGlobal S P)) :=
  .linked (boundRepeatScoped S P) traceRoster![nativeRepeat m S P]

def wordElimination (m : Nat) (S P : Formula) : ProofTrace m (wordEliminationStatement S P) :=
  .linked (wordEliminationScoped S P) traceRoster![arithmetic (headAxiom m),zeroGood m (wordDomain S) P,
    zeroCase m (wordDomain S) P,dne m 1 P,dne m 2 headMemberClause,dne m 2 headBoundClause,
    dne m 2 (wordMembersAt S 2 1)]

def principalBound (m : Nat) (S P : Formula) :
    ProofTrace m (.imp (wordProgress (wordDomain S) P) (principalBoundProgress S (wordDomain S) P)) :=
  let M := wordDomain S
  .linked (principalBoundScoped S P) traceRoster![boundGlobal m M P,
    dne m 3 (unaryAt P 3 0),boundLegal m S,boundSmall m S P,boundEq m M P,
    boundRepeat m S P,boundPrefix m S]

def wordTI (m : Nat) (S P : Formula) : ProofTrace m (wordTIStatement S P) :=
  .linked (wordTIScoped S P) traceRoster![principalBound m S P,wordElimination m S P]

def wordTISchema (m : Nat) (S P : Formula) :
    ProofTrace m (.imp (transfinite S principalLtAtom (boundInvariant (wordDomain S) P))
      (transfinite (wordDomain S) wordLtAtom P)) :=
  .cast (wordTIStatementExact S P) (wordTI m S P)

def sliceTI (m i : Nat) (D Q : Formula) : ProofTrace m (sliceTIStatement i D Q) :=
  .linked (sliceTIScoped i D Q) traceRoster![arithmetic (pairOrderAxiom m i),
    dne m 4 (principalPairAtom i (.var 0) (.var 1)),dne m 4 (unaryAt D 4 0),
    dne m 3 (unaryAt Q 3 0),dne m 2 (principalPairAtom i (.var 0) (.var 1)),
    dne m 2 (unaryAt D 2 0),dne m 1 Q]

def sectorCross (m i j : Nat) (hij : i<j) (D E : Formula) :
    ProofTrace m (crossStatement (sliceFormula i D) (sliceFormula j E) principalLtAtom) :=
  .linked (ScopedProof.sectorCross i j D E) traceRoster![arithmetic (pairCrossAxiom m i j hij),
    dne m 4 (principalPairAtom i (.var 1) (.var 3)),dne m 4 (principalPairAtom j (.var 0) (.var 2))]

def orderedUnion (m : Nat) (A B L P : Formula) : ProofTrace m (orderedUnionTIStatement A B L P) :=
  .linked (orderedUnionScoped A B L P) traceRoster![dne m 1 B,dne m 2 (underY A),dne m 1 P]

def rowTI (m i : Nat) (hi : i<m) (Q : Formula) :
    ProofTrace m (transfinite (rowAtom i (.var 0)) wordLtAtom Q) :=
  .app (.app (.direct (actualRowTIProof i Q) (actualRowTIProof_need i Q))
    (rowLeastness m i hi (.imp (rowAtom i (.var 0)) Q))) (rowLeastness m i hi (guard i))

theorem wordTISchema_term (m : Nat) (S P : Formula) :
    (wordTISchema m S P).term=wordTIProgram m S P := rfl

theorem sliceTI_term (m i : Nat) (D Q : Formula) :
    (sliceTI m i D Q).term=sliceTIProgram m i D Q := rfl

theorem sectorCross_term (m i j : Nat) (hij : i<j) (D E : Formula) :
    (sectorCross m i j hij D E).term=sectorCrossProgram m i j hij D E := rfl

theorem orderedUnion_term (m : Nat) (A B L P : Formula) :
    (orderedUnion m A B L P).term=orderedUnionProgram A B L P := rfl

theorem rowTI_term (m i : Nat) (hi : i<m) (Q : Formula) :
    (rowTI m i hi Q).term=literalTIReader i Q := rfl

end ProofTrace

#print axioms ProofTrace.wordTISchema_term
#print axioms ProofTrace.rowTI_term

end ParameterFreeReaders.ObjectID

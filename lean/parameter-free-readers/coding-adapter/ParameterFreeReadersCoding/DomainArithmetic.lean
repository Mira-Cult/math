import ParameterFreeReadersCoding.SplitArithmetic

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Code Buchholz

theorem memberTruth (p t : Nat) :
    prefixTruth 0 [11,p,t] ↔ principalDecode p∈letters (uncode t) := by
  rw [prefixTagged _ _ (by simp) (by decide),prefixDispatch]
  change test (packedBinaryPredPR principalMemberPR) (Aperture.KB.pack [p,t]) 0=1 ↔ _
  rw [packedBinaryPredExact,← codePrincipalDecode p,← code_uncode t,principalMemberExact,
    decodePrincipalCode,uncode_code]

def memberAtom (p t : Argument) : Formula := .atom 0 [.lit 11,p,t]
def prefixAtom (u z : Argument) : Formula := .atom 0 [.lit 10,u,z]

def domainPrefixLegalMatrix : Formula := .imp (prefixAtom (.var 1) (.var 0))
  (.imp (legalAtom (.var 0)) (legalAtom (.var 1)))
def domainPrefixLegalStatement : Formula := .all (.all domainPrefixLegalMatrix)

theorem domainPrefixLegalTruth (ν : Nat → Nat) : formulaTruth prefixTruth ν domainPrefixLegalStatement := by
  intro u z hP hL
  change prefixTruth 0 [10,u,z] at hP
  change unary legalPR z=1 at hL
  change unary legalPR u=1
  apply (legalPRExact u).mpr
  apply prefixLegal (u:=uncode u) (z:=uncode z)
  · simpa [code_uncode] using (prefixRelationTruth _ _).mp hP
  · exact (legalPRExact _).mp hL

def domainPrefixMemberMatrix : Formula := .imp (prefixAtom (.var 2) (.var 1))
  (.imp (memberAtom (.var 0) (.var 2)) (memberAtom (.var 0) (.var 1)))
def domainPrefixMemberStatement : Formula := .all (.all (.all domainPrefixMemberMatrix))

theorem domainPrefixMemberTruth (ν : Nat → Nat) : formulaTruth prefixTruth ν domainPrefixMemberStatement := by
  intro u z p hP hM
  change prefixTruth 0 [10,u,z] at hP
  change prefixTruth 0 [11,p,u] at hM
  change prefixTruth 0 [11,p,z]
  apply (memberTruth _ _).mpr
  apply prefixMember (u:=uncode u) (z:=uncode z)
  · simpa [code_uncode] using (prefixRelationTruth _ _).mp hP
  · exact (memberTruth _ _).mp hM

def domainExtensionMemberMatrix : Formula :=
  .imp (.atom 0 [.lit 7,.var 3,.var 2,.var 1,.var 0]) (memberAtom (.var 2) (.var 0))
def domainExtensionMemberStatement : Formula := .all (.all (.all (.all domainExtensionMemberMatrix)))

theorem domainExtensionMemberTruth (ν : Nat → Nat) : formulaTruth prefixTruth ν domainExtensionMemberStatement := by
  intro u b v z h
  change prefixTruth 0 [7,u,b,v,z] at h
  change prefixTruth 0 [11,b,z]
  apply (memberTruth _ _).mpr
  apply prefixExtensionMember (uncode u) (principalDecode b) (uncode v) (uncode z)
  simpa [code_uncode,codePrincipalDecode] using (prefixExtensionTruth _ _ _ _).mp h

def domainPrefixLegalAxiom (m : Nat) : ExtendedIDAxiom prefixSignature m :=
  .universal domainPrefixLegalStatement
    (by simp [domainPrefixLegalStatement,domainPrefixLegalMatrix,Formula.universalQF,Formula.qf,prefixAtom,legalAtom])
    (by decide) (by decide) domainPrefixLegalTruth

def domainPrefixMemberAxiom (m : Nat) : ExtendedIDAxiom prefixSignature m :=
  .universal domainPrefixMemberStatement
    (by simp [domainPrefixMemberStatement,domainPrefixMemberMatrix,Formula.universalQF,Formula.qf,prefixAtom,memberAtom])
    (by decide) (by decide) domainPrefixMemberTruth

def domainExtensionMemberAxiom (m : Nat) : ExtendedIDAxiom prefixSignature m :=
  .universal domainExtensionMemberStatement
    (by simp [domainExtensionMemberStatement,domainExtensionMemberMatrix,Formula.universalQF,Formula.qf,memberAtom])
    (by decide) (by decide) domainExtensionMemberTruth

#print axioms domainPrefixLegalTruth
#print axioms domainPrefixMemberTruth
#print axioms domainExtensionMemberTruth

end ParameterFreeReaders.ObjectID

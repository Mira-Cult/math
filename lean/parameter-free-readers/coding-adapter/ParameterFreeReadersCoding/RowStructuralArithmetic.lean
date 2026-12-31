import ParameterFreeReadersCoding.NativeCodeInduction

namespace ParameterFreeReaders.ObjectID
open Aperture.Bridge Aperture.Batch Aperture.KB Aperture.Code Buchholz RowRealizability

def fLegalBody (j : Nat) : Formula :=
  .imp (legalAtom (.var 1)) (.imp (FAtom j (.var 1) (.var 0))
    ((legalAtom (.var 0)).conj (OAtom j (.var 0))))
def fLegalStatement (j : Nat) : Formula := allClose 2 (fLegalBody j)

theorem fLegalTruth (j : Nat) (ν : Nat → Nat) : formulaTruth rowPrefixTruth ν (fLegalStatement j) := by
  intro s u hs hu hn
  have h := F_legal j (uncode s) ((rowLegalTruth _).mp hs) ((rowFTruth _ _ _).mp hu)
  exact hn ((rowLegalTruth _).mpr h.1) ((rowOTruth _ _).mpr h.2)

def fLegalAxiom (grade j : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (fLegalStatement j)
    (by simp [fLegalStatement,allClose,fLegalBody,Formula.conj,Formula.neg,Formula.universalQF,
      Formula.qf,legalAtom,FAtom,OAtom])
    (by simp [fLegalStatement,allClose,fLegalBody,Formula.conj,Formula.neg,Formula.vars,
      Argument.vars,legalAtom,FAtom,OAtom])
    (by simp [fLegalStatement,allClose,fLegalBody,Formula.conj,Formula.neg,AvoidFrom,rowSymbol,
      legalAtom,FAtom,OAtom]) (fLegalTruth j)

def fNestedBody (l j : Nat) : Formula :=
  .imp (FAtom j (.var 2) (.var 1))
    (.imp (FAtom l (.var 1) (.var 0)) (FAtom l (.var 2) (.var 0)))
def fNestedStatement (l j : Nat) : Formula := allClose 3 (fNestedBody l j)

theorem fNestedTruth (l j : Nat) (hl : l<j) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (fNestedStatement l j) := by
  intro s u v hu hv
  exact (rowFTruth _ _ _).mpr (F_nested hl (uncode s) ((rowFTruth _ _ _).mp hu) ((rowFTruth _ _ _).mp hv))

def fNestedAxiom (grade l j : Nat) (hl : l<j) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (fNestedStatement l j)
    (by simp [fNestedStatement,allClose,fNestedBody,Formula.universalQF,Formula.qf,FAtom])
    (by simp [fNestedStatement,allClose,fNestedBody,Formula.vars,Argument.vars,FAtom])
    (by simp [fNestedStatement,allClose,fNestedBody,AvoidFrom,rowSymbol,FAtom])
    (fNestedTruth l j hl)

def fCodeBody (j : Nat) : Formula :=
  .imp (FAtom j (.var 1) (.var 0)) (natLTAtom (.var 0) (.var 1))
def fCodeStatement (j : Nat) : Formula := allClose 2 (fCodeBody j)

theorem fCodeTruth (j : Nat) (ν : Nat → Nat) : formulaTruth rowPrefixTruth ν (fCodeStatement j) := by
  intro s u h
  change rowPrefixTruth 2 [j,s,u] at h
  change rowPrefixTruth 0 [13,u,s]
  have hu := (rowFTruth _ _ _).mp h
  exact (rowNatLTTruth _ _).mpr (by
    simpa only [code_uncode] using code_G_lt j (uncode s) (F_subset_G j (uncode s) hu))

def fCodeAxiom (grade j : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (fCodeStatement j)
    (by simp [fCodeStatement,allClose,fCodeBody,Formula.universalQF,Formula.qf,FAtom,natLTAtom])
    (by simp [fCodeStatement,allClose,fCodeBody,Formula.vars,Argument.vars,FAtom,natLTAtom])
    (by simp [fCodeStatement,allClose,fCodeBody,AvoidFrom,rowSymbol,FAtom,natLTAtom]) (fCodeTruth j)

def fBelowBody (i j : Nat) : Formula :=
  .imp (OAtom i (.var 1)) (.imp (FAtom j (.var 1) (.var 0)) (ltAtom (.var 0) (.var 1)))
def fBelowStatement (i j : Nat) : Formula := allClose 2 (fBelowBody i j)

theorem fBelowTruth (i j : Nat) (hij : i≤j) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (fBelowStatement i j) := by
  intro s u hs hu
  exact (rowLTTruth _ _).mpr (((rowOTruth _ _).mp hs) (uncode u)
    (G_mono hij (uncode s) (F_subset_G j (uncode s) ((rowFTruth _ _ _).mp hu))))

def fBelowAxiom (grade i j : Nat) (hij : i≤j) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (fBelowStatement i j)
    (by simp [fBelowStatement,allClose,fBelowBody,Formula.universalQF,Formula.qf,FAtom,OAtom,ltAtom])
    (by simp [fBelowStatement,allClose,fBelowBody,Formula.vars,Argument.vars,FAtom,OAtom,ltAtom])
    (by simp [fBelowStatement,allClose,fBelowBody,AvoidFrom,rowSymbol,FAtom,OAtom,ltAtom])
    (fBelowTruth i j hij)

def oMonoStatement (i j : Nat) : Formula := .all (.imp (OAtom i (.var 0)) (OAtom j (.var 0)))

theorem oMonoTruth (i j : Nat) (hij : i≤j) (ν : Nat → Nat) :
    formulaTruth rowPrefixTruth ν (oMonoStatement i j) := by
  intro t ht
  apply (rowOTruth _ _).mpr
  intro u hu
  exact ((rowOTruth _ _).mp ht) u (G_mono hij (uncode t) hu)

def oMonoAxiom (grade i j : Nat) (hij : i≤j) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (oMonoStatement i j)
    (by simp [oMonoStatement,Formula.universalQF,Formula.qf,OAtom])
    (by simp [oMonoStatement,Formula.vars,Argument.vars,OAtom])
    (by simp [oMonoStatement,AvoidFrom,rowSymbol,OAtom]) (oMonoTruth i j hij)

def ltTransStatement : Formula :=
  allClose 3 (.imp (ltAtom (.var 0) (.var 1))
    (.imp (ltAtom (.var 1) (.var 2)) (ltAtom (.var 0) (.var 2))))

theorem ltTransTruth (ν : Nat → Nat) : formulaTruth rowPrefixTruth ν ltTransStatement := by
  intro t s u hu hs
  exact (rowLTTruth _ _).mpr (Buchholz.trans ((rowLTTruth _ _).mp hu) ((rowLTTruth _ _).mp hs))

def ltTransAxiom (grade : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal ltTransStatement
    (by simp [ltTransStatement,allClose,Formula.universalQF,Formula.qf,ltAtom])
    (by decide) (by decide) ltTransTruth

def fGZeroStatement (j : Nat) : Formula :=
  allClose 2 (.imp (FAtom j (.var 1) (.var 0)) (fullGeneratorAtom 0 (.var 1) (.var 0)))

theorem fGZeroTruth (j : Nat) (ν : Nat → Nat) : formulaTruth rowPrefixTruth ν (fGZeroStatement j) := by
  intro s u hu
  exact (rowGTruth _ _ _).mpr (G_mono (Nat.zero_le j) (uncode s)
    (F_subset_G j (uncode s) ((rowFTruth _ _ _).mp hu)))

def fGZeroAxiom (grade j : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal (fGZeroStatement j)
    (by simp [fGZeroStatement,allClose,Formula.universalQF,Formula.qf,FAtom,fullGeneratorAtom])
    (by simp [fGZeroStatement,allClose,Formula.vars,Argument.vars,FAtom,fullGeneratorAtom])
    (by simp [fGZeroStatement,allClose,AvoidFrom,rowSymbol,FAtom,fullGeneratorAtom]) (fGZeroTruth j)

def gZeroNestedStatement : Formula := allClose 3
  (.imp (fullGeneratorAtom 0 (.var 2) (.var 1))
    (.imp (fullGeneratorAtom 0 (.var 1) (.var 0)) (fullGeneratorAtom 0 (.var 2) (.var 0))))

theorem gZeroNestedTruth (ν : Nat → Nat) : formulaTruth rowPrefixTruth ν gZeroNestedStatement := by
  intro t u v hu hv
  exact (rowGTruth _ _ _).mpr (G_zero_nested (uncode t) ((rowGTruth _ _ _).mp hu)
    ((rowGTruth _ _ _).mp hv))

def gZeroNestedAxiom (grade : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal gZeroNestedStatement
    (by simp [gZeroNestedStatement,allClose,Formula.universalQF,Formula.qf,fullGeneratorAtom])
    (by decide) (by decide) gZeroNestedTruth

def gZeroBelowStatement : Formula := allClose 2
  (.imp (OAtom 0 (.var 1)) (.imp (fullGeneratorAtom 0 (.var 1) (.var 0)) (ltAtom (.var 0) (.var 1))))

theorem gZeroBelowTruth (ν : Nat → Nat) : formulaTruth rowPrefixTruth ν gZeroBelowStatement := by
  intro t u ht hu
  exact (rowLTTruth _ _).mpr (((rowOTruth _ _).mp ht) (uncode u) ((rowGTruth _ _ _).mp hu))

def gZeroBelowAxiom (grade : Nat) : ExtendedIDAxiom rowPrefixSignature grade :=
  .universal gZeroBelowStatement
    (by simp [gZeroBelowStatement,allClose,Formula.universalQF,Formula.qf,OAtom,fullGeneratorAtom,ltAtom])
    (by decide) (by decide) gZeroBelowTruth

#print axioms fLegalTruth
#print axioms fNestedTruth
#print axioms fCodeTruth
#print axioms fBelowTruth
#print axioms oMonoTruth
#print axioms ltTransTruth
#print axioms fGZeroTruth
#print axioms gZeroNestedTruth
#print axioms gZeroBelowTruth

end ParameterFreeReaders.ObjectID

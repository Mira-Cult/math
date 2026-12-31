import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.RNCoverage

namespace ParameterFreeReaders.ObjectID
open RowRealizability

/-- Literal finite-order RN transfinite induction compiler. Recursion
is on the numerical cut parameter, with each call computing a new
finite proof-reader term. At stage k+1 the only non-row sector is
the restricted RN domain at stage k. No external rank or WF proof
is a parameter. -/
def rnTI (m : Nat) : (k : Nat) → (P : Formula) →
    RowProgram m (transfinite (RNFormula m k) wordLtAtom P)
  | 0,P => rnBaseTI m m P
  | k+1,P =>
    let R := RNFormula m (k+1)
    let S := rnCoverageGoal m k
    let Q := Formula.imp R P
    let C := boundInvariant (wordDomain S) Q
    let hSector : RowProgram m (transfinite S principalLtAtom C) :=
      sectorSumTI m (rnAlphabet m k) C (m+1) (fun i hi =>
        if h : i<m then by
          rw [rnAlphabet,ite_eq_left h]
          exact RowProgram.rowTI m i h (pullbackFormula i C)
        else by
          have he : i=m := by omega
          subst i
          rw [rnAlphabet,ite_eq_right (Nat.lt_irrefl _)]
          exact RowProgram.restrict m ((RNFormula m k).conj (OAtom m (.var 0))) (RNFormula m k)
            wordLtAtom (pullbackFormula m C)
            (RowProgram.conjLeftSub m (RNFormula m k) (OAtom m (.var 0)))
            (rnTI m k (.imp ((RNFormula m k).conj (OAtom m (.var 0))) (pullbackFormula m C))))
    let hWord := RowProgram.wordLift m S Q hSector
    RowProgram.restrict m R (wordDomain S) wordLtAtom P (rnCoverageProgram m m k) hWord

/-- Actual decoded rank-bound RN induction schema is realized by the
computed finite source program at each m,k. -/
theorem rnTIProgramLevel (m k : Nat) (P : Formula) :
    LevelTyped m [] (rnTI m k P).term ((transfinite (RNFormula m k) orderTemplate P).readerType
      (rowAtomType arithmeticBaseTy m)) :=
  (rnTI m k P).level

theorem rnTIProgramReal (m k : Nat) (P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((transfinite (RNFormula m k) orderTemplate P).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (rnTI m k P).term [] :=
  (rnTI m k P).real Mdl R ν

#print axioms rnTI
#print axioms rnTIProgramLevel
#print axioms rnTIProgramReal

end ParameterFreeReaders.ObjectID

import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.LocalClosurePrograms
import ParameterFreeReadersCoding.ScopedSpecialization

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def domainPrefixBody (S : Formula) : Formula :=
  .imp (prefixAtom (.var 1) (.var 0))
    (.imp (unaryAt (wordDomain S) 2 0) (unaryAt (wordDomain S) 2 1))

theorem domainPrefixBodyExact (S : Formula) :
    allClose 2 (domainPrefixBody S)=domainPrefixConclusion S := by
  unfold domainPrefixBody
  rw [unaryWordDomain,unaryWordDomain]
  rfl

theorem domainPrefixBodyInst (S : Formula) (k v z : Nat) :
    (domainPrefixBody S).rename (shiftedSpecializeMap k [v,z]) =
      .imp (prefixAtom (.var v) (.var z))
        (.imp (unaryAt (wordDomain S) k z) (unaryAt (wordDomain S) k v)) := by
  let R := shiftedSpecializeMap k [v,z]
  have h0 : R 0=z := rfl
  have h1 : R 1=v := rfl
  have hp : ∀ i, R (i+2)=i+k := shiftedSpecializeAbove k [v,z]
  unfold domainPrefixBody
  change (Formula.imp (prefixAtom (.var 1) (.var 0))
    (.imp (unaryAt (wordDomain S) 2 0) (unaryAt (wordDomain S) 2 1))).rename R=_
  simp only [Formula.rename]
  rw [unaryAtRename _ R h0 hp,unaryAtRename _ R h1 hp]
  rfl

namespace ScopedProof

def prefixClosureAt {Γ S k : _} (v z : Nat) (hv : v<k) (hz : z<k)
    (h : ScopedProof Γ (shiftedFormula k (domainPrefixConclusion S)) k) :
    ScopedProof Γ (.imp (prefixAtom (.var v) (.var z))
      (.imp (unaryAt (wordDomain S) k z) (unaryAt (wordDomain S) k v))) k := by
  rw [← domainPrefixBodyExact] at h
  have h' := specializeShifted [v,z] (by
    intro x hx
    simp at hx
    rcases hx with h|h <;> subst x <;> assumption) h
  rw [domainPrefixBodyInst] at h'
  exact h'

end ScopedProof

def repeatPrefixGlobal (S : Formula) : Formula :=
  allClose 2 (repeatPrefixPrepared (wordDomain S))

namespace ScopedProof

/-- The repeated-run induction's prepared domain implication is now
derived from the native append-prefix graph and the actual arbitrary
family word-domain closure program. -/
def repeatPrefixClosure (S : Formula) :
    ScopedProof [appendPrefixStatement,domainPrefixConclusion S] (repeatPrefixGlobal S) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [appendPrefixStatement,domainPrefixConclusion S]
  let M := wordDomain S
  let Γ' := unaryAt M 6 1::repeatAppendClause::shiftContext 6 Γ
  change ScopedProof Γ' (unaryAt M 6 0) 6
  have hA : ScopedProof Γ' (shiftedFormula 6 appendPrefixStatement) 6 :=
    weakenLeft (weakenLeft (shiftTimes (show ScopedProof Γ appendPrefixStatement 0 from .hyp 0 rfl) 6))
  have hA' : ScopedProof Γ' (.imp repeatAppendClause (prefixAtom (.var 0) (.var 1))) 6 :=
    specializeShifted [0,4,1] (by decide) hA
  have hD : ScopedProof Γ' (shiftedFormula 6 (domainPrefixConclusion S)) 6 :=
    weakenLeft (weakenLeft (shiftTimes (show ScopedProof Γ (domainPrefixConclusion S) 0 from .hyp 1 rfl) 6))
  exact .impE (.impE (prefixClosureAt 0 1 (by decide) (by decide) hD)
    (.impE hA' (.hyp 1 rfl))) (.hyp 0 rfl)

end ScopedProof

def repeatPrefixSource (S : Formula) :
    Proof [appendPrefixStatement,domainPrefixConclusion S] (repeatPrefixGlobal S) :=
  (ScopedProof.repeatPrefixClosure S).proof

def repeatPrefixProgram (m : Nat) (S : Formula) : Term :=
  (repeatPrefixSource S).linked [(appendPrefixAxiom m).program,domainPrefixProgram m S]

theorem repeatPrefixProgramLevel (m : Nat) (S : Formula) :
    LevelTyped m [] (repeatPrefixProgram m S)
      ((repeatPrefixGlobal S).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (repeatPrefixSource S).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (ScopedProof.repeatPrefixClosure S).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  exact ⟨(appendPrefixAxiom m).programLevelTyped,domainPrefixProgramLevel m S,True.intro⟩

theorem repeatPrefixProgramReal (m : Nat) (S : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((repeatPrefixGlobal S).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (repeatPrefixProgram m S) [] := by
  apply (repeatPrefixSource S).linkedReal (Nat.eq_zero_of_le_zero (ScopedProof.repeatPrefixClosure S).need)
  exact ⟨Mdl.axiomReal (appendPrefixAxiom m) (by prefix_bounded) R ν,domainPrefixProgramReal m S Mdl R ν,True.intro⟩

#print axioms repeatPrefixProgramLevel
#print axioms repeatPrefixProgramReal

end ParameterFreeReaders.ObjectID

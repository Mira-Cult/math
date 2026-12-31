import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.BoundDomainProof
import ParameterFreeReadersCoding.WordZeroCase

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def goodTemplate (M P : Formula) : Formula := goodAt M P 1 0

theorem goodTemplateAt (M P : Formula) (k v : Nat) :
    unaryAt (goodTemplate M P) k v=goodAt M P k v := by
  unfold unaryAt goodTemplate goodAt
  simp only [Formula.rename]
  -- The index calculation is on parameter slots, with one
  -- extra universally bound predecessor in both formulas.
  have hm' : (unaryAt M 2 0).rename (liftRen (unaryMap k v))=unaryAt M (k+1) 0 := by
    apply unaryAtRename
    · rfl
    · intro i; change (i+k)+1=i+(k+1); omega
  have hp' : (unaryAt P 2 0).rename (liftRen (unaryMap k v))=unaryAt P (k+1) 0 := by
    apply unaryAtRename
    · rfl
    · intro i; change (i+k)+1=i+(k+1); omega
  rw [hm',hp']
  rfl

theorem wordProgressAt (M P : Formula) (k v : Nat) :
    (Formula.imp M (.imp (goodTemplate M P) P)).rename (shiftedSpecializeMap k [v]) =
      .imp (unaryAt M k v) (.imp (goodAt M P k v) (unaryAt P k v)) := by
  have he : shiftedSpecializeMap k [v]=unaryMap k v := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact shiftedSpecializeAbove k [v] i
  rw [he]
  change Formula.imp (unaryAt M k v)
    (.imp (unaryAt (goodTemplate M P) k v) (unaryAt P k v))=_
  rw [goodTemplateAt]

namespace ScopedProof

def progressAt {Γ M P k : _} (v : Nat) (hv : v<k)
    (h : ScopedProof Γ (shiftedFormula k (wordProgress M P)) k) :
    ScopedProof Γ (.imp (unaryAt M k v) (.imp (goodAt M P k v) (unaryAt P k v))) k := by
  have h' := specializeShifted [v] (by simpa) h
  change ScopedProof Γ ((Formula.imp M (.imp (goodTemplate M P) P)).rename (shiftedSpecializeMap k [v])) k at h'
  rw [wordProgressAt] at h'
  exact h'

end ScopedProof

def boundEqGlobal (M P : Formula) : Formula :=
  allClose 1 (boundEqPrepared M P)
def boundEqTransport (M P : Formula) : Formula :=
  allClose 7 (eqTransportFormula 0 (goodTemplate M P) 7 4 2 2 4)

namespace ScopedProof

/-- Equality of the repeated prefix and target transfers goodness,
then the actual progressivity hypothesis yields the target. -/
def boundEqClosure (M P : Formula) :
    ScopedProof [boundEqTransport M P,wordProgress M P] (boundEqGlobal M P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  rw [unaryAtShiftFour,unaryAtShiftFour]
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [boundEqTransport M P,wordProgress M P]
  let Γ' := unaryAt M 7 4::goodAt M P 7 2::splitLocalEq::shiftContext 7 Γ
  change ScopedProof Γ' (unaryAt P 7 4) 7
  have hEq : ScopedProof Γ' (eqTransportFormula 0 (goodTemplate M P) 7 4 2 2 4) 7 :=
    weakenLeft (weakenLeft (weakenLeft (openShifted (openShifted (openShifted
      (openShifted (openShifted (openShifted (openShifted
        (show ScopedProof Γ (boundEqTransport M P) 0 from .hyp 0 rfl))))))))))
  unfold eqTransportFormula at hEq
  rw [goodTemplateAt,goodTemplateAt] at hEq
  have hg : ScopedProof Γ' (goodAt M P 7 4) 7 :=
    .impE (.impE hEq (.hyp 2 rfl)) (.hyp 1 rfl)
  have hPr : ScopedProof Γ' (shiftedFormula 7 (wordProgress M P)) 7 :=
    weakenLeft (weakenLeft (weakenLeft (shiftTimes
      (show ScopedProof Γ (wordProgress M P) 0 from .hyp 1 rfl) 7)))
  exact .impE (.impE (progressAt 4 (by decide) hPr) (.hyp 0 rfl)) hg

end ScopedProof

def boundEqScoped (M P : Formula) :
    ScopedProof [boundEqTransport M P] (.imp (wordProgress M P) (boundEqGlobal M P)) 0 := by
  apply ScopedProof.impI
  exact .weaken (by intro a ha; simp at ha ⊢; rcases ha with h|h <;> simp [h])
    (ScopedProof.boundEqClosure M P)

def boundEqSource (M P : Formula) :
    Proof [boundEqTransport M P] (.imp (wordProgress M P) (boundEqGlobal M P)) :=
  (boundEqScoped M P).proof

def boundEqProgram (M P : Formula) : Term :=
  (boundEqSource M P).linked [closedEqTransportProgram 7 (goodTemplate M P)]

theorem boundEqProgramLevel (m : Nat) (M P : Formula) :
    LevelTyped m [] (boundEqProgram M P)
      ((Formula.imp (wordProgress M P) (boundEqGlobal M P)).readerType
        (rowAtomType arithmeticBaseTy m)) := by
  apply (boundEqSource M P).linkedLevelTyped (Nat.eq_zero_of_le_zero (boundEqScoped M P).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  exact ⟨closedEqTransportLevel m 7 (goodTemplate M P) 7 4 2 2 4,True.intro⟩

theorem boundEqProgramReal (m : Nat) (M P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((Formula.imp (wordProgress M P) (boundEqGlobal M P)).real
      Mdl.op R (rowInterpretation Mdl.op R Mdl.base m) ν) (boundEqProgram M P) [] := by
  apply (boundEqSource M P).linkedReal (Nat.eq_zero_of_le_zero (boundEqScoped M P).need)
  exact ⟨closedEqTransportReal m 7 (goodTemplate M P) 7 4 2 2 4 (Or.inr ⟨rfl,rfl⟩) Mdl R ν,True.intro⟩

#print axioms boundEqProgramLevel
#print axioms boundEqProgramReal
#print axioms goodTemplateAt
#print axioms ScopedProof.boundEqClosure

end ParameterFreeReaders.ObjectID

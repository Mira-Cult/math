import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.NativeRepetition

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def nativeRepeatCall (M G : Formula) (k u a : Nat) : Formula :=
  allClose 2 (.imp (repeatGraph (.var (u+2)) (.var (a+2)) (.var 1) (.var 0))
    (.imp (unaryAt M (k+2) 0) (unaryAt G (k+2) 0)))

theorem nativeRepeatBodyInst (S P : Formula) (k u a : Nat) :
    (nativeRepeatBody S P).rename (shiftedSpecializeMap k [u,a]) =
      .imp (unaryAt (principalPredBound S (wordDomain S) P) k a)
        (.imp (unaryAt (goodTemplate (wordDomain S) P) k u)
          (nativeRepeatCall (wordDomain S) (goodTemplate (wordDomain S) P) k u a)) := by
  let R := shiftedSpecializeMap k [u,a]
  let M := wordDomain S
  let G := goodTemplate M P
  have h0 : R 0=a := rfl
  have h1 : R 1=u := rfl
  have hp : ∀ i,R (i+2)=i+k := shiftedSpecializeAbove k [u,a]
  unfold nativeRepeatBody
  dsimp only
  change (Formula.imp (unaryAt (principalPredBound S M P) 2 0)
    (.imp (unaryAt G 2 1) (allClose 2 (repeatInvariantBody M G)))).rename R=_
  simp only [Formula.rename]
  rw [unaryAtRename _ R h0 hp,unaryAtRename _ R h1 hp]
  unfold nativeRepeatCall repeatInvariantBody
  rw [allCloseRename]
  simp only [Formula.rename]
  have h' (Q : Formula) : (unaryAt Q 4 0).rename (liftMany 2 R)=unaryAt Q (k+2) 0 := by
    apply unaryAtRename
    · rfl
    · intro i
      have e : i+4=(i+2)+2 := by omega
      rw [e,liftManyAbove,hp]
      omega
  rw [h' M,h' G]
  rfl

namespace ScopedProof

def nativeRepeatAt {Γ S P k : _} (u a : Nat) (hu : u<k) (ha : a<k)
    (h : ScopedProof Γ (shiftedFormula k (nativeRepeatStatement S P)) k) :
    ScopedProof Γ (.imp (unaryAt (principalPredBound S (wordDomain S) P) k a)
      (.imp (unaryAt (goodTemplate (wordDomain S) P) k u)
        (nativeRepeatCall (wordDomain S) (goodTemplate (wordDomain S) P) k u a))) k := by
  have h' := specializeShifted [u,a] (by
    intro x hx; simp at hx; rcases hx with h|h <;> subst x <;> assumption) h
  rw [nativeRepeatBodyInst] at h'
  exact h'

end ScopedProof

theorem nativeRepeatCallInst (M G : Formula) (k u a n w : Nat) :
    (Formula.imp (repeatGraph (.var (u+2)) (.var (a+2)) (.var 1) (.var 0))
      (.imp (unaryAt M (k+2) 0) (unaryAt G (k+2) 0))).rename (specializeMap [n,w]) =
      .imp (repeatGraph (.var u) (.var a) (.var n) (.var w))
        (.imp (unaryAt M k w) (unaryAt G k w)) := by
  let R := specializeMap [n,w]
  have h0 : R 0=w := rfl
  have hp : ∀ i,R (i+(k+2))=i+k := by
    intro i
    rw [show i+(k+2)=(i+k)+2 by omega]
    exact specializeMapAbove [n,w] _
  change (Formula.imp (repeatGraph (.var (u+2)) (.var (a+2)) (.var 1) (.var 0))
      (.imp (unaryAt M (k+2) 0) (unaryAt G (k+2) 0))).rename R=_
  simp only [Formula.rename]
  rw [unaryAtRename _ R h0 hp,unaryAtRename _ R h0 hp]
  rfl

namespace ScopedProof

def repeatCallAt {Γ M G k u a : _} (n w : Nat) (hn : n<k) (hw : w<k)
    (h : ScopedProof Γ (nativeRepeatCall M G k u a) k) :
    ScopedProof Γ (.imp (repeatGraph (.var u) (.var a) (.var n) (.var w))
      (.imp (unaryAt M k w) (unaryAt G k w))) k := by
  have h' := allCloseEs [n,w] (by
    intro x hx; simp at hx; rcases hx with h|h <;> subst x <;> assumption) h
  rw [nativeRepeatCallInst] at h'
  exact h'

end ScopedProof

def boundRepeatGlobal (S P : Formula) : Formula :=
  let M := wordDomain S
  .all (.imp (principalPredBound S M P) (boundRepeatPrepared M P))

namespace ScopedProof

def boundRepeatClosure (S P : Formula) :
    ScopedProof [nativeRepeatStatement S P] (boundRepeatGlobal S P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  unfold shifted4
  rw [goodAtShift,goodAtShift,goodAtShift,goodAtShift]
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := [nativeRepeatStatement S P]
  let M := wordDomain S
  let G := goodTemplate M P
  let H := principalPredBound S M P
  let Γa := H::shiftContext 1 Γ
  let Γ' := unaryAt M 7 2::splitLocalRep::goodAt M P 7 5::shiftContext 6 Γa
  change ScopedProof Γ' (goodAt M P 7 2) 7
  let lift3 {q} (h : ScopedProof (shiftContext 6 Γa) q 7) : ScopedProof Γ' q 7 :=
    weakenLeft (weakenLeft (weakenLeft h))
  have hLow : ScopedProof Γ' (unaryAt H 7 6) 7 := by
    have h := lift3 (shiftTimes (show ScopedProof Γa H 1 from .hyp 0 rfl) 6)
    have e : shiftedFormula 6 H=unaryAt H 7 6 := by
      unfold shiftedFormula unaryAt
      congr 1
      funext i
      cases i <;> rfl
    rw [e] at h
    exact h
  have hR0 : ScopedProof Γa (shiftedFormula 1 (nativeRepeatStatement S P)) 1 :=
    weakenLeft (shiftTimes (show ScopedProof Γ (nativeRepeatStatement S P) 0 from .hyp 0 rfl) 1)
  have hR : ScopedProof Γ' (shiftedFormula 7 (nativeRepeatStatement S P)) 7 := by
    have h := lift3 (shiftTimes hR0 6)
    change ScopedProof Γ' (((nativeRepeatStatement S P).rename (fun i => i+1)).rename (fun i => i+6)) 7 at h
    rw [Formula.rename_comp] at h
    exact h
  have hGood : ScopedProof Γ' (unaryAt G 7 5) 7 := by
    rw [goodTemplateAt]
    exact .hyp 2 rfl
  have hCall := ScopedProof.impE (ScopedProof.impE
    (nativeRepeatAt 5 6 (by decide) (by decide) hR) hLow) hGood
  have hG := ScopedProof.impE (ScopedProof.impE (repeatCallAt 3 2 (by decide) (by decide) hCall)
    (show ScopedProof Γ' splitLocalRep 7 from .hyp 1 rfl)) (show ScopedProof Γ' (unaryAt M 7 2) 7 from .hyp 0 rfl)
  rwa [goodTemplateAt] at hG

end ScopedProof

def boundRepeatSource (S P : Formula) :
    Proof [nativeRepeatStatement S P] (boundRepeatGlobal S P) := (ScopedProof.boundRepeatClosure S P).proof

def boundRepeatScoped (S P : Formula) :
    ScopedProof [.imp (wordProgress (wordDomain S) P) (nativeRepeatStatement S P)]
      (.imp (wordProgress (wordDomain S) P) (boundRepeatGlobal S P)) 0 := by
  apply ScopedProof.impI
  let Γ := [wordProgress (wordDomain S) P,.imp (wordProgress (wordDomain S) P) (nativeRepeatStatement S P)]
  change ScopedProof Γ (boundRepeatGlobal S P) 0
  have h : ScopedProof Γ (.imp (nativeRepeatStatement S P) (boundRepeatGlobal S P)) 0 :=
    .weaken (by simp) (ScopedProof.boundRepeatClosure S P).discharge
  exact .impE h (.impE (.hyp 1 rfl) (.hyp 0 rfl))

def boundRepeatProgram (m : Nat) (S P : Formula) : Term :=
  (boundRepeatScoped S P).proof.linked [nativeRepeatProgram m S P]

theorem boundRepeatProgramLevel (m : Nat) (S P : Formula) :
    LevelTyped m [] (boundRepeatProgram m S P)
      ((Formula.imp (wordProgress (wordDomain S) P) (boundRepeatGlobal S P)).readerType
        (rowAtomType arithmeticBaseTy m)) := by
  apply (boundRepeatScoped S P).proof.linkedLevelTyped
    (Nat.eq_zero_of_le_zero (boundRepeatScoped S P).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  exact ⟨nativeRepeatProgramLevel m S P,True.intro⟩

theorem boundRepeatProgramReal (m : Nat) (S P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((Formula.imp (wordProgress (wordDomain S) P) (boundRepeatGlobal S P)).real
      Mdl.op R (rowInterpretation Mdl.op R Mdl.base m) ν) (boundRepeatProgram m S P) [] := by
  apply (boundRepeatScoped S P).proof.linkedReal (Nat.eq_zero_of_le_zero (boundRepeatScoped S P).need)
  exact ⟨nativeRepeatProgramReal m S P Mdl R ν,True.intro⟩

#print axioms boundRepeatProgramLevel
#print axioms boundRepeatProgramReal
#print axioms ScopedProof.boundRepeatClosure

end ParameterFreeReaders.ObjectID

import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.GoodExtensionNative

namespace ParameterFreeReaders.ObjectID
open RowRealizability

def repeatEqGlobal (G : Formula) : Formula := allClose 2 (repeatEqPrepared G)
def repeatDNEGlobal (G : Formula) : Formula := allClose 2 (repeatDNEPrepared G)

theorem nativeExtensionBodyInst (S P : Formula) (k u a w : Nat) :
    (nativeExtensionBody S P).rename (shiftedSpecializeMap k [u,a,w]) =
      .imp (unaryAt (principalPredBound S (wordDomain S) P) k a)
      (.imp (goodAt (wordDomain S) P k u)
        (.imp (atPrefix (.var u) (.var a) (.var w)) (goodAt (wordDomain S) P k w))) := by
  let R := shiftedSpecializeMap k [u,a,w]
  have h0 : R 0=w := rfl
  have h1 : R 1=a := rfl
  have h2 : R 2=u := rfl
  have hp : ∀ i,R (i+3)=i+k := shiftedSpecializeAbove k [u,a,w]
  unfold nativeExtensionBody
  dsimp only
  rw [← goodTemplateAt (wordDomain S) P 3 2,← goodTemplateAt (wordDomain S) P 3 0]
  change (Formula.imp (unaryAt (principalPredBound S (wordDomain S) P) 3 1)
    (.imp (unaryAt (goodTemplate (wordDomain S) P) 3 2)
      (.imp appendOneLocal (unaryAt (goodTemplate (wordDomain S) P) 3 0)))).rename R=_
  simp only [Formula.rename]
  rw [unaryAtRename _ R h1 hp,unaryAtRename _ R h2 hp,unaryAtRename _ R h0 hp]
  rw [goodTemplateAt,goodTemplateAt]
  rfl

namespace ScopedProof

def nativeExtensionAt {Γ S P k : _} (u a w : Nat) (hu : u<k) (ha : a<k) (hw : w<k)
    (h : ScopedProof Γ (shiftedFormula k (nativeExtensionStatement S P)) k) :
    ScopedProof Γ (.imp (unaryAt (principalPredBound S (wordDomain S) P) k a)
      (.imp (goodAt (wordDomain S) P k u)
        (.imp (atPrefix (.var u) (.var a) (.var w)) (goodAt (wordDomain S) P k w)))) k := by
  have h' := specializeShifted [u,a,w] (by
    intro x hx; simp at hx; rcases hx with h|h|h <;> subst x <;> assumption) h
  rw [nativeExtensionBodyInst] at h'
  exact h'

end ScopedProof

def nativeRepeatBody (S P : Formula) : Formula :=
  let M := wordDomain S
  let G := goodTemplate M P
  .imp (unaryAt (principalPredBound S M P) 2 0)
    (.imp (unaryAt G 2 1) (.all (repeatInvariant M G)))

def nativeRepeatStatement (S P : Formula) : Formula := allClose 2 (nativeRepeatBody S P)

def nativeRepeatRoster (S P : Formula) : List Formula :=
  let M := wordDomain S
  let G := goodTemplate M P
  [repeatGlobalStatement M G,repeatPrefixGlobal S,repeatEqGlobal G,repeatDNEGlobal G,
    nativeExtensionStatement S P]

namespace ScopedProof

/-- Ordinary numerical repeated-run induction, with every prepared
domain, equality and one-letter implication supplied by an actual
materialized proof. The only mathematical input is the principal
induction hypothesis at the fixed letter. -/
def nativeRepeatClosure (S P : Formula) :
    ScopedProof (nativeRepeatRoster S P) (nativeRepeatStatement S P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := nativeRepeatRoster S P
  let M := wordDomain S
  let G := goodTemplate M P
  let H := unaryAt (principalPredBound S M P) 2 0
  let U := unaryAt G 2 1
  let Γa := U::H::shiftContext 2 Γ
  change ScopedProof Γa (.all (repeatInvariant M G)) 2
  let lift2 {q} (h : ScopedProof (shiftContext 2 Γ) q 2) : ScopedProof Γa q 2 :=
    weakenLeft (weakenLeft h)
  have hRep := lift2 (openShifted (openShifted (show ScopedProof Γ
    (repeatGlobalStatement M G) 0 from .hyp 0 rfl)))
  have hPre := lift2 (openShifted (openShifted (show ScopedProof Γ
    (repeatPrefixGlobal S) 0 from .hyp 1 rfl)))
  have hEq := lift2 (openShifted (openShifted (show ScopedProof Γ
    (repeatEqGlobal G) 0 from .hyp 2 rfl)))
  have hd := lift2 (openShifted (openShifted (show ScopedProof Γ
    (repeatDNEGlobal G) 0 from .hyp 3 rfl)))
  have hH : ScopedProof Γa H 2 := .hyp 1 rfl
  have hExt : ScopedProof Γa (repeatExtendPrepared M G) 2 := by
    apply ScopedProof.allI
    apply ScopedProof.allI
    apply ScopedProof.allI
    apply ScopedProof.allI
    apply ScopedProof.impI
    apply ScopedProof.impI
    apply ScopedProof.impI
    let Γv := unaryAt G 6 0::unaryAt M 6 1::repeatAppendClause::shiftContext 4 Γa
    change ScopedProof Γv (unaryAt G 6 1) 6
    have hLow : ScopedProof Γv (unaryAt (principalPredBound S M P) 6 4) 6 := by
      have h : ScopedProof Γv (shifted4 H) 6 :=
        weakenLeft (weakenLeft (weakenLeft (shift (shiftThree hH))))
      change ScopedProof Γv (shifted4 (unaryAt (principalPredBound S M P) 2 0)) 6 at h
      rw [unaryAtShiftFour] at h
      exact h
    have hx : ScopedProof Γa (shiftedFormula 2 (nativeExtensionStatement S P)) 2 :=
      lift2 (shiftTimes (show ScopedProof Γ (nativeExtensionStatement S P) 0 from .hyp 4 rfl) 2)
    have hX : ScopedProof Γv (shiftedFormula 6 (nativeExtensionStatement S P)) 6 := by
      have h : ScopedProof Γv (shifted4 (shiftedFormula 2 (nativeExtensionStatement S P))) 6 :=
        weakenLeft (weakenLeft (weakenLeft (shift (shiftThree hx))))
      unfold shifted4 at h
      rw [shiftedFormulaSucc,shiftedFormulaSucc,shiftedFormulaSucc,shiftedFormulaSucc] at h
      exact h
    have h' := nativeExtensionAt 0 4 1 (by decide) (by decide) (by decide) hX
    rw [← goodTemplateAt,← goodTemplateAt] at h'
    exact .impE (.impE (.impE h' hLow) (.hyp 0 rfl)) (.hyp 2 rfl)
  exact .impE (.impE (.impE (.impE (.impE hRep hExt) hPre) hd) hEq) (.hyp 0 rfl)

end ScopedProof

def nativeRepeatAxioms (S P : Formula) : List Formula :=
  let M := wordDomain S
  let G := goodTemplate M P
  [repeatGlobalStatement M G,repeatPrefixGlobal S,repeatEqGlobal G,repeatDNEGlobal G,
    .imp (wordProgress M P) (nativeExtensionStatement S P)]

def nativeRepeatScoped (S P : Formula) :
    ScopedProof (nativeRepeatAxioms S P)
      (.imp (wordProgress (wordDomain S) P) (nativeRepeatStatement S P)) 0 := by
  apply ScopedProof.impI
  let M := wordDomain S
  let G := goodTemplate M P
  let Γ := wordProgress M P::nativeRepeatAxioms S P
  change ScopedProof Γ (nativeRepeatStatement S P) 0
  have h : ScopedProof Γ (dischargeFormula (nativeRepeatRoster S P) (nativeRepeatStatement S P)) 0 :=
    .weaken (by simp) (ScopedProof.nativeRepeatClosure S P).discharge
  have hExt : ScopedProof Γ (nativeExtensionStatement S P) 0 := .impE (.hyp 5 rfl) (.hyp 0 rfl)
  have h1 := ScopedProof.impE h hExt
  have h2 := ScopedProof.impE h1 (show ScopedProof Γ (repeatDNEGlobal G) 0 from .hyp 4 rfl)
  have h3 := ScopedProof.impE h2 (show ScopedProof Γ (repeatEqGlobal G) 0 from .hyp 3 rfl)
  have h4 := ScopedProof.impE h3 (show ScopedProof Γ (repeatPrefixGlobal S) 0 from .hyp 2 rfl)
  exact .impE h4 (.hyp 1 rfl)

def nativeRepeatSource (S P : Formula) :
    Proof (nativeRepeatAxioms S P)
      (.imp (wordProgress (wordDomain S) P) (nativeRepeatStatement S P)) :=
  (nativeRepeatScoped S P).proof

def nativeRepeatProgram (m : Nat) (S P : Formula) : Term :=
  let M := wordDomain S
  let G := goodTemplate M P
  (nativeRepeatSource S P).linked [repeatGlobalProgram m M G,repeatPrefixProgram m S,
    closedEqTransportProgram 3 G,closedDNEProgram 5 (unaryAt G 5 0),nativeExtensionProgram m S P]

theorem nativeRepeatProgramLevel (m : Nat) (S P : Formula) :
    LevelTyped m [] (nativeRepeatProgram m S P)
      ((Formula.imp (wordProgress (wordDomain S) P) (nativeRepeatStatement S P)).readerType
        (rowAtomType arithmeticBaseTy m)) := by
  apply (nativeRepeatSource S P).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (nativeRepeatScoped S P).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨repeatGlobalProgramLevel m _ _,repeatPrefixProgramLevel m S,
    closedEqTransportLevel m 3 (goodTemplate (wordDomain S) P) 3 0 2 2 0,?_,
    nativeExtensionProgramLevel m S P,True.intro⟩
  apply closedDNELevel
  intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem nativeRepeatProgramReal (m : Nat) (S P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((Formula.imp (wordProgress (wordDomain S) P) (nativeRepeatStatement S P)).real
      Mdl.op R (rowInterpretation Mdl.op R Mdl.base m) ν)
        (nativeRepeatProgram m S P) [] := by
  apply (nativeRepeatSource S P).linkedReal (Nat.eq_zero_of_le_zero (nativeRepeatScoped S P).need)
  exact ⟨repeatGlobalProgramReal m _ _ Mdl R ν,repeatPrefixProgramReal m S Mdl R ν,
    closedEqTransportReal m 3 (goodTemplate (wordDomain S) P) 3 0 2 2 0 (Or.inr ⟨rfl,rfl⟩) Mdl R ν,
    closedDNEReal Mdl.op R _ 5 _ ν,nativeExtensionProgramReal m S P Mdl R ν,True.intro⟩

#print axioms nativeRepeatProgramLevel
#print axioms nativeRepeatProgramReal
#print axioms ScopedProof.nativeRepeatClosure
#print axioms ScopedProof.nativeExtensionAt

end ParameterFreeReaders.ObjectID

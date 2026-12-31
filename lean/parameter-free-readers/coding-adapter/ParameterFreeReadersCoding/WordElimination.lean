import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.WordBoundUse

namespace ParameterFreeReaders.ObjectID
open RowRealizability

theorem unaryAtOne (P : Formula) : unaryAt P 1 0=P := by
  unfold unaryAt
  have he : unaryMap 1 0=id := by funext i; cases i <;> rfl
  rw [he,Formula.rename_id]

theorem unaryAtShiftSelf (P : Formula) : P.shift=unaryAt P 2 1 := by
  rw [← unaryAtShift P 1 0,unaryAtOne]

def headMemberClause : Formula := memberAtom (.var 0) (.var 1)
def headMemberDNE : Formula := allClose 2 (dneStatement headMemberClause)
def headBoundDNE : Formula := allClose 2 (dneStatement headBoundClause)
def headDomainDNE (S : Formula) : Formula :=
  allClose 2 (dneStatement (wordMembersAt S 2 1))
def wordEliminateContext (S P : Formula) : List Formula :=
  [headStatement,zeroGood (wordDomain S) P,zeroCaseStatement (wordDomain S) P,
   allPrincipalBounds S (wordDomain S) P,zeroGoodDNE P,headMemberDNE,
   headBoundDNE,headDomainDNE S]
def wordEliminateConclusion (S P : Formula) : Formula :=
  subset (wordDomain S) P

namespace ScopedProof

/-- Every native word is covered by the actual principal bounds: the
zero word uses progressivity, while the head of a nonzero word is
computed by the primitive-recursive head witness. -/
def wordEliminate (S P : Formula) :
    ScopedProof (wordEliminateContext S P) (wordEliminateConclusion S P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.impI
  let M := wordDomain S
  let Γ := wordEliminateContext S P
  let Γz := M::Γ.map Formula.shift
  change ScopedProof Γz P 1
  have hM : ScopedProof Γz M 1 := .hyp 0 rfl
  have hD : ScopedProof Γz (dneStatement P) 1 :=
    weakenLeft (openShifted (show ScopedProof Γ (zeroGoodDNE P) 0 from .hyp 4 rfl))
  have hzero : ScopedProof Γz (.imp (zeroEq (.var 0)) (.imp M P)) 1 :=
    weakenLeft (openShifted (show ScopedProof Γ (zeroCaseStatement M P) 0 from .hyp 2 rfl))
  have hhead : ScopedProof Γz (existsF headMatrix) 1 :=
    weakenLeft (openShifted (show ScopedProof Γ headStatement 0 from .hyp 0 rfl))
  apply ScopedProof.impE hD
  apply ScopedProof.impI
  let ΓN := (.imp P .bot)::Γz
  change ScopedProof ΓN .bot 1
  have hN : ScopedProof ΓN (.imp P .bot) 1 := .hyp 0 rfl
  have hNE : ScopedProof ΓN (.imp (zeroEq (.var 0)) .bot) 1 := by
    apply ScopedProof.impI
    exact .impE (weakenLeft hN)
      (.impE (.impE (weakenLeft (weakenLeft hzero)) (.hyp 0 rfl))
        (weakenLeft (weakenLeft hM)))
  apply existsElim (botDNE ΓN 1) (weakenLeft hhead)
  let Γa := headMatrix::ΓN.map Formula.shift
  change ScopedProof Γa .bot 2
  let lift2 {q} (h : ScopedProof Γ (allClose 2 q) 0) : ScopedProof Γa q 2 :=
    weakenLeft (openShifted (weakenLeft (weakenLeft (openShifted h))))
  have hc : ScopedProof Γa (headMemberClause.conj headBoundClause) 2 :=
    .impE (.hyp 0 rfl) (weakenLeft (shift hNE))
  have hMem := conjLeft (lift2 (show ScopedProof Γ headMemberDNE 0 from .hyp 5 rfl)) hc
  have hBound := conjRight (lift2 (show ScopedProof Γ headBoundDNE 0 from .hyp 6 rfl)) hc
  have hMz : ScopedProof Γa (unaryAt M 2 1) 2 := by
    have h : ScopedProof Γa M.shift 2 := weakenLeft (shift (weakenLeft hM))
    rw [unaryAtShiftSelf] at h
    exact h
  have hDom : ScopedProof Γa (wordDomainAt S 2 1) 2 := by
    rwa [unaryWordDomain] at hMz
  have hMembers := conjRight (lift2 (show ScopedProof Γ (headDomainDNE S) 0 from .hyp 7 rfl)) hDom
  have hS := ScopedProof.impE (wordMemberAt hMembers 0 (by decide)) hMem
  let liftClosed {q} (h : ScopedProof Γ q 0) : ScopedProof Γa q.shift.shift 2 :=
    weakenLeft (shift (weakenLeft (weakenLeft (shift h))))
  have hAll := liftClosed (show ScopedProof Γ (allPrincipalBounds S M P) 0 from .hyp 3 rfl)
  have hGood := liftClosed (show ScopedProof Γ (zeroGood M P) 0 from .hyp 1 rfl)
  have hP := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE (useHeadBound hAll hS) hGood) hMz) hBound
  have hNot : ScopedProof Γa (.imp P.shift .bot) 2 := weakenLeft (shift hN)
  rw [unaryAtShiftSelf P] at hNot
  exact .impE hNot hP

end ScopedProof

def wordEliminationRoster (S P : Formula) : List Formula :=
  let M := wordDomain S
  [headStatement,zeroGood M P,.imp (wordProgress M P) (zeroCaseStatement M P),
    zeroGoodDNE P,headMemberDNE,headBoundDNE,headDomainDNE S]

def wordEliminationStatement (S P : Formula) : Formula :=
  .imp (wordProgress (wordDomain S) P)
    (.imp (allPrincipalBounds S (wordDomain S) P) (wordEliminateConclusion S P))

def wordEliminationScoped (S P : Formula) :
    ScopedProof (wordEliminationRoster S P) (wordEliminationStatement S P) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.impI
  let M := wordDomain S
  let Γ := allPrincipalBounds S M P::wordProgress M P::wordEliminationRoster S P
  change ScopedProof Γ (wordEliminateConclusion S P) 0
  have h : ScopedProof Γ (dischargeFormula (wordEliminateContext S P) (wordEliminateConclusion S P)) 0 :=
    .weaken (by simp) (ScopedProof.wordEliminate S P).discharge
  have h1 := ScopedProof.impE h (show ScopedProof Γ (headDomainDNE S) 0 from .hyp 8 rfl)
  have h2 := ScopedProof.impE h1 (show ScopedProof Γ headBoundDNE 0 from .hyp 7 rfl)
  have h3 := ScopedProof.impE h2 (show ScopedProof Γ headMemberDNE 0 from .hyp 6 rfl)
  have h4 := ScopedProof.impE h3 (show ScopedProof Γ (zeroGoodDNE P) 0 from .hyp 5 rfl)
  have h5 := ScopedProof.impE h4 (show ScopedProof Γ (allPrincipalBounds S M P) 0 from .hyp 0 rfl)
  have hz : ScopedProof Γ (zeroCaseStatement M P) 0 := .impE (.hyp 4 rfl) (.hyp 1 rfl)
  have h6 := ScopedProof.impE h5 hz
  have h7 := ScopedProof.impE h6 (show ScopedProof Γ (zeroGood M P) 0 from .hyp 3 rfl)
  exact .impE h7 (.hyp 2 rfl)

def wordEliminationSource (S P : Formula) :
    Proof (wordEliminationRoster S P) (wordEliminationStatement S P) :=
  (wordEliminationScoped S P).proof

theorem wordEliminationNeed (S P : Formula) : (wordEliminationSource S P).need=0 :=
  Nat.eq_zero_of_le_zero (wordEliminationScoped S P).need

def wordEliminationProgram (m : Nat) (S P : Formula) : Term :=
  (wordEliminationSource S P).linked [(headAxiom m).program,zeroGoodProgram m (wordDomain S) P,
    zeroCaseProgram m (wordDomain S) P,closedDNEProgram 1 P,
    closedDNEProgram 2 headMemberClause,closedDNEProgram 2 headBoundClause,
    closedDNEProgram 2 (wordMembersAt S 2 1)]

theorem wordEliminationProgramLevel (m : Nat) (S P : Formula) :
    LevelTyped m [] (wordEliminationProgram m S P)
      ((wordEliminationStatement S P).readerType (rowAtomType arithmeticBaseTy m)) := by
  apply (wordEliminationSource S P).linkedLevelTyped (wordEliminationNeed S P)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨(headAxiom m).programLevelTyped,zeroGoodProgramLevel m (wordDomain S) P,
    zeroCaseProgramLevel m (wordDomain S) P,?_,?_,?_,?_,True.intro⟩
  all_goals apply closedDNELevel
  all_goals intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem wordEliminationProgramReal (m : Nat) (S P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((wordEliminationStatement S P).real Mdl.op R
      (rowInterpretation Mdl.op R Mdl.base m) ν) (wordEliminationProgram m S P) [] := by
  apply (wordEliminationSource S P).linkedReal (wordEliminationNeed S P)
  exact ⟨Mdl.axiomReal (headAxiom m) (by prefix_bounded) R ν,zeroGoodProgramReal m (wordDomain S) P Mdl R ν,
    zeroCaseProgramReal m (wordDomain S) P Mdl R ν,closedDNEReal Mdl.op R _ 1 P ν,
    closedDNEReal Mdl.op R _ 2 headMemberClause ν,closedDNEReal Mdl.op R _ 2 headBoundClause ν,
    closedDNEReal Mdl.op R _ 2 (wordMembersAt S 2 1) ν,True.intro⟩

#print axioms wordEliminationProgramLevel
#print axioms wordEliminationProgramReal
#print axioms ScopedProof.wordEliminate

end ParameterFreeReaders.ObjectID

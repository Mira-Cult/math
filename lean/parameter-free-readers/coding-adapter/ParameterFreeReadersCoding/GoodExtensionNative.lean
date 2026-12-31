import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.SmallerBoundClosure

namespace ParameterFreeReaders.ObjectID
open RowRealizability

theorem goodAtShift (M P : Formula) (k v : Nat) :
    (goodAt M P k v).shift=goodAt M P (k+1) (v+1) := by
  rw [← goodTemplateAt M P k v,unaryAtShift,goodTemplateAt]

def extensionEqTransport (M P : Formula) : Formula :=
  allClose 4 (eqTransportFormula 0 (goodTemplate M P) 4 0 3 3 0)
def extensionDNE (P : Formula) : Formula :=
  allClose 4 (dneStatement (unaryAt P 4 0))
def extensionPrincipalDNE : Formula := allClose 6 (dneStatement prefixPrincipalClause)
def extensionGraphDNE : Formula := allClose 6 (dneStatement prefixGraphClause)

def nativeExtensionRoster (S P : Formula) : List Formula :=
  let M := wordDomain S
  [goodExtensionStatement (unaryAt M 4 0) (unaryAt P 4 0),
   domainExtensionConclusion S,prefixBoundStatement,extensionEqTransport M P,
   extensionDNE P,extensionPrincipalDNE,extensionGraphDNE,wordProgress M P]

def nativeExtensionBody (S P : Formula) : Formula :=
  let M := wordDomain S
  .imp (unaryAt (principalPredBound S M P) 3 1)
    (.imp (goodAt M P 3 2) (.imp appendOneLocal (goodAt M P 3 0)))
def nativeExtensionStatement (S P : Formula) : Formula := allClose 3 (nativeExtensionBody S P)

namespace ScopedProof

/-- Complete one-letter good-prefix extension on the actual native
alphabet, with just progressivity and the smaller principal bounds. -/
def nativeExtensionClosure (S P : Formula) :
    ScopedProof (nativeExtensionRoster S P) (nativeExtensionStatement S P) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := nativeExtensionRoster S P
  let M := wordDomain S
  let H := unaryAt (principalPredBound S M P) 3 1
  let G := goodAt M P 3 2
  let Γw := appendOneLocal::G::H::shiftContext 3 Γ
  change ScopedProof Γw (goodAt M P 3 0) 3
  let lift3 {q} (h : ScopedProof (shiftContext 3 Γ) q 3) : ScopedProof Γw q 3 :=
    weakenLeft (weakenLeft (weakenLeft h))
  have hH : ScopedProof Γw H 3 := .hyp 2 rfl
  have hG : ScopedProof Γw G 3 := .hyp 1 rfl
  have hApp : ScopedProof Γw appendOneLocal 3 := .hyp 0 rfl
  have hpr : ScopedProof Γw (shiftedFormula 3 (wordProgress M P)) 3 :=
    lift3 (shiftTimes (show ScopedProof Γ (wordProgress M P) 0 from .hyp 7 rfl) 3)
  have hE := lift3 (openThree (show ScopedProof Γ (goodExtensionStatement
    (unaryAt M 4 0) (unaryAt P 4 0)) 0 from .hyp 0 rfl))
  have hD : ScopedProof Γw (goodDNE (unaryAt P 4 0)) 3 :=
    lift3 (openThree (show ScopedProof Γ (extensionDNE P) 0 from .hyp 4 rfl))
  have hEq : ScopedProof Γw (eqCase (unaryAt M 4 0) (unaryAt P 4 0)) 3 := by
    apply ScopedProof.allI
    apply ScopedProof.impI
    apply ScopedProof.impI
    let E := eqGraph 0 0 (.var 0) (.var 3)
    let Γz := unaryAt M 4 0::E::Γw.map Formula.shift
    change ScopedProof Γz (unaryAt P 4 0) 4
    have hTransport : ScopedProof Γz (eqTransportFormula 0 (goodTemplate M P) 4 0 3 3 0) 4 :=
      weakenLeft (weakenLeft (openShifted (lift3 (openThree
        (show ScopedProof Γ (extensionEqTransport M P) 0 from .hyp 3 rfl)))))
    unfold eqTransportFormula at hTransport
    rw [goodTemplateAt,goodTemplateAt] at hTransport
    have hG' : ScopedProof Γz (goodAt M P 4 3) 4 := by
      have h : ScopedProof Γz G.shift 4 := weakenLeft (weakenLeft (shift hG))
      change ScopedProof Γz (goodAt M P 3 2).shift 4 at h
      rw [goodAtShift] at h
      exact h
    have hGz := ScopedProof.impE (ScopedProof.impE hTransport (.hyp 1 rfl)) hG'
    have hPr : ScopedProof Γz (shiftedFormula 4 (wordProgress M P)) 4 := by
      rw [← shiftedFormulaSucc]
      exact weakenLeft (weakenLeft (shift hpr))
    exact .impE (.impE (progressAt 0 (by decide) hPr) (.hyp 0 rfl)) hGz
  have hSmall : ScopedProof Γw (smallCase (unaryAt M 4 0) (unaryAt P 4 0)) 3 := by
    apply ScopedProof.allI
    apply ScopedProof.allI
    apply ScopedProof.allI
    rw [unaryAtShift,unaryAtShift,unaryAtShift,unaryAtShift]
    apply ScopedProof.impI
    apply ScopedProof.impI
    let Γs := prefixConclusion::unaryAt M 6 2::shiftContext 3 Γw
    change ScopedProof Γs (unaryAt P 6 2) 6
    let liftS {q} (h : ScopedProof Γw q 3) : ScopedProof Γs q.shift.shift.shift 6 :=
      weakenLeft (weakenLeft (shiftThree h))
    let openS {q} (h : ScopedProof Γ (allClose 6 q) 0) : ScopedProof Γs q 6 :=
      weakenLeft (weakenLeft (openThree (lift3 (openThree h))))
    have hc : ScopedProof Γs prefixConclusion 6 := .hyp 0 rfl
    have hMz : ScopedProof Γs (unaryAt M 6 2) 6 := .hyp 1 rfl
    have hlt := conjLeft (openS (show ScopedProof Γ extensionPrincipalDNE 0 from .hyp 5 rfl)) hc
    have hGraph := conjRight (openS (show ScopedProof Γ extensionGraphDNE 0 from .hyp 6 rfl)) hc
    have hPred : ScopedProof Γs (unaryAt (principalPredBound S M P) 6 4) 6 := by
      have h := liftS hH
      change ScopedProof Γs (unaryAt (principalPredBound S M P) 3 1).shift.shift.shift 6 at h
      rw [unaryAtShift,unaryAtShift,unaryAtShift] at h
      exact h
    have hGood : ScopedProof Γs (goodAt M P 6 5) 6 := by
      have h := liftS hG
      change ScopedProof Γs (goodAt M P 3 2).shift.shift.shift 6 at h
      rw [goodAtShift,goodAtShift,goodAtShift] at h
      exact h
    let liftC {q} (h : ScopedProof Γ q 0) : ScopedProof Γs (shiftedFormula 6 q) 6 := by
      have h' := liftS (lift3 (shiftTimes h 3))
      rw [shiftedFormulaSucc,shiftedFormulaSucc,shiftedFormulaSucc] at h'
      exact h'
    have hDom := liftC (show ScopedProof Γ (domainExtensionConclusion S) 0 from .hyp 1 rfl)
    have hMem := extensionMemberAt 5 1 0 2 (by decide) (by decide) (by decide) (by decide) hDom
    have hS := ScopedProof.impE (ScopedProof.impE hMem hMz) hGraph
    have hBnd := ScopedProof.impE (ScopedProof.impE (predBoundAt 1 (by decide) hPred) hlt) hS
    have hB : ScopedProof Γs (.imp prefixGraphClause boundClause) 6 :=
      specializeShifted [5,1,0,2] (by decide)
        (liftC (show ScopedProof Γ prefixBoundStatement 0 from .hyp 2 rfl))
    exact .impE (.impE (.impE (boundAt 5 2 (by decide) (by decide) hBnd) hGood) hMz)
      (.impE hB hGraph)
  exact .impE (.impE (.impE (.impE (.impE hE hApp) hSmall) hD) hEq) hG

end ScopedProof

def nativeExtensionAxioms (S P : Formula) : List Formula :=
  let M := wordDomain S
  [goodExtensionStatement (unaryAt M 4 0) (unaryAt P 4 0),
   domainExtensionConclusion S,prefixBoundStatement,extensionEqTransport M P,
   extensionDNE P,extensionPrincipalDNE,extensionGraphDNE]

def nativeExtensionScoped (S P : Formula) :
    ScopedProof (nativeExtensionAxioms S P)
      (.imp (wordProgress (wordDomain S) P) (nativeExtensionStatement S P)) 0 := by
  apply ScopedProof.impI
  apply ScopedProof.weaken _ (ScopedProof.nativeExtensionClosure S P)
  intro a ha
  simp [nativeExtensionRoster,nativeExtensionAxioms] at ha ⊢
  rcases ha with h|h|h|h|h|h|h|h <;> simp [h]

def nativeExtensionSource (S P : Formula) :
    Proof (nativeExtensionAxioms S P)
      (.imp (wordProgress (wordDomain S) P) (nativeExtensionStatement S P)) :=
  (nativeExtensionScoped S P).proof

def nativeExtensionProgram (m : Nat) (S P : Formula) : Term :=
  let M := wordDomain S
  (nativeExtensionSource S P).linked [
    goodExtensionProgram m (unaryAt M 4 0) (unaryAt P 4 0),
    domainExtensionProgram m S,(prefixBoundAxiom m).program,
    closedEqTransportProgram 4 (goodTemplate M P),
    closedDNEProgram 4 (unaryAt P 4 0),
    closedDNEProgram 6 prefixPrincipalClause,closedDNEProgram 6 prefixGraphClause]

theorem nativeExtensionProgramLevel (m : Nat) (S P : Formula) :
    LevelTyped m [] (nativeExtensionProgram m S P)
      ((Formula.imp (wordProgress (wordDomain S) P) (nativeExtensionStatement S P)).readerType
        (rowAtomType arithmeticBaseTy m)) := by
  apply (nativeExtensionSource S P).linkedLevelTyped
    (Nat.eq_zero_of_le_zero (nativeExtensionScoped S P).need)
    (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties m)
  refine ⟨goodExtensionProgramLevel m _ _,domainExtensionProgramLevel m S,(prefixBoundAxiom m).programLevelTyped,
    closedEqTransportLevel m 4 (goodTemplate (wordDomain S) P) 4 0 3 3 0,?_,?_,?_,True.intro⟩
  all_goals apply closedDNELevel
  all_goals intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
    ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) m s).2,
    rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) m s⟩

theorem nativeExtensionProgramReal (m : Nat) (S P : Formula) (Mdl : PrefixModel) (R : Candidate) (ν : Nat → Nat) :
    RealComp Mdl.op ((Formula.imp (wordProgress (wordDomain S) P) (nativeExtensionStatement S P)).real
      Mdl.op R (rowInterpretation Mdl.op R Mdl.base m) ν) (nativeExtensionProgram m S P) [] := by
  apply (nativeExtensionSource S P).linkedReal (Nat.eq_zero_of_le_zero (nativeExtensionScoped S P).need)
  exact ⟨goodExtensionProgramReal m _ _ Mdl R ν,domainExtensionProgramReal m S Mdl R ν,
    Mdl.axiomReal (prefixBoundAxiom m) (by prefix_bounded) R ν,
    closedEqTransportReal m 4 (goodTemplate (wordDomain S) P) 4 0 3 3 0 (Or.inr ⟨rfl,rfl⟩) Mdl R ν,
    closedDNEReal Mdl.op R _ 4 _ ν,closedDNEReal Mdl.op R _ 6 _ ν,
    closedDNEReal Mdl.op R _ 6 _ ν,True.intro⟩

#print axioms nativeExtensionProgramLevel
#print axioms nativeExtensionProgramReal
#print axioms ScopedProof.nativeExtensionClosure

end ParameterFreeReaders.ObjectID

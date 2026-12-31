import ParameterFreeReadersCoding.PrefixModels
import ParameterFreeReadersCoding.PriorRowPrograms

namespace ParameterFreeReaders.ObjectID
open Buchholz RowRealizability

def rnAlphabet (m k i : Nat) : Formula :=
  if i<m then rowAtom i (.var 0) else (RNFormula m k).conj (OAtom m (.var 0))

def rnLowMemberStatement (m k i : Nat) : Formula :=
  allClose 3 (.imp (unaryAt (RNFormula m (k+1)) 3 2)
    (.imp (memberAtom (.var 1) (.var 2))
      (.imp (principalPairAtom i (.var 0) (.var 1))
        (sliceAt i (rowAtom i (.var 0)) 3 1))))

def rnHighMemberStatement (m k : Nat) : Formula :=
  allClose 3 (.imp (unaryAt (RNFormula m (k+1)) 3 2)
    (.imp (memberAtom (.var 1) (.var 2))
      (.imp (principalPairAtom m (.var 0) (.var 1))
        (sliceAt m ((RNFormula m k).conj (OAtom m (.var 0))) 3 1))))

def rnAtLegal (_k t : Nat) : Formula := legalAtom (.var t)
def rnAtPrior (m k t : Nat) : Formula := unaryAt (priorRows m) k t
def rnAtBound (m j _k t : Nat) : Formula := ltAtom (.var t) (.lit (code (B m j)))

theorem rnAtExact (m j k t : Nat) :
    unaryAt (RNFormula m j) k t=
      (rnAtLegal k t).conj ((rnAtPrior m k t).conj (rnAtBound m j k t)) := rfl

def rnMemberDNE1 (m k : Nat) : Formula :=
  allClose 3 (dneStatement ((rnAtPrior m 3 2).conj (rnAtBound m (k+1) 3 2)))
def rnMemberDNE2 (m : Nat) : Formula := allClose 3 (dneStatement (rnAtPrior m 3 2))
def rnMemberDNE3 : Formula := allClose 3 (dneStatement (legalAtom (.var 2)))
def rnMemberDNE4 (m k : Nat) : Formula := allClose 3 (dneStatement (rnAtBound m (k+1) 3 2))

def rnLowRoster (m k i : Nat) : List Formula :=
  [subset (priorRows m) (priorClause i),lowFStatement i,rnMemberDNE1 m k,rnMemberDNE2 m]

namespace ScopedProof

def rnLowMember (m k i : Nat) :
    ScopedProof (rnLowRoster m k i) (rnLowMemberStatement m k i) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := rnLowRoster m k i
  let R := unaryAt (RNFormula m (k+1)) 3 2
  let M := memberAtom (.var 1) (.var 2)
  let E := principalPairAtom i (.var 0) (.var 1)
  let Γa := E::M::R::shiftContext 3 Γ
  change ScopedProof Γa (sliceAt i (rowAtom i (.var 0)) 3 1) 3
  let lift3 {q} (h : ScopedProof Γ (allClose 3 q) 0) : ScopedProof Γa q 3 :=
    weakenLeft (weakenLeft (weakenLeft (openThree h)))
  have hR : ScopedProof Γa ((rnAtLegal 3 2).conj ((rnAtPrior m 3 2).conj (rnAtBound m (k+1) 3 2))) 3 := by
    rw [← rnAtExact]
    exact .hyp 2 rfl
  have hP := conjLeft (lift3 (show ScopedProof Γ (rnMemberDNE2 m) 0 from .hyp 3 rfl))
    (conjRight (lift3 (show ScopedProof Γ (rnMemberDNE1 m k) 0 from .hyp 2 rfl)) hR)
  have hProj : ScopedProof Γa (shiftedFormula 3 (subset (priorRows m) (priorClause i))) 3 :=
    weakenLeft (weakenLeft (weakenLeft (shiftTimes (show ScopedProof Γ
      (subset (priorRows m) (priorClause i)) 0 from .hyp 0 rfl) 3)))
  have hC := ScopedProof.impE (priorProjectionAt 2 (by decide) hProj) hP
  have hF := lift3 (show ScopedProof Γ (lowFStatement i) 0 from .hyp 1 rfl)
  have hrow := ScopedProof.impE (priorClauseUse 0 (by decide) hC)
    (ScopedProof.impE (ScopedProof.impE hF (.hyp 1 rfl)) (.hyp 0 rfl))
  exact sliceIntro 0 (by decide) (.hyp 0 rfl) hrow

end ScopedProof

def rnLowMemberProgram (grade m k i : Nat) (hi : i<m) : RowProgram grade (rnLowMemberStatement m k i) where
  trace := .linked (ScopedProof.rnLowMember m k i) traceRoster![
    (priorProjection grade i m hi).trace,ProofTrace.arithmetic (lowFAxiom grade i),
    ProofTrace.dne grade 3 ((rnAtPrior m 3 2).conj (rnAtBound m (k+1) 3 2)),
    ProofTrace.dne grade 3 (rnAtPrior m 3 2)]
  level := by
    apply (ScopedProof.rnLowMember m k i).proof.linkedLevelTyped
      (Nat.eq_zero_of_le_zero (ScopedProof.rnLowMember m k i).need)
      (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties grade)
    refine ⟨(priorProjection grade i m hi).level,(lowFAxiom grade i).programLevelTyped,?_,?_,True.intro⟩
    all_goals apply closedDNELevel
    all_goals intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
      ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) grade s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) grade s⟩
  real Mdl R ν := (ScopedProof.rnLowMember m k i).proof.linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.rnLowMember m k i).need)
    ⟨(priorProjection grade i m hi).real Mdl R ν,Mdl.axiomReal (lowFAxiom grade i) (by prefix_bounded) R ν,
      closedDNEReal Mdl.op R _ 3 _ ν,closedDNEReal Mdl.op R _ 3 _ ν,True.intro⟩

def highMemberDNE1 : Formula := allClose 3 (dneStatement (legalAtom (.var 0)))
def highMemberDNE2 (m k : Nat) : Formula :=
  allClose 3 (dneStatement ((OAtom m (.var 0)).conj (rnAtBound m k 3 0)))
def highMemberDNE3 (m : Nat) : Formula := allClose 3 (dneStatement (OAtom m (.var 0)))
def highMemberDNE4 (m k : Nat) : Formula := allClose 3 (dneStatement (rnAtBound m k 3 0))

def rnHighRoster (m k : Nat) : List Formula :=
  [highLegalStatement m k,highPriorStatement m (priorRows m),
    rnMemberDNE1 m k,rnMemberDNE2 m,rnMemberDNE3,rnMemberDNE4 m k,
    highMemberDNE1,highMemberDNE2 m k,highMemberDNE3 m,highMemberDNE4 m k]

namespace ScopedProof

def rnHighMember (m k : Nat) :
    ScopedProof (rnHighRoster m k) (rnHighMemberStatement m k) 0 := by
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.allI
  apply ScopedProof.impI
  apply ScopedProof.impI
  apply ScopedProof.impI
  let Γ := rnHighRoster m k
  let R := unaryAt (RNFormula m (k+1)) 3 2
  let M := memberAtom (.var 1) (.var 2)
  let E := principalPairAtom m (.var 0) (.var 1)
  let Γa := E::M::R::shiftContext 3 Γ
  change ScopedProof Γa (sliceAt m ((RNFormula m k).conj (OAtom m (.var 0))) 3 1) 3
  let lift3 {q} (h : ScopedProof Γ (allClose 3 q) 0) : ScopedProof Γa q 3 :=
    weakenLeft (weakenLeft (weakenLeft (openThree h)))
  have hR : ScopedProof Γa ((rnAtLegal 3 2).conj ((rnAtPrior m 3 2).conj (rnAtBound m (k+1) 3 2))) 3 := by
    rw [← rnAtExact]; exact .hyp 2 rfl
  have hL := conjLeft (lift3 (show ScopedProof Γ rnMemberDNE3 0 from .hyp 4 rfl)) hR
  have hU := conjRight (lift3 (show ScopedProof Γ (rnMemberDNE1 m k) 0 from .hyp 2 rfl)) hR
  have hP := conjLeft (lift3 (show ScopedProof Γ (rnMemberDNE2 m) 0 from .hyp 3 rfl)) hU
  have hb := conjRight (lift3 (show ScopedProof Γ (rnMemberDNE4 m k) 0 from .hyp 5 rfl)) hU
  have hM : ScopedProof Γa M 3 := .hyp 1 rfl
  have hE : ScopedProof Γa E 3 := .hyp 0 rfl
  have hFacts := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (lift3 (show ScopedProof Γ (highLegalStatement m k) 0 from .hyp 0 rfl)) hL) hb) hM) hE
  have hLegal := conjLeft (lift3 (show ScopedProof Γ highMemberDNE1 0 from .hyp 6 rfl)) hFacts
  have hOb := conjRight (lift3 (show ScopedProof Γ (highMemberDNE2 m k) 0 from .hyp 7 rfl)) hFacts
  have hO := conjLeft (lift3 (show ScopedProof Γ (highMemberDNE3 m) 0 from .hyp 8 rfl)) hOb
  have hB := conjRight (lift3 (show ScopedProof Γ (highMemberDNE4 m k) 0 from .hyp 9 rfl)) hOb
  have hPrior := ScopedProof.impE (ScopedProof.impE (ScopedProof.impE
    (lift3 (show ScopedProof Γ (highPriorStatement m (priorRows m)) 0 from .hyp 1 rfl)) hM) hE) hP
  have hD : ScopedProof Γa (unaryAt ((RNFormula m k).conj (OAtom m (.var 0))) 3 0) 3 := by
    change ScopedProof Γa ((unaryAt (RNFormula m k) 3 0).conj (OAtom m (.var 0))) 3
    rw [rnAtExact]
    exact conjI (conjI hLegal (conjI hPrior hB)) hO
  exact sliceIntro 0 (by decide) hE hD

end ScopedProof

def rnHighMemberProgram (grade m k : Nat) : RowProgram grade (rnHighMemberStatement m k) where
  trace := .linked (ScopedProof.rnHighMember m k) traceRoster![
    ProofTrace.arithmetic (highLegalAxiom grade m k),(highPriorProgram grade m m (Nat.le_refl _)).trace,
    ProofTrace.dne grade 3 ((rnAtPrior m 3 2).conj (rnAtBound m (k+1) 3 2)),
    ProofTrace.dne grade 3 (rnAtPrior m 3 2),ProofTrace.dne grade 3 (legalAtom (.var 2)),
    ProofTrace.dne grade 3 (rnAtBound m (k+1) 3 2),ProofTrace.dne grade 3 (legalAtom (.var 0)),
    ProofTrace.dne grade 3 ((OAtom m (.var 0)).conj (rnAtBound m k 3 0)),
    ProofTrace.dne grade 3 (OAtom m (.var 0)),ProofTrace.dne grade 3 (rnAtBound m k 3 0)]
  level := by
    apply (ScopedProof.rnHighMember m k).proof.linkedLevelTyped
      (Nat.eq_zero_of_le_zero (ScopedProof.rnHighMember m k).need)
      (rowAtomTypeAtLevel arithmeticBaseTy arithmeticBaseTyProperties grade)
    refine ⟨(highLegalAxiom grade m k).programLevelTyped,(highPriorProgram grade m m (Nat.le_refl _)).level,
      ?_,?_,?_,?_,?_,?_,?_,?_,True.intro⟩
    all_goals apply closedDNELevel
    all_goals intro s; exact ⟨(rowBaseTypeProperties arithmeticBaseTy (fun s =>
      ⟨(arithmeticBaseTyProperties s).1,(arithmeticBaseTyProperties s).2.1⟩) grade s).2,
      rowBaseTypeLevel arithmeticBaseTy (fun s => (arithmeticBaseTyProperties s).2.2) grade s⟩
  real Mdl R ν := (ScopedProof.rnHighMember m k).proof.linkedReal
    (Nat.eq_zero_of_le_zero (ScopedProof.rnHighMember m k).need)
    ⟨Mdl.axiomReal (highLegalAxiom grade m k) (by prefix_bounded) R ν,(highPriorProgram grade m m (Nat.le_refl _)).real Mdl R ν,
      closedDNEReal Mdl.op R _ 3 _ ν,closedDNEReal Mdl.op R _ 3 _ ν,
      closedDNEReal Mdl.op R _ 3 _ ν,closedDNEReal Mdl.op R _ 3 _ ν,
      closedDNEReal Mdl.op R _ 3 _ ν,closedDNEReal Mdl.op R _ 3 _ ν,
      closedDNEReal Mdl.op R _ 3 _ ν,closedDNEReal Mdl.op R _ 3 _ ν,True.intro⟩

#print axioms rnLowMemberProgram
#print axioms rnHighMemberProgram

end ParameterFreeReaders.ObjectID

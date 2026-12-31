import ParameterFreeReaders.BuchholzStock

namespace ParameterFreeReaders.Buchholz

def successorTerm (t : Term) : Term := rawConcat t oneTerm

theorem successorDomain (t : Term) : fundDomain (successorTerm t)=.successor :=
  fundDomainConcat t oneTerm (by intro h; cases h)

theorem successorBranch (t : Term) : fundBranch (successorTerm t) (.num 0)=t := by
  unfold successorTerm
  rw [fundBranchConcat t oneTerm (by intro h; cases h)]
  have h : fundBranch oneTerm (.num 0)=.zero := by simp [oneTerm,D,fundBranch]
  rw [h,rawConcatZero]

def expandSuccessor (σ : Nat) (t : Term) (n : Nat) :
    RestrictedStep (D σ (successorTerm t)) (rawRepeat σ t (n+1)) where
  index := .num n
  admitted := by
    rw [fundDomainD σ (t:=successorTerm t) (rawConcatNonzero (by intro h; cases h)),successorDomain]
    trivial
  highFixed μ h := by
    rw [fundDomainD σ (t:=successorTerm t) (rawConcatNonzero (by intro h; cases h)),successorDomain] at h
    cases h
  target := by
    have hn : successorTerm t≠.zero := rawConcatNonzero (by intro h; cases h)
    cases hs : successorTerm t with
    | zero => contradiction
    | cons i a u =>
      have hd := successorDomain t
      have hb := successorBranch t
      rw [hs] at hd hb
      rw [D,fundBranch,hd,hb]
      rfl

/-- Ordinary propagation under E, S or D: exactly two physical
copies of the transformed premise, then a path replacing the last by 1. -/
def ordinaryTransformPath (σ : Nat) (t : Term) :
    RestrictedPath (D σ (successorTerm t)) (successorTerm (D σ t)) :=
  .step (expandSuccessor σ t 1)
    ((rawRepeatAppendOne σ t 1).symm ▸
      (rawToOne (D σ t) (by intro h; cases h)).concat (D σ t))

/-- The principal substitution case needs two additional ordinary
inference layers, reached by replacing the extra high copy by 2. -/
def principalSubstitutionPath (ν : Nat) (hν : 0<ν) (t : Term) :
    RestrictedPath (D ν (successorTerm t)) (rawConcat (D ν t) (numeralWord 2)) :=
  .step (expandSuccessor ν t 1)
    ((rawRepeatAppendOne ν t 1).symm ▸
      (highToNumeral ν hν t 2).concat (D ν t))

/-- Complex cut-degree reduction: three copies then transform
the last into one for the actual repetition. -/
def complexCutPath (ν : Nat) (t : Term) :
    RestrictedPath (D ν (successorTerm t))
      (successorTerm (rawRepeat ν t 2)) :=
  .step (expandSuccessor ν t 2)
    ((rawRepeatAppendOne ν t 2).symm ▸
      (rawToOne (D ν t) (by intro h; cases h)).concat (rawRepeat ν t 2))

theorem collapsedHighBranchOne (σ μ : Nat) (t : Term)
    (hd : fundDomain t=.high μ) (hσ : σ≤μ) :
    fundBranch (D σ t) (.num 1)=
      D σ (fundBranch t (.high (D μ (fundBranch t (.high (highSeed μ)))))) := by
  cases t with
  | zero => cases hd
  | cons i a u =>
    rw [D,fundBranch,hd]
    simp [show ¬ μ<σ by omega,FundIndex.number]
    rfl

def collapsedHighStep (σ μ : Nat) (t : Term)
    (hd : fundDomain t=.high μ) (hσ : σ≤μ) :
    RestrictedStep (D σ t)
      (D σ (fundBranch t (.high (D μ (fundBranch t (.high (highSeed μ))))))) where
  index := .num 1
  admitted := by
    have ht : t≠.zero := by intro h; subst t; cases hd
    rw [fundDomainD σ ht,hd]
    simp [FundDomain.collapse,show ¬ μ<σ by omega,FundDomain.admits]
  highFixed j h := by
    have ht : t≠.zero := by intro h; subst t; cases hd
    rw [fundDomainD σ ht,hd] at h
    simp [FundDomain.collapse,show ¬ μ<σ by omega] at h
  target := collapsedHighBranchOne σ μ t hd hσ

#print axioms ordinaryTransformPath
#print axioms principalSubstitutionPath
#print axioms complexCutPath
#print axioms collapsedHighStep

end ParameterFreeReaders.Buchholz

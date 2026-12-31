import ParameterFreeReaders.BuchholzFundamental

namespace ParameterFreeReaders.Buchholz

/-- A certified actual restricted branch, retaining its literal index and
target. Only the distinguished branch is used in a high domain. -/
structure RestrictedStep (t u : Term) where
  index : FundIndex
  admitted : (fundDomain t).admits index
  highFixed : ∀ μ, fundDomain t=.high μ → index=.high (highSeed μ)
  target : fundBranch t index=u

theorem RestrictedStep.strict {t u} (s : RestrictedStep t u) : LT u t :=
  s.target ▸ fundBranchStrict t s.index s.admitted

def defaultRestricted {t : Term} (ht : t≠.zero) : RestrictedStep t (defaultStep t) where
  index := (fundDomain t).default
  admitted := defaultAdmitted ht
  highFixed μ h := by rw [h]; rfl
  target := fundDefaultExact t

inductive RestrictedPath : Term → Term → Type where
  | same (t : Term) : RestrictedPath t t
  | step {t u v} : RestrictedStep t u → RestrictedPath u v → RestrictedPath t v

def RestrictedPath.indices {t u} : RestrictedPath t u → List FundIndex
  | .same _ => []
  | .step s p => s.index::p.indices

def RestrictedPath.join {t u v} (p : RestrictedPath t u) (q : RestrictedPath u v) : RestrictedPath t v :=
  match p with
  | .same _ => q
  | .step s r => .step s (r.join q)

def deleteRestricted (t : Term) : RestrictedPath t .zero :=
  if h : t=.zero then h.symm ▸ RestrictedPath.same .zero
  else .step (defaultRestricted h) (deleteRestricted (defaultStep t))
termination_by defaultWeight t
decreasing_by exact defaultWeightDecrease _ h

theorem deleteRestrictedLength (t : Term) : (deleteRestricted t).indices.length≤defaultWeight t := by
  induction t using (measure defaultWeight).wf.induction with
  | h t ih =>
    rw [deleteRestricted]
    split
    · rename_i he
      subst t
      exact Nat.zero_le _
    · rename_i hn
      have hd := defaultWeightDecrease t hn
      have h := ih (defaultStep t) hd
      simp only [RestrictedPath.indices,List.length_cons]
      omega

theorem rawConcatZero (t : Term) : rawConcat t .zero=t := by
  induction t with
  | zero => rfl
  | cons i a t ia it => simp [rawConcat,it]

theorem rawConcatNonzero {a t : Term} (ht : t≠.zero) : rawConcat a t≠.zero := by
  cases a with
  | zero => exact ht
  | cons => intro h; cases h

theorem fundDomainTail {i a t} (h : t≠.zero) : fundDomain (.cons i a t)=fundDomain t := by
  cases t with
  | zero => contradiction
  | cons => rfl

theorem fundBranchTail {i a t} (h : t≠.zero) (z : FundIndex) :
    fundBranch (.cons i a t) z=.cons i a (fundBranch t z) := by
  cases t with
  | zero => contradiction
  | cons => rw [fundBranch]

theorem fundDomainConcat (a t : Term) (ht : t≠.zero) :
    fundDomain (rawConcat a t)=fundDomain t := by
  induction a with
  | zero => rfl
  | cons i b a ib ih =>
    unfold rawConcat
    rw [fundDomainTail (rawConcatNonzero ht),ih]

theorem fundBranchConcat (a t : Term) (ht : t≠.zero) (z : FundIndex) :
    fundBranch (rawConcat a t) z=rawConcat a (fundBranch t z) := by
  induction a with
  | zero => rfl
  | cons i b a ib ih =>
    unfold rawConcat
    rw [fundBranchTail (rawConcatNonzero ht),ih]

def RestrictedStep.concat (a : Term) {t u} (s : RestrictedStep t u) :
    RestrictedStep (rawConcat a t) (rawConcat a u) := by
  have ht : t≠.zero := by intro h; subst t; exact False.elim s.admitted
  exact {
    index := s.index
    admitted := by rw [fundDomainConcat a t ht]; exact s.admitted
    highFixed := fun μ h => s.highFixed μ (by rw [← fundDomainConcat a t ht]; exact h)
    target := by rw [fundBranchConcat a t ht,s.target] }

def RestrictedPath.concat (a : Term) {t u} (p : RestrictedPath t u) :
    RestrictedPath (rawConcat a t) (rawConcat a u) :=
  match p with
  | .same _ => .same _
  | .step s p => .step (s.concat a) (p.concat a)

theorem fundDomainD (σ : Nat) {t : Term} (ht : t≠.zero) :
    fundDomain (D σ t)=(fundDomain t).collapse σ := by
  cases t with
  | zero => contradiction
  | cons => rw [D,fundDomain]

def collapseIndex (σ : Nat) (d : FundDomain) (z : FundIndex) : FundIndex :=
  match d with
  | .successor => .num 0
  | .high μ => if μ<σ then z else .num 0
  | _ => z

theorem fundBranchD (σ : Nat) {t u} (s : RestrictedStep t u) :
    fundBranch (D σ t) (collapseIndex σ (fundDomain t) s.index)=D σ u := by
  have ht : t≠.zero := by intro h; subst t; exact False.elim s.admitted
  cases t with
  | zero => contradiction
  | cons i a t =>
    rw [D,fundBranch]
    cases hd : fundDomain (.cons i a t) with
    | empty => exact False.elim (nonzeroDomain ht hd)
    | successor =>
      have hi : s.index=.num 0 := by
        have h := s.admitted
        rw [hd] at h
        cases hz : s.index with
        | num n => rw [hz] at h; exact congrArg FundIndex.num h
        | high u => rw [hz] at h; exact False.elim h
      change rawRepeat σ (fundBranch (.cons i a t) (.num 0)) 1=D σ u
      rw [rawRepeatOne,← hi,s.target]
    | numeric =>
      change D σ (fundBranch (.cons i a t) s.index)=D σ u
      rw [s.target]
    | high μ =>
      by_cases hh : μ<σ
      · simp only [collapseIndex,hh,↓reduceIte]
        rw [s.target]
      · simp only [collapseIndex,hh,↓reduceIte,FundIndex.number]
        change D σ (fundBranch (.cons i a t) (.high (highSeed μ)))=D σ u
        rw [← s.highFixed μ hd,s.target]

def RestrictedStep.wrap (σ : Nat) {t u} (s : RestrictedStep t u) :
    RestrictedStep (D σ t) (D σ u) := by
  have ht : t≠.zero := by intro h; subst t; exact False.elim s.admitted
  refine ⟨collapseIndex σ (fundDomain t) s.index,?_,?_,fundBranchD σ s⟩
  · rw [fundDomainD σ ht]
    have ha := s.admitted
    cases hd : fundDomain t with
    | empty => exact False.elim (nonzeroDomain ht hd)
    | successor => trivial
    | numeric => rw [hd] at ha; simpa [FundDomain.collapse,collapseIndex] using ha
    | high μ =>
      by_cases hh : μ<σ
      · rw [hd] at ha; simpa [FundDomain.collapse,collapseIndex,hh] using ha
      · simp [FundDomain.collapse,collapseIndex,hh,FundDomain.admits]
  · intro μ h
    rw [fundDomainD σ ht] at h
    cases hd : fundDomain t with
    | empty => exact False.elim (nonzeroDomain ht hd)
    | successor | numeric => rw [hd] at h; simp [FundDomain.collapse] at h
    | high ν =>
      by_cases hh : ν<σ
      · rw [hd] at h
        simp only [FundDomain.collapse,hh,↓reduceIte,FundDomain.high.injEq] at h
        subst ν
        simp only [collapseIndex,hh,↓reduceIte]
        exact s.highFixed μ hd
      · rw [hd] at h; simp [FundDomain.collapse,hh] at h

def RestrictedPath.wrap (σ : Nat) {t u} (p : RestrictedPath t u) :
    RestrictedPath (D σ t) (D σ u) :=
  match p with
  | .same _ => .same _
  | .step s p => .step (s.wrap σ) (p.wrap σ)

#print axioms deleteRestrictedLength
#print axioms RestrictedStep.concat
#print axioms RestrictedStep.wrap

end ParameterFreeReaders.Buchholz

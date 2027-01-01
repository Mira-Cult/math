import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressTermEquality
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
noncomputable section
open Classical

abbrev Carrier := Quotient (s.termSetoid eq hEq)
def mkTerm (t : NTerm) : s.Carrier eq hEq := Quotient.mk _ t

theorem mkTermEq (t u : NTerm) : s.mkTerm eq hEq t=s.mkTerm eq hEq u ↔ s.equal eq t u :=
  by
    change (Quotient.mk (s.termSetoid eq hEq) t=Quotient.mk (s.termSetoid eq hEq) u) ↔ (s.termSetoid eq hEq).r t u
    exact ⟨Quotient.exact,Quotient.sound⟩

def representative (x : s.Carrier eq hEq) : NTerm :=
  Classical.choose (Quotient.exists_rep x)
theorem representativeExact (x : s.Carrier eq hEq) :
    s.mkTerm eq hEq (s.representative eq hEq x)=x :=
  Classical.choose_spec (Quotient.exists_rep x)

def successor : s.Carrier eq hEq → s.Carrier eq hEq :=
  Quotient.map NTerm.succ (fun _ _ h=>s.equalSucc eq hEq h)
theorem successorMk (t : NTerm) :
    s.successor eq hEq (s.mkTerm eq hEq t)=s.mkTerm eq hEq t.succ := rfl

def zero : s.Carrier eq hEq := s.mkTerm eq hEq (.num 0)

def envTerms (ρ : Nat→s.Carrier eq hEq) : Nat→NTerm :=
  fun n=>s.representative eq hEq (ρ n)

def Eval (A : Formula) (ρ : Nat→s.Carrier eq hEq) : Prop :=
  s.Has (A.subst (s.envTerms eq hEq ρ))

/-- The formula's truth is independent of the chosen representatives,
even with arbitrary row predicates and a free progression symbol. -/
theorem evalRepresented (A : Formula) (ρ : Nat→s.Carrier eq hEq) (f : Nat→NTerm)
    (h : ∀ n,s.mkTerm eq hEq (f n)=ρ n) :
    s.Eval eq hEq A ρ ↔ s.Has (A.subst f) := by
  unfold Eval
  apply s.hasSubstCongr eq hEq
  intro n _
  apply (s.mkTermEq eq hEq _ _).mp
  rw [h n]
  exact s.representativeExact eq hEq _

theorem evalNeg (A : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq A.neg ρ ↔ ¬s.Eval eq hEq A ρ := by
  unfold Eval
  rw [Formula.neg_subst,s.hasNeg]

theorem evalConj (A D : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (.conj A D) ρ ↔ s.Eval eq hEq A ρ ∧ s.Eval eq hEq D ρ :=
  s.hasConj _ _

theorem evalDisj (A D : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (.disj A D) ρ ↔ s.Eval eq hEq A ρ ∨ s.Eval eq hEq D ρ :=
  s.hasDisj _ _

def bindEnv {M : Type} (x : M) (ρ : Nat→M) : Nat→M
  | 0=>x
  | n+1=>ρ n

theorem bindSubst (A : Formula) (f : Nat→NTerm) (t : NTerm) :
    (A.subst (subLift f)).at t = A.subst (bindEnv t f) := by
  rw [Formula.at,Formula.subst_comp]
  congr 1
  funext n
  cases n with
  | zero=>rfl
  | succ n=>exact termAtShift (f n) t

theorem evalAll (A : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (.all A) ρ ↔ ∀ x,s.Eval eq hEq A (bindEnv x ρ) := by
  unfold Eval
  rw [Formula.subst,s.hasAllIff]
  constructor
  · intro h x
    let t:=s.representative eq hEq x
    have q:=h t
    rw [bindSubst] at q
    apply (s.evalRepresented eq hEq A (bindEnv x ρ) (bindEnv t (s.envTerms eq hEq ρ)) ?_).mpr q
    intro n
    cases n with
    | zero=>exact s.representativeExact eq hEq x
    | succ n=>exact s.representativeExact eq hEq (ρ n)
  · intro h t
    have q := h (s.mkTerm eq hEq t)
    rw [bindSubst]
    apply (s.evalRepresented eq hEq A (bindEnv (s.mkTerm eq hEq t) ρ)
      (bindEnv t (s.envTerms eq hEq ρ)) ?_).mp q
    intro n
    cases n with
    | zero=>rfl
    | succ n=>exact s.representativeExact eq hEq (ρ n)

theorem evalEx (A : Formula) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (.ex A) ρ ↔ ∃ x,s.Eval eq hEq A (bindEnv x ρ) := by
  unfold Eval
  rw [Formula.subst,s.hasExIff]
  constructor
  · rintro ⟨t,h⟩
    rw [bindSubst] at h
    refine ⟨s.mkTerm eq hEq t,?_⟩
    apply (s.evalRepresented eq hEq A (bindEnv (s.mkTerm eq hEq t) ρ)
      (bindEnv t (s.envTerms eq hEq ρ)) ?_).mpr h
    intro n
    cases n with
    | zero=>rfl
    | succ n=>exact s.representativeExact eq hEq (ρ n)
  · rintro ⟨x,h⟩
    let t:=s.representative eq hEq x
    refine ⟨t,?_⟩
    rw [bindSubst]
    apply (s.evalRepresented eq hEq A (bindEnv x ρ) (bindEnv t (s.envTerms eq hEq ρ)) ?_).mp h
    intro n
    cases n with
    | zero=>exact s.representativeExact eq hEq x
    | succ n=>exact s.representativeExact eq hEq (ρ n)

theorem evalProof (A : Formula) (d : UniformInitial B truth [A]) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq A ρ := by
  unfold Eval
  exact s.hasProof (d.subst s.valuation s.bankScoped (s.envTerms eq hEq ρ))

#print axioms evalRepresented
#print axioms evalAll
#print axioms evalProof
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed

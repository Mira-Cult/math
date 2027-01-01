import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressTermModel
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed
variable {V : Type} {B : Bank} {truth : V→Nat→List Nat→Bool}
variable (s : Seed B truth) (eq : Nat)
variable (hEq : ∀ v x y,truth v eq [x,y]=true ↔ x=y)
noncomputable section
open Classical

theorem evalSequent (Γ : Sequent) (d : UniformInitial B truth Γ)
    (ρ : Nat→s.Carrier eq hEq) :
    ∃ p∈Γ,s.Eval eq hEq p ρ := by
  apply Classical.byContradiction
  intro h
  have q := d.subst s.valuation s.bankScoped (s.envTerms eq hEq ρ)
  apply s.hasNegatedSequent _ q
  intro f hf
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hf
  apply (s.hasNeg _).mpr
  intro e
  exact h ⟨p,hp,e⟩

theorem evalRename (A : Formula) (r : Nat→Nat) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (A.rename r) ρ ↔ s.Eval eq hEq A (ρ ∘ r) := by
  change s.Has ((A.rename r).subst (s.envTerms eq hEq ρ)) ↔ _
  rw [Formula.rename_subst]
  symm
  apply s.evalRepresented
  intro n
  exact s.representativeExact eq hEq (ρ (r n))

def termValue (t : NTerm) (ρ : Nat→s.Carrier eq hEq) : s.Carrier eq hEq :=
  s.mkTerm eq hEq (t.subst (s.envTerms eq hEq ρ))

theorem termValueVar (ρ : Nat→s.Carrier eq hEq) (n : Nat) :
    s.termValue eq hEq (.var n) ρ=ρ n :=
  s.representativeExact eq hEq _

theorem termValueNum (ρ : Nat→s.Carrier eq hEq) (n : Nat) :
    s.termValue eq hEq (.num n) ρ=s.mkTerm eq hEq (.num n) := rfl

theorem termValueSucc (ρ : Nat→s.Carrier eq hEq) (t : NTerm) :
    s.termValue eq hEq t.succ ρ=s.successor eq hEq (s.termValue eq hEq t ρ) := by
  unfold termValue
  rw [NTerm.succ,NTerm.subst_add]
  rfl

theorem evalAt (A : Formula) (t : NTerm) (ρ : Nat→s.Carrier eq hEq) :
    s.Eval eq hEq (A.at t) ρ ↔ s.Eval eq hEq A (bindEnv (s.termValue eq hEq t ρ) ρ) := by
  change s.Has ((A.at t).subst (s.envTerms eq hEq ρ)) ↔ _
  rw [Formula.at_subst,bindSubst]
  symm
  apply s.evalRepresented
  intro n
  cases n with
  | zero=>rfl
  | succ n=>exact s.representativeExact eq hEq (ρ n)

theorem evalShiftParams (A : Formula) (ρ : Nat→s.Carrier eq hEq) (x y : s.Carrier eq hEq) :
    s.Eval eq hEq A.shiftParams (bindEnv y (bindEnv x ρ)) ↔
      s.Eval eq hEq A (bindEnv y ρ) := by
  unfold Formula.shiftParams
  rw [s.evalRename]
  have e : bindEnv y (bindEnv x ρ) ∘ renLift Nat.succ = bindEnv y ρ := by
    funext n
    cases n <;> rfl
  rw [e]

/-- Full first-order induction, for arbitrary formulas involving every
ordinary row and the free arithmetic predicate, in the actual quotient
Henkin model of uniform ordinary source proofs. -/
theorem evalInduction (F : Formula) (ρ : Nat→s.Carrier eq hEq)
    (base : s.Eval eq hEq F (bindEnv (s.zero eq hEq) ρ))
    (step : ∀ x,s.Eval eq hEq F (bindEnv x ρ) →
      s.Eval eq hEq F (bindEnv (s.successor eq hEq x) ρ)) :
    ∀ x,s.Eval eq hEq F (bindEnv x ρ) := by
  intro x
  let r := bindEnv x ρ
  have q := s.evalSequent eq hEq _ (UniformInitial.ofParametric s.valuation
      (ParametricProof.ind F.shiftParams (.var 0))) r
  obtain ⟨A,hA,hv⟩:=q
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hA
  rcases hA with ha|ha|ha
  · subst A
    rw [s.evalNeg,s.evalAt,s.termValueNum,s.evalShiftParams] at hv
    exact False.elim (hv base)
  · subst A
    unfold Formula.inductionFailure at hv
    rw [s.evalEx] at hv
    obtain ⟨y,hy⟩:=hv
    rw [s.evalConj,s.evalNeg,s.evalAt,s.termValueSucc,s.termValueVar] at hy
    -- The second term occurs below one more binder. Its shift is
    -- removed by the same concrete semantic shift-parameter law.
    have ha := (s.evalShiftParams eq hEq F ρ x y).mp hy.1
    have hb : s.Eval eq hEq F.shiftParams.shiftParams
        (bindEnv (s.successor eq hEq y) (bindEnv y (bindEnv x ρ))) := by
      apply (s.evalShiftParams eq hEq F.shiftParams (bindEnv x ρ) y _).mpr
      exact (s.evalShiftParams eq hEq F ρ x _).mpr (step y ha)
    exact False.elim (hy.2 hb)
  · subst A
    rw [Formula.shiftParams_at_var] at hv
    exact hv

#print axioms evalInduction
#print axioms evalSequent
end
end ParameterFreeReaders.Buchholz.ID.UniformHenkin.Seed

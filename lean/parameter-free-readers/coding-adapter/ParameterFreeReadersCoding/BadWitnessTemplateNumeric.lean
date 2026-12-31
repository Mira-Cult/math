import ParameterFreeReadersCoding.OracleBadTemplate
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders

theorem badWitnessNumSubst (s : RuntimeSymbols) (A : NamedTy) (ha : A.general)
    (names ρ : Nat→Formula) (v : NTerm) (W : Formula) (σ : Nat→NTerm) :
    (badWitness s A names ρ v W).subst σ=
      badWitness s A (fun i=>paramSubst (names i) σ) (fun i=>paramSubst (ρ i) σ) (v.subst σ) (paramSubst W σ) := by
  rw [←unpackBadExact,structuredBadNumSubst s A ha,unpackWitnessSubst,unpackBadExact]

/-- All ambient free type assignments are irrelevant for a closed
declaration; the inner universally bound oracle columns are retained. -/
theorem badWitnessTypeAgree (s : RuntimeSymbols) (A : NamedTy) (ha : A.general)
    (names ρ τ : Nat→Formula) (v : NTerm) (W : Formula) (n : Nat)
    (hc : A.closedAt n) (h : ∀ i<n,ρ i=τ i) :
    badWitness s A names ρ v W=badWitness s A names τ v W := by
  induction A generalizing names ρ τ v W n with
  | nat | named=>rfl
  | var i=>simp only [badWitness,localPred]; rw [h i hc]
  | arr A C ihA ihC=>
    by_cases hL:(NamedTy.arr A C).localType
    · rw [badWitnessLocal _ _ hL,badWitnessLocal _ _ hL,localPredAgree s names ρ τ _ hL n hc h]
    · have hB:localBool (.arr A C)=false := by
        cases he:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hL ((localBoolExact _).mp he))
      simp only [badWitness,hB,Bool.false_eq_true,↓reduceIte]
      have h' (m : Nat) : ∀ i<n,shiftAssignments ρ m i=shiftAssignments τ m i := by
        induction m with
        | zero=>exact h
        | succ m ih=>intro i hi; exact congrArg shiftPred (ih i hi)
      rw [localPredAgree s _ _ _ A ha.1 n hc.1 (h' 2),ihC ha.2 _ _ _ _ _ n hc.2 (h' 3)]
  | all C ih=>
    simp only [badWitness]
    apply congrArg (fun D=>Formula.disj (.arith s.poly [v] false) (.ex (.conj
      (fieldMember (shiftPred W) 1 (.var 0)) (.conj
        (.all (.disj D (retOK s (.var 0) (.var 1)))) (openOK s (v.rename Nat.succ) (.var 0)).neg))))
    apply ih ha _ _ _ _ _ (n+1) hc
    intro i hi
    cases i with
    | zero=>rfl
    | succ i=>
      change shiftAssignments ρ 2 i=shiftAssignments τ 2 i
      have he:=h i (by omega)
      exact congrArg (fun F=>shiftPred (shiftPred F)) he

theorem badWitnessNamesAgree (s : RuntimeSymbols) (A : NamedTy) (ha : A.general)
    (names N ρ : Nat→Formula) (v : NTerm) (W : Formula) (n : Nat)
    (hc : A.namesBelow n) (h : ∀ i<n,names i=N i) :
    badWitness s A names ρ v W=badWitness s A N ρ v W := by
  induction A generalizing names N ρ v W with
  | nat | var=>rfl
  | named i=>simp only [badWitness,localPred]; rw [h i hc]
  | arr A C ihA ihC=>
    by_cases hL:(NamedTy.arr A C).localType
    · rw [badWitnessLocal _ _ hL,badWitnessLocal _ _ hL,localPredNamesEq s names N ρ _ hL n hc h]
    · have hB:localBool (.arr A C)=false := by
        cases he:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hL ((localBoolExact _).mp he))
      simp only [badWitness,hB,Bool.false_eq_true,↓reduceIte]
      have h' (m : Nat) : ∀ i<n,shiftAssignments names m i=shiftAssignments N m i := by
        induction m with
        | zero=>exact h
        | succ m ih=>intro i hi; exact congrArg shiftPred (ih i hi)
      rw [localPredNamesEq s _ _ _ A ha.1 n hc.1 (h' 2),ihC ha.2 _ _ _ _ _ hc.2 (h' 3)]
  | all C ih=>
    simp only [badWitness]
    have h' : ∀ i<n,shiftAssignments names 2 i=shiftAssignments N 2 i:=fun i hi=>congrArg (fun F=>shiftPred (shiftPred F)) (h i hi)
    rw [ih ha _ _ _ _ _ hc h']

#print axioms badWitnessNumSubst
#print axioms badWitnessTypeAgree
#print axioms badWitnessNamesAgree
end ParameterFreeReaders.Buchholz.ID.Candidates

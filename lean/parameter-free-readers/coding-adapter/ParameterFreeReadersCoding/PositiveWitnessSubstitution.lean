import ParameterFreeReadersCoding.PositiveWitnessFormula
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

theorem localRenameIff (a : NamedTy) (f : Nat→Nat) : (a.rename f).localType↔a.localType := by
  induction a with
  | nat | var | named | all=>rfl
  | arr a b ia ib=>simp only [NamedTy.rename,NamedTy.localType,ia,ib]

theorem liftLocalSub (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType) :
    ∀ i,(NamedTy.liftSub σ i).localType := by
  intro i
  cases i with
  | zero=>trivial
  | succ j=>exact (localRenameIff _ _).mpr (hσ j)

theorem shiftAssignmentsLocal (s : RuntimeSymbols) (names ρ : Nat→Formula) (σ : Nat→NamedTy)
    (hσ : ∀ i,(σ i).localType) (n : Nat) :
    shiftAssignments (fun i=>localPred s names ρ (σ i)) n=
      (fun i=>localPred s (shiftAssignments names n) (shiftAssignments ρ n) (σ i)) := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [shiftAssignments,ih]
    funext i
    exact shiftLocal s _ _ _ (hσ i)

theorem localLiftSub (s : RuntimeSymbols) (names ρ : Nat→Formula) (U : Formula)
    (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType) :
    (fun i=>localPred s names (extendAssignment U ρ) (NamedTy.liftSub σ i))=
      extendAssignment U (fun i=>localPred s names ρ (σ i)) := by
  funext i
  cases i with
  | zero=>rfl
  | succ j=>
    change localPred s names (extendAssignment U ρ) ((σ j).rename Nat.succ)=_
    rw [local_rename s _ _ _ (hσ j)]
    rfl

/-- Exact finite formula identity for specializing any general positive
named type at a local type assignment.  The actual witness set and
its numeric fields are unchanged; no formula is evaluated for truth. -/
theorem badWitnessSubst (s : RuntimeSymbols) (a : NamedTy) (ha : a.general)
    (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType)
    (names ρ : Nat→Formula) (v : NTerm) (w : Formula) :
    badWitness s (a.subst σ) names ρ v w =
      badWitness s a names (fun i=>localPred s names ρ (σ i)) v w := by
  induction a generalizing σ names ρ v w with
  | nat | named=>rfl
  | var i=>
    change badWitness s (σ i) names ρ v w = (read (localPred s names ρ (σ i)) v).neg
    exact badWitnessLocal s _ (hσ i) _ _ _ _
  | arr A C ia ic=>
    simp only [NamedTy.general] at ha
    by_cases h : (NamedTy.arr A C).localType
    · have h' := (localSubstIff _ σ hσ).mpr h
      rw [badWitnessLocal _ _ h',badWitnessLocal _ _ h,local_subst s names ρ _ h σ]
    · have hb : localBool (.arr A C)=false := by
        cases he:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (h ((localBoolExact _).mp he))
      have hb' := localBoolSubst (.arr A C) σ hσ
      change localBool (.arr (A.subst σ) (C.subst σ))=localBool (.arr A C) at hb'
      simp only [NamedTy.subst,badWitness]
      rw [hb',hb]
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [local_subst s _ _ _ ha.1 σ]
      rw [ic ha.2 σ hσ]
      rw [shiftAssignmentsLocal s names ρ σ hσ 2,shiftAssignmentsLocal s names ρ σ hσ 3]
  | all C ic=>
    simp only [NamedTy.general] at ha
    simp only [NamedTy.subst,badWitness]
    rw [ic ha (NamedTy.liftSub σ) (liftLocalSub σ hσ)]
    rw [localLiftSub s _ _ _ σ hσ,shiftAssignmentsLocal s names ρ σ hσ 2]

/-- The exact witnessed-good formula substitution used by type opening. -/
theorem witnessedGoodSubst (s : RuntimeSymbols) (a : NamedTy) (ha : a.general)
    (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType)
    (names ρ : Nat→Formula) (k : NTerm) (w : Formula) :
    witnessedGood s (a.subst σ) names ρ k w =
      witnessedGood s a names (fun i=>localPred s names ρ (σ i)) k w := by
  simp only [witnessedGood]
  rw [badWitnessSubst s a ha σ hσ]
  congr 3
  funext i
  exact (shiftLocal s names ρ (σ i) (hσ i)).symm

#print axioms badWitnessSubst
#print axioms witnessedGoodSubst
end ParameterFreeReaders.Buchholz.ID.Candidates

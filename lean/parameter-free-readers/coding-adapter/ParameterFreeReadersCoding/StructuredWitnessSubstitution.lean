import ParameterFreeReadersCoding.StructuredWitness
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

theorem structuredBadSubst (s : RuntimeSymbols) (a : NamedTy) (ha : a.general)
    (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType)
    (names ρ : Nat→Formula) (v : NTerm) (w : WitnessData) :
    structuredBad s (a.subst σ) names ρ v w =
      structuredBad s a names (fun i=>localPred s names ρ (σ i)) v w := by
  induction a generalizing σ names ρ v w with
  | nat | named=>rfl
  | var i=>
    change structuredBad s (σ i) names ρ v w = (read (localPred s names ρ (σ i)) v).neg
    exact structuredBadLocal s _ (hσ i) _ _ _ _
  | arr A C ia ic=>
    simp only [NamedTy.general] at ha
    by_cases h : (NamedTy.arr A C).localType
    · have h' := (localSubstIff _ σ hσ).mpr h
      rw [structuredBadLocal _ _ h',structuredBadLocal _ _ h,local_subst s names ρ _ h σ]
    · have hb : localBool (.arr A C)=false := by
        cases he:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (h ((localBoolExact _).mp he))
      have hb' := localBoolSubst (.arr A C) σ hσ
      change localBool (.arr (A.subst σ) (C.subst σ))=localBool (.arr A C) at hb'
      cases w with
      | dummy=>simp [NamedTy.subst,structuredBad,hb',hb]
      | poly U K W=>simp [NamedTy.subst,structuredBad,hb',hb]
      | arr a k W=>
        simp only [NamedTy.subst,structuredBad,hb',hb,Bool.false_eq_true,↓reduceIte]
        rw [local_subst s _ _ _ ha.1 σ]
        rw [ic ha.2 σ hσ]
        rw [shiftAssignmentsLocal s names ρ σ hσ 2,shiftAssignmentsLocal s names ρ σ hσ 3]
  | all C ic=>
    simp only [NamedTy.general] at ha
    cases w with
    | dummy | arr _ _ _=>rfl
    | poly U K W=>
      simp only [NamedTy.subst,structuredBad]
      rw [ic ha (NamedTy.liftSub σ) (liftLocalSub σ hσ)]
      rw [localLiftSub s _ _ _ σ hσ,shiftAssignmentsLocal s names ρ σ hσ 2]

theorem structuredGoodSubst (s : RuntimeSymbols) (a : NamedTy) (ha : a.general)
    (σ : Nat→NamedTy) (hσ : ∀ i,(σ i).localType)
    (names ρ : Nat→Formula) (k : NTerm) (w : WitnessData) :
    structuredGood s (a.subst σ) names ρ k w =
      structuredGood s a names (fun i=>localPred s names ρ (σ i)) k w := by
  simp only [structuredGood]
  rw [structuredBadSubst s a ha σ hσ]
  congr 3
  funext i
  exact (shiftLocal s names ρ (σ i) (hσ i)).symm

#print axioms structuredBadSubst
#print axioms structuredGoodSubst
end ParameterFreeReaders.Buchholz.ID.Candidates

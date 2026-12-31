import ParameterFreeReadersCoding.AnalyticAliasTemplate
import ParameterFreeReaders.ParameterFreeAliases
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders

theorem localPredNamesRef (s : RuntimeSymbols) (names N ρ : Nat→Formula)
    (A : NamedTy) (ha : A.localType)
    (he : ∀ i∈A.references,names i=N i) :
    localPred s names ρ A=localPred s N ρ A := by
  induction A with
  | nat | var=>rfl
  | named n=>exact he n (by simp [NamedTy.references])
  | arr a b ia ib=>
    unfold localPred
    rw [ia ha.1 (fun i hi=>he i (List.mem_append_left _ hi)),ib ha.2 (fun i hi=>he i (List.mem_append_right _ hi))]
  | all=>exact False.elim ha

theorem badWitnessNamesRef (s : RuntimeSymbols) (A : NamedTy) (ha : A.general)
    (names N ρ : Nat→Formula) (v : NTerm) (W : Formula)
    (h : ∀ i∈A.references,names i=N i) :
    badWitness s A names ρ v W=badWitness s A N ρ v W := by
  induction A generalizing names N ρ v W with
  | nat | var=>rfl
  | named i=>simp only [badWitness,localPred]; rw [h i (by simp [NamedTy.references])]
  | arr A C ihA ihC=>
    by_cases hL:(NamedTy.arr A C).localType
    · rw [badWitnessLocal _ _ hL,badWitnessLocal _ _ hL,localPredNamesRef s names N ρ _ hL h]
    · have hB:localBool (.arr A C)=false := by
        cases he:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hL ((localBoolExact _).mp he))
      simp only [badWitness,hB,Bool.false_eq_true,↓reduceIte]
      have h' (m : Nat) : ∀ i∈(NamedTy.arr A C).references,shiftAssignments names m i=shiftAssignments N m i := by
        induction m with
        | zero=>exact h
        | succ m ih=>intro i hi; exact congrArg shiftPred (ih i hi)
      rw [localPredNamesRef s _ _ _ A ha.1 (fun i hi=>h' 2 i (List.mem_append_left _ hi)),
          ihC ha.2 _ _ _ _ _ (fun i hi=>h' 3 i (List.mem_append_right _ hi))]
  | all C ih=>
    simp only [badWitness]
    have h' : ∀ i∈C.references,shiftAssignments names 2 i=shiftAssignments N 2 i :=
      fun i hi=>congrArg (fun F=>shiftPred (shiftPred F)) (h i hi)
    rw [ih ha _ _ _ _ _ h']

#print axioms badWitnessNamesRef
end ParameterFreeReaders.Buchholz.ID.Candidates

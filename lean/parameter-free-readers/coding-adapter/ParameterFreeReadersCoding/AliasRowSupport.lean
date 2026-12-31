import ParameterFreeReadersCoding.AliasReferenceSupport
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders

/-- Exact arbitrary allowed row alphabet, independently of order indices. -/
def rowSupport (P : Nat→Prop) : Formula→Prop
  | .arith ..=>True
  | .row j ..=>P j
  | .conj A C | .disj A C=>rowSupport P A ∧ rowSupport P C
  | .all C | .ex C=>rowSupport P C

theorem rowSupportSubst (P : Nat→Prop) (F : Formula) (σ : Nat→NTerm) :
    rowSupport P (F.subst σ) ↔ rowSupport P F := by
  induction F generalizing σ <;> simp_all [Formula.subst,rowSupport]

theorem rowSupportNeg (P : Nat→Prop) (F : Formula) : rowSupport P F.neg ↔ rowSupport P F := by
  induction F <;> simp_all [Formula.neg,rowSupport]

theorem rowSupportInst (P : Nat→Prop) (F : Formula) (v : NTerm) (ρ : Nat→NTerm)
    (h : rowSupport P F) : rowSupport P (inst F v ρ) :=
  (rowSupportSubst _ _ _).mpr h

theorem rowSupportRead (P : Nat→Prop) (F : Formula) (v : NTerm)
    (h : rowSupport P F) : rowSupport P (read F v) :=
  rowSupportInst P F v _ h

theorem rowSupportShift (P : Nat→Prop) (F : Formula) (h : rowSupport P F) :
    rowSupport P (shiftPred F) :=
  (rowSupportSubst _ _ _).mpr h

theorem rowSupportShiftN (P : Nat→Prop) (F : Formula) (n : Nat) (h : rowSupport P F) :
    rowSupport P (shiftPredN F n) := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact rowSupportShift _ _ ih

theorem rowSupportAssignment (P : Nat→Prop) (ρ : Nat→Formula) (n : Nat)
    (h : ∀ k,rowSupport P (ρ k)) : ∀ k, rowSupport P (shiftAssignments ρ n k) := by
  induction n with
  | zero=>exact h
  | succ n ih=>intro k; exact rowSupportShift _ _ (ih k)

theorem rowSupportSlice (P : Nat→Prop) (W : Formula) (tag : NTerm) (h : rowSupport P W) :
    rowSupport P (slice W tag) := ⟨by trivial,rowSupportInst _ _ _ _ h⟩

theorem rowSupportLocal (s : RuntimeSymbols) (P : Nat→Prop) (hs : P s.stepRow)
    (names ρ : Nat→Formula) (A : NamedTy)
    (hn : ∀ k,rowSupport P (names k)) (hr : ∀ k,rowSupport P (ρ k)) :
    rowSupport P (localPred s names ρ A) := by
  induction A with
  | nat | all=>trivial
  | var k=>exact hr k
  | named k=>exact hn k
  | arr A C ihA ihC=>
    change True ∧ (rowSupport P (inst (localPred s names ρ A) (.var 0) (env 2)).neg ∧
      (rowSupport P (inst (good s (localPred s names ρ C)) (.var 0) (env 3)).neg ∧ (True ∧ (P s.stepRow))))
    refine ⟨trivial,(rowSupportNeg _ _).mpr (rowSupportInst _ _ _ _ ihA),?_,trivial,hs⟩
    apply (rowSupportNeg _ _).mpr
    apply rowSupportInst
    exact ⟨(rowSupportNeg _ _).mpr (rowSupportInst _ _ _ _ ihC),trivial,hs⟩

theorem rowSupportBadWitness (s : RuntimeSymbols) (P : Nat→Prop) (hs : P s.stepRow)
    (names ρ : Nat→Formula) (A : NamedTy) (ha : A.general) (v : NTerm) (W : Formula)
    (hn : ∀ k,rowSupport P (names k)) (hr : ∀ k,rowSupport P (ρ k)) (hw : rowSupport P W) :
    rowSupport P (badWitness s A names ρ v W) := by
  induction A generalizing names ρ v W with
  | nat | var | named=>exact (rowSupportNeg _ _).mpr (rowSupportRead _ _ _ (rowSupportLocal s P hs names ρ _ hn hr))
  | arr A C ihA ihC=>
    by_cases hL:(NamedTy.arr A C).localType
    · rw [badWitnessLocal _ _ hL]
      exact (rowSupportNeg _ _).mpr (rowSupportRead _ _ _ (rowSupportLocal s P hs names ρ _ hn hr))
    · have hB:localBool (.arr A C)=false := by
        cases he:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hL ((localBoolExact _).mp he))
      simp only [badWitness,hB,Bool.false_eq_true,↓reduceIte,rowSupport]
      refine ⟨trivial,?_,?_,?_,⟨?_,trivial,hs⟩,trivial,hs⟩
      · exact rowSupportRead _ _ _ (rowSupportSlice _ _ _ (rowSupportShiftN _ _ 2 hw))
      · exact rowSupportRead _ _ _ (rowSupportSlice _ _ _ (rowSupportShiftN _ _ 2 hw))
      · exact rowSupportRead _ _ _ (rowSupportLocal s P hs _ _ A (rowSupportAssignment _ _ 2 hn) (rowSupportAssignment _ _ 2 hr))
      · exact ihC (ha:=ha.2) _ _ _ _ (rowSupportAssignment _ _ 3 hn) (rowSupportAssignment _ _ 3 hr)
          (rowSupportSlice _ _ _ (rowSupportShift _ _ (rowSupportSlice _ _ _ (rowSupportShiftN _ _ 2 hw))))
  | all C ih=>
    simp only [badWitness,rowSupport]
    refine ⟨trivial,?_,⟨?_,trivial,hs⟩,trivial,hs⟩
    · exact rowSupportRead _ _ _ (rowSupportSlice _ _ _ (rowSupportShiftN _ _ 1 hw))
    · apply ih (ha:=ha) _ _ _ _ (rowSupportAssignment _ _ 2 hn) _ _
      · intro k; cases k with
        | zero=>exact rowSupportShift _ _ (rowSupportSlice _ _ _ (rowSupportShift _ _ hw))
        | succ k=>exact rowSupportAssignment _ _ 2 hr k
      · exact rowSupportSlice _ _ _ (rowSupportShift _ _ (rowSupportSlice _ _ _ (rowSupportShift _ _ hw)))


#print axioms rowSupportBadWitness
end ParameterFreeReaders.Buchholz.ID.Candidates

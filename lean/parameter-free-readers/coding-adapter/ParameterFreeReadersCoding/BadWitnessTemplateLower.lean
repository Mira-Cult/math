import ParameterFreeReadersCoding.BadWitnessTemplateNumeric
import ParameterFreeReadersCoding.OracleUnaryRoot
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
open _root_.ParameterFreeReaders.Buchholz.ID.ND (oracleLower)

theorem oracleLowerSubst (i j : Nat) (F : Formula) (σ : Nat→NTerm) :
    oracleLower i j (F.subst σ) ↔ oracleLower i j F := by
  induction F generalizing σ <;> simp_all [Formula.subst,oracleLower]

theorem oracleLowerNeg (i j : Nat) (F : Formula) : oracleLower i j F.neg ↔ oracleLower i j F := by
  induction F <;> simp_all [Formula.neg,oracleLower]

theorem oracleLowerOfLower (i j : Nat) (F : Formula) (h : F.lower i) : oracleLower i j F := by
  induction F with
  | arith=>trivial
  | row=>exact Or.inr h
  | conj A C ihA ihC | disj A C ihA ihC=>exact ⟨ihA h.1,ihC h.2⟩
  | all A ih | ex A ih=>exact ih h

theorem oracleLowerInst (i j : Nat) (F : Formula) (v : NTerm) (ρ : Nat→NTerm)
    (h : oracleLower i j F) : oracleLower i j (inst F v ρ) :=
  (oracleLowerSubst _ _ _ _).mpr h

theorem oracleLowerRead (i j : Nat) (F : Formula) (v : NTerm)
    (h : oracleLower i j F) : oracleLower i j (read F v) :=
  oracleLowerInst i j F v _ h

theorem oracleLowerShift (i j : Nat) (F : Formula) (h : oracleLower i j F) :
    oracleLower i j (shiftPred F) :=
  (oracleLowerSubst _ _ _ _).mpr h

theorem oracleLowerShiftN (i j : Nat) (F : Formula) (n : Nat) (h : oracleLower i j F) :
    oracleLower i j (shiftPredN F n) := by
  induction n with
  | zero=>exact h
  | succ n ih=>exact oracleLowerShift _ _ _ ih

theorem oracleLowerAssignment (i j : Nat) (ρ : Nat→Formula) (n : Nat)
    (h : ∀ k,oracleLower i j (ρ k)) : ∀ k, oracleLower i j (shiftAssignments ρ n k) := by
  induction n with
  | zero=>exact h
  | succ n ih=>intro k; exact oracleLowerShift _ _ _ (ih k)

theorem oracleLowerSlice (i j : Nat) (W : Formula) (tag : NTerm) (h : oracleLower i j W) :
    oracleLower i j (slice W tag) := ⟨by trivial,oracleLowerInst _ _ _ _ _ h⟩

theorem oracleLowerLocal (s : RuntimeSymbols) (i j : Nat) (hs : s.stepRow<i)
    (names ρ : Nat→Formula) (A : NamedTy)
    (hn : ∀ k,oracleLower i j (names k)) (hr : ∀ k,oracleLower i j (ρ k)) :
    oracleLower i j (localPred s names ρ A) := by
  induction A with
  | nat | all=>trivial
  | var k=>exact hr k
  | named k=>exact hn k
  | arr A C ihA ihC=>
    change True ∧ (oracleLower i j (inst (localPred s names ρ A) (.var 0) (env 2)).neg ∧
      (oracleLower i j (inst (good s (localPred s names ρ C)) (.var 0) (env 3)).neg ∧ (True ∧ (s.stepRow=j ∨ s.stepRow<i))))
    refine ⟨trivial,(oracleLowerNeg _ _ _).mpr (oracleLowerInst _ _ _ _ _ ihA),?_,trivial,Or.inr hs⟩
    apply (oracleLowerNeg _ _ _).mpr
    apply oracleLowerInst
    exact ⟨(oracleLowerNeg _ _ _).mpr (oracleLowerInst _ _ _ _ _ ihC),trivial,Or.inr hs⟩

theorem oracleLowerBadWitness (s : RuntimeSymbols) (i j : Nat) (hs : s.stepRow<i)
    (names ρ : Nat→Formula) (A : NamedTy) (ha : A.general) (v : NTerm) (W : Formula)
    (hn : ∀ k,oracleLower i j (names k)) (hr : ∀ k,oracleLower i j (ρ k)) (hw : oracleLower i j W) :
    oracleLower i j (badWitness s A names ρ v W) := by
  induction A generalizing names ρ v W with
  | nat | var | named=>exact (oracleLowerNeg _ _ _).mpr (oracleLowerRead _ _ _ _ (oracleLowerLocal s i j hs names ρ _ hn hr))
  | arr A C ihA ihC=>
    by_cases hL:(NamedTy.arr A C).localType
    · rw [badWitnessLocal _ _ hL]
      exact (oracleLowerNeg _ _ _).mpr (oracleLowerRead _ _ _ _ (oracleLowerLocal s i j hs names ρ _ hn hr))
    · have hB:localBool (.arr A C)=false := by
        cases he:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (hL ((localBoolExact _).mp he))
      simp only [badWitness,hB,Bool.false_eq_true,↓reduceIte,oracleLower]
      refine ⟨trivial,?_,?_,?_,⟨?_,trivial,Or.inr hs⟩,trivial,Or.inr hs⟩
      · exact oracleLowerRead _ _ _ _ (oracleLowerSlice _ _ _ _ (oracleLowerShiftN _ _ _ 2 hw))
      · exact oracleLowerRead _ _ _ _ (oracleLowerSlice _ _ _ _ (oracleLowerShiftN _ _ _ 2 hw))
      · exact oracleLowerRead _ _ _ _ (oracleLowerLocal s i j hs _ _ A (oracleLowerAssignment _ _ _ 2 hn) (oracleLowerAssignment _ _ _ 2 hr))
      · exact ihC (ha:=ha.2) _ _ _ _ (oracleLowerAssignment _ _ _ 3 hn) (oracleLowerAssignment _ _ _ 3 hr)
          (oracleLowerSlice _ _ _ _ (oracleLowerShift _ _ _ (oracleLowerSlice _ _ _ _ (oracleLowerShiftN _ _ _ 2 hw))))
  | all C ih=>
    simp only [badWitness,oracleLower]
    refine ⟨trivial,?_,⟨?_,trivial,Or.inr hs⟩,trivial,Or.inr hs⟩
    · exact oracleLowerRead _ _ _ _ (oracleLowerSlice _ _ _ _ (oracleLowerShiftN _ _ _ 1 hw))
    · apply ih (ha:=ha) _ _ _ _ (oracleLowerAssignment _ _ _ 2 hn) _ _
      · intro k; cases k with
        | zero=>exact oracleLowerShift _ _ _ (oracleLowerSlice _ _ _ _ (oracleLowerShift _ _ _ hw))
        | succ k=>exact oracleLowerAssignment _ _ _ 2 hr k
      · exact oracleLowerSlice _ _ _ _ (oracleLowerShift _ _ _ (oracleLowerSlice _ _ _ _ (oracleLowerShift _ _ _ hw)))

#print axioms oracleLowerBadWitness
end ParameterFreeReaders.Buchholz.ID.Candidates

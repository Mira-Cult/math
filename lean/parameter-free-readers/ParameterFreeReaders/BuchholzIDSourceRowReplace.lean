import ParameterFreeReaders.BuchholzIDSourceRowInterpretation
import ParameterFreeReaders.BuchholzIDDirectLeastNumeric
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID

/-- Capture-safe replacement commutes with instantiation even if the
replacement carries ambient parameters. -/
theorem Formula.replaceAtGeneral (A F : Formula) (i : Nat) (t : NTerm) :
    (A.replace i F.shiftParams).at t=(A.at t).replace i F := by
  simp only [Formula.at,Formula.replaceSubst]
  rw [ND.shiftedAt]

theorem Formula.replaceNeg (A F : Formula) (i : Nat) :
    A.neg.replace i F=(A.replace i F).neg := by
  induction A generalizing F with
  | arith => rfl
  | row j t b =>
    by_cases h : j=i
    · cases b <;> simp [Formula.replace,Formula.neg,h,Formula.neg_neg]
    · cases b <;> simp [Formula.replace,Formula.neg,h,Formula.neg_neg]
  | conj a b ia ib | disj a b ia ib => simp [Formula.replace,Formula.neg,ia,ib]
  | all a ia | ex a ia => simp [Formula.replace,Formula.neg,ia]

/-- Commutation of source replacement with destination replacement
when the interpreted distinguished row is exactly the destination
row and every other row image is fixed by that replacement. This
also covers many-to-fewer row renamings. -/
theorem Formula.mapRowsReplace (φ : Nat→Formula) (hφ : ∀ i,∀ n∈(φ i).free,n=0)
    (i j : Nat) (hi : φ i=.row j (.var 0) true)
    (ho : ∀ i'≠i,∀ G,(φ i').replace j G=φ i')
    (A F : Formula) :
    (A.replace i F).mapRows φ=(A.mapRows φ).replace j (F.mapRows φ) := by
  induction A generalizing F with
  | arith => rfl
  | row k t b =>
    by_cases he : k=i
    · subst k
      cases b
      · simp only [Formula.replace,↓reduceIte,Bool.false_eq_true,Formula.mapRowsNeg,Formula.mapRows,hi]
        change ((F.at t).mapRows φ).neg=(Formula.row j t false).replace j (F.mapRows φ)
        simp only [Formula.replace,↓reduceIte,Bool.false_eq_true,←Formula.mapRowsAt φ hφ]
      · simp only [Formula.replace,↓reduceIte,Formula.mapRows,hi]
        change (F.at t).mapRows φ=(Formula.row j t true).replace j (F.mapRows φ)
        simp only [Formula.replace,↓reduceIte,Bool.false_eq_true,←Formula.mapRowsAt φ hφ]
    · cases b with
      | true =>
        simp only [Formula.replace,he,↓reduceIte,Formula.mapRows]
        rw [←Formula.replaceAtGeneral,ho k he]
      | false =>
        simp only [Formula.replace,he,↓reduceIte,Formula.mapRows,Formula.replaceNeg]
        rw [←Formula.replaceAtGeneral,ho k he]
  | conj a b ia ib | disj a b ia ib => simp [Formula.replace,Formula.mapRows,ia,ib]
  | all a ia | ex a ia =>
    simp only [Formula.replace,Formula.mapRows,ia]
    rw [←Formula.mapRowsRename φ hφ]

theorem Formula.mapRowsClosureFailure (φ : Nat→Formula) (hφ : ∀ i,∀ n∈(φ i).free,n=0)
    (B C : Bank) (i j : Nat) (hi : φ i=.row j (.var 0) true)
    (ho : ∀ i'≠i,∀ G,(φ i').replace j G=φ i')
    (hOp : (B.operator i).mapRows φ=C.operator j) (F : Formula) :
    (B.closureFailure i F).mapRows φ=C.closureFailure j (F.mapRows φ) := by
  simp only [Bank.closureFailure,Formula.mapRows,Formula.mapRowsReplace φ hφ i j hi ho,hOp,Formula.mapRowsNeg,
    Formula.shiftParams,←Formula.mapRowsRename φ hφ]

#print axioms Formula.mapRowsClosureFailure
end ParameterFreeReaders.Buchholz.ID

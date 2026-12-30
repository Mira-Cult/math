import OriginalSeedRecoder.Transport.ReviewRowPlan

/-! Local checker inversions, tags 10 through 19. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

/-- `negL` -/
theorem rule10 (c d p q u : M) :
    infer c (nodeN (lit 10) d p q) = S u ↔
    let x := infer c p
    x ≠ Z ∧ R x ≠ Z ∧ pairN (consN (pairN (lit 3) (head (R x))) (L x)) (tail (R x)) = u := by
  review_row c d p q [Q.negL]

/-- `negR` -/
theorem rule11 (c d p q u : M) :
    infer c (nodeN (lit 11) d p q) = S u ↔
    let x := infer c p
    x ≠ Z ∧ L x ≠ Z ∧ pairN (tail (L x)) (consN (pairN (lit 3) (head (L x))) (R x)) = u := by
  review_row c d p q [Q.negR]

/-- `impL` -/
theorem rule12 (c d p q u : M) :
    infer c (nodeN (lit 12) d p q) = S u ↔
    let x := infer c p
    let y := infer c q
    x ≠ Z ∧ y ≠ Z ∧ R x ≠ Z ∧ L y ≠ Z ∧ L x = tail (L y) ∧ tail (R x) = R y ∧
    pairN (consN (bin 4 (head (R x)) (head (L y))) (tail (L y))) (tail (R x)) = u := by
  review_row c d p q [Q.impL]

/-- `impR` -/
theorem rule13 (c d p q u : M) :
    infer c (nodeN (lit 13) d p q) = S u ↔
    let x := infer c p
    x ≠ Z ∧ R x ≠ Z ∧ L x ≠ Z ∧
    pairN (tail (L x)) (consN (bin 4 (head (L x)) (head (R x))) (tail (R x))) = u := by
  review_row c d p q [Q.impR]

/-- `andL1` -/
theorem rule14 (c d p q u : M) :
    infer c (nodeN (lit 14) d p q) = S u ↔
    let x := infer c p
    wfM c d ≠ Z ∧ x ≠ Z ∧ L x ≠ Z ∧
    pairN (consN (bin 5 (head (L x)) d) (tail (L x))) (R x) = u := by
  review_row c d p q [Q.andL1]

/-- `andL2` -/
theorem rule15 (c d p q u : M) :
    infer c (nodeN (lit 15) d p q) = S u ↔
    let x := infer c p
    wfM c d ≠ Z ∧ x ≠ Z ∧ L x ≠ Z ∧
    pairN (consN (bin 5 d (head (L x))) (tail (L x))) (R x) = u := by
  review_row c d p q [Q.andL2]

/-- `andR` -/
theorem rule16 (c d p q u : M) :
    infer c (nodeN (lit 16) d p q) = S u ↔
    let x := infer c p
    let y := infer c q
    x ≠ Z ∧ y ≠ Z ∧ R x ≠ Z ∧ R y ≠ Z ∧ L x = L y ∧ tail (R x) = tail (R y) ∧
    pairN (L x) (consN (bin 5 (head (R x)) (head (R y))) (tail (R x))) = u := by
  review_row c d p q [Q.andR]

/-- `orL` -/
theorem rule17 (c d p q u : M) :
    infer c (nodeN (lit 17) d p q) = S u ↔
    let x := infer c p
    let y := infer c q
    x ≠ Z ∧ y ≠ Z ∧ L x ≠ Z ∧ L y ≠ Z ∧ tail (L x) = tail (L y) ∧ R x = R y ∧
    pairN (consN (bin 6 (head (L x)) (head (L y))) (tail (L x))) (R x) = u := by
  review_row c d p q [Q.orL]

/-- `orR1` -/
theorem rule18 (c d p q u : M) :
    infer c (nodeN (lit 18) d p q) = S u ↔
    let x := infer c p
    wfM c d ≠ Z ∧ x ≠ Z ∧ R x ≠ Z ∧
    pairN (L x) (consN (bin 6 (head (R x)) d) (tail (R x))) = u := by
  review_row c d p q [Q.orR1]

/-- `orR2` -/
theorem rule19 (c d p q u : M) :
    infer c (nodeN (lit 19) d p q) = S u ↔
    let x := infer c p
    wfM c d ≠ Z ∧ x ≠ Z ∧ R x ≠ Z ∧
    pairN (L x) (consN (bin 6 d (head (R x))) (tail (R x))) = u := by
  review_row c d p q [Q.orR2]

#print axioms rule19
end Aperture.PRA.Finite.Checker

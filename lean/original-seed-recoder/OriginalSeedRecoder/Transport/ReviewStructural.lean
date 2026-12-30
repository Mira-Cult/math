import OriginalSeedRecoder.Transport.ReviewRowPlan

/-! Local checker inversions, tags 1 through 9. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

/-- `init` -/
theorem rule1 (c d p q u : M) :
    infer c (nodeN (lit 1) d p q) = S u ↔
    wfM c d ≠ Z ∧ pairN (consN d Z) (consN d Z) = u := by
  review_row c d p q [Q.init]

/-- `bottom` -/
theorem rule2 (c d p q u : M) :
    infer c (nodeN (lit 2) d p q) = S u ↔
    pairN (consN Z Z) Z = u := by
  review_row c d p q [Q.bottom]

/-- `wkL` -/
theorem rule3 (c d p q u : M) :
    infer c (nodeN (lit 3) d p q) = S u ↔
    let x := infer c p
    wfM c d ≠ Z ∧ x ≠ Z ∧ pairN (consN d (L x)) (R x) = u := by
  review_row c d p q [Q.wkL]

/-- `wkR` -/
theorem rule4 (c d p q u : M) :
    infer c (nodeN (lit 4) d p q) = S u ↔
    let x := infer c p
    wfM c d ≠ Z ∧ x ≠ Z ∧ pairN (L x) (consN d (R x)) = u := by
  review_row c d p q [Q.wkR]

/-- `ctrL` -/
theorem rule5 (c d p q u : M) :
    infer c (nodeN (lit 5) d p q) = S u ↔
    let x := infer c p
    let a := L x
    x ≠ Z ∧ a ≠ Z ∧ tail a ≠ Z ∧ head a = head (tail a) ∧ pairN (tail a) (R x) = u := by
  review_row c d p q [Q.ctrL]

/-- `ctrR` -/
theorem rule6 (c d p q u : M) :
    infer c (nodeN (lit 6) d p q) = S u ↔
    let x := infer c p
    let a := R x
    x ≠ Z ∧ a ≠ Z ∧ tail a ≠ Z ∧ head a = head (tail a) ∧ pairN (L x) (tail a) = u := by
  review_row c d p q [Q.ctrR]

/-- `swapL` -/
theorem rule7 (c d p q u : M) :
    infer c (nodeN (lit 7) d p q) = S u ↔
    let x := infer c p
    let a := L x
    x ≠ Z ∧ a ≠ Z ∧ d ≤ₚ count (tail a) ∧ pairN (insertM d (head a) (tail a)) (R x) = u := by
  review_row c d p q [Q.swapL,Q.placeAt,Exec.lessE,Q.insert,show (lit 0:M) = Z from rfl,placeOK]

/-- `swapR` -/
theorem rule8 (c d p q u : M) :
    infer c (nodeN (lit 8) d p q) = S u ↔
    let x := infer c p
    let a := R x
    x ≠ Z ∧ a ≠ Z ∧ d ≤ₚ count (tail a) ∧ pairN (L x) (insertM d (head a) (tail a)) = u := by
  review_row c d p q [Q.swapR,Q.placeAt,Exec.lessE,Q.insert,show (lit 0:M) = Z from rfl,placeOK]

/-- `cut` -/
theorem rule9 (c d p q u : M) :
    infer c (nodeN (lit 9) d p q) = S u ↔
    let x := infer c p
    let y := infer c q
    wfM c d ≠ Z ∧ x ≠ Z ∧ y ≠ Z ∧ R x ≠ Z ∧ L y ≠ Z ∧
    head (R x) = d ∧ head (L y) = d ∧ L x = tail (L y) ∧ tail (R x) = R y ∧
    pairN (tail (L y)) (tail (R x)) = u := by
  review_row c d p q [Q.cut]

#print axioms rule9
end Aperture.PRA.Finite.Checker

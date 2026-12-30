import OriginalSeedRecoder.Transport.ReviewRowPlan

/-! Local checker inversions, tags 20 through 23. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

/-- `allL` -/
theorem rule20 (c d p q u : M) :
    infer c (nodeN (lit 20) d p q) = S u ↔
    let s := F d
    let a := F (G d)
    let w := G (G d)
    let x := infer c p
    ((s <ₚ F c ∧ wfM (pushM c s) a ≠ Z) ∧ hasM c s w ≠ Z) ∧
    x ≠ Z ∧ L x ≠ Z ∧ head (L x) = substM s Z w a ∧
    pairN (consN (bin 7 s a) (tail (L x))) (R x) = u := by
  review_row c d p q [Q.allL,Q.witnesses,andNZ,atNZ]

/-- `allR` -/
theorem rule21 (c d p q u : M) :
    infer c (nodeN (lit 21) d p q) = S u ↔
    let s := F d
    let a := F (G d)
    let r := G (G d)
    ((s <ₚ F c ∧ wfM (pushM c s) a ≠ Z) ∧ (clear c (F r) ≠ Z ∧ clear c (G r) ≠ Z)) ∧
    infer (pushM c s) p = output (move s (F r)) (consN a (move s (G r))) ∧
    pairN (F r) (consN (bin 7 s a) (G r)) = u := by
  review_row c d p q [Q.allR,Q.eigen,Q.wfSeq,Q.liftSeq,andNZ,atNZ]

/-- `exR` -/
theorem rule22 (c d p q u : M) :
    infer c (nodeN (lit 22) d p q) = S u ↔
    let s := F d
    let a := F (G d)
    let w := G (G d)
    let x := infer c p
    ((s <ₚ F c ∧ wfM (pushM c s) a ≠ Z) ∧ hasM c s w ≠ Z) ∧
    x ≠ Z ∧ R x ≠ Z ∧ head (R x) = substM s Z w a ∧
    pairN (L x) (consN (bin 8 s a) (tail (R x))) = u := by
  review_row c d p q [Q.exR,Q.witnesses,andNZ,atNZ]

/-- `exL` -/
theorem rule23 (c d p q u : M) :
    infer c (nodeN (lit 23) d p q) = S u ↔
    let s := F d
    let a := F (G d)
    let r := G (G d)
    ((s <ₚ F c ∧ wfM (pushM c s) a ≠ Z) ∧ (clear c (F r) ≠ Z ∧ clear c (G r) ≠ Z)) ∧
    infer (pushM c s) p = output (consN a (move s (F r))) (move s (G r)) ∧
    pairN (consN (bin 8 s a) (F r)) (G r) = u := by
  review_row c d p q [Q.exL,Q.eigen,Q.wfSeq,Q.liftSeq,andNZ,atNZ]

#print axioms rule23
end Aperture.PRA.Finite.Checker

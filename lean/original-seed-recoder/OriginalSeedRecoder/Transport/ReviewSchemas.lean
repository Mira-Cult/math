import OriginalSeedRecoder.Transport.ReviewAxioms
import OriginalSeedRecoder.Transport.ReviewRowPlan

/-! Local checker inversions, tags 24 through 29. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk

def bic (a b : M) := bin 5 (bin 4 a b) (bin 4 b a)
def membership (s i : M) := bin 2 s (pairN (pairN s Z) (pairN (S s) i))
def equality (s x y : M) := bin 1 s (pairN x y)
def comprehension (s a : M) :=
  bin 8 (S s) (bin 7 s (bic (membership s Z) (liftM (S s) Z a)))
def extension (s : M) :=
  let t := S s
  bin 7 t (bin 7 t (bin 4
    (bin 7 s (bic (membership s O) (membership s Z)))
    (equality t (pairN t O) (pairN t Z))))
def inductionFm (a : M) :=
  let base := substM Z Z (lit (term (.num .zero))) a
  let step := substM Z Z (lit (term (.num (.succ (.var 0))))) (liftM Z O a)
  bin 4 base (bin 4 (bin 7 Z (bin 4 a step)) (bin 7 Z a))

/-- `comp` -/
theorem rule24 (c d p q u : M) :
    infer c (nodeN (lit 24) d p q) = S u ↔
    let s := F d
    let a := G d
    (S s <ₚ F c ∧ wfM (pushM c s) a ≠ Z) ∧
    pairN Z (consN (comprehension s a) Z) = u := by
  review_row c d p q [Q.comp,andNZ,atNZ,Q.onlySuc,Q.compFm,Q.iffFm,Q.mem,Q.var0]

/-- `ext` -/
theorem rule25 (c d p q u : M) :
    infer c (nodeN (lit 25) d p q) = S u ↔
    S d <ₚ F c ∧ pairN Z (consN (extension d) Z) = u := by
  review_row c d p q [Q.ext,atNZ,Q.onlySuc,Q.extFm,Q.iffFm,Q.mem,Q.var0,Q.equal]

/-- `ind` -/
theorem rule26 (c d p q u : M) :
    infer c (nodeN (lit 26) d p q) = S u ↔
    (Z <ₚ F c ∧ wfM (pushM c Z) d ≠ Z) ∧ pairN Z (consN (inductionFm d) Z) = u := by
  review_row c d p q [Q.ind,andNZ,atNZ,Q.onlySuc,Q.indFm]

/-- `eqRefl` -/
theorem rule27 (c d p q u : M) :
    infer c (nodeN (lit 27) d p q) = S u ↔
    let s := F d
    let x := G d
    (s <ₚ F c ∧ hasM c s x ≠ Z) ∧ pairN Z (consN (equality s x x) Z) = u := by
  review_row c d p q [Q.eqRefl,andNZ,atNZ,Q.onlySuc,Q.equal]

/-- `eqSubst` -/
theorem rule28 (c d p q u : M) :
    infer c (nodeN (lit 28) d p q) = S u ↔
    let s := F d
    let x := F (G d)
    let y := F (G (G d))
    let a := G (G (G d))
    (((s <ₚ F c ∧ hasM c s x ≠ Z) ∧ hasM c s y ≠ Z) ∧ wfM (pushM c s) a ≠ Z) ∧
    pairN (consN (equality s x y) (consN (substM s Z x a) Z)) (consN (substM s Z y a) Z) = u := by
  review_row c d p q [Q.eqSubst,andNZ,atNZ,Q.equal]

/-- `pa` -/
theorem rule29 (c d p q u : M) :
    infer c (nodeN (lit 29) d p q) = S u ↔
    Z <ₚ F c ∧ pairN Z (consN (choiceA d) Z) = u := by
  review_row c d p q [Q.pa,atNZ,Q.onlySuc,selE]

#print axioms rule29
end Aperture.PRA.Finite.Checker

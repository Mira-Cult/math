import OriginalSeedRecoder.Transport.PortStatements
import OriginalSeedRecoder.Transport.ReviewTruth

/-! Use the ordinary numerical proof of 0=1 directly. Its conversion to the empty sequent happens beneath the PR chain, never in an extra hypothesis. The finite grade is unchanged. -/
namespace Aperture.PRA.Finite.Expr.Native
open Bridge Code Graded Graded.PrimitiveDescent DescentReview Object
open Aperture.PRA.Finite.Checker.Adapter
open Aperture.Levels.Widths (bare)
open Joint (yes readYes)
variable {M : Type} [Ops M] [Model M]

open DescentReview.Native (falseSeq minLocal minWide)

theorem closeFromStock (x : M) (h : at1 (Q.uniformFor falseSeq) x = O) :
    at1 Q.uniform (at1 DescentReview.Raw.close x) = O := by
  obtain ⟨r,b⟩ := (check01 x).mp h
  rw [Checker.uniform,closeAt,fstPair,sndPair]
  exact ⟨filledShape r,closeInfer (zoWf _) (ozWf _) (turnOK _) (denyOK _) b⟩

theorem pair01By (h : Derives Object.plain [] matrix) :
    Derives Object.plain [] (bothMatrix (Q.uniformFor falseSeq) first
      DescentReview.Raw.local01 DescentReview.Raw.wide01) := by
  apply complete
  intro T o m a ν u
  rw [readBoth]
  intro e
  have y := readPacked h _ (ν 1) (closeFromStock (ν 0) e)
  rw [show F (at1 DescentReview.Raw.close (ν 0)) = F (ν 0) by rw [closeAt,fstPair]] at y
  simp only [PairStep,localChain,wideChain,DescentReview.Raw.local01,DescentReview.Raw.wide01,
    DescentReview.Raw.run01,composed,viaAt] at y ⊢
  exact y

def z2Goal := bareMatrix 0 Q.fixed z2Chain
def omegaGoal := bothMatrix Q.omega Scan.grade minLocal minWide
def z2Goal01 := bareMatrix 0 (Q.fixedFor falseSeq) DescentReview.Raw.z2Chain01
def omegaGoal01 :=
  bothMatrix (Q.omegaFor falseSeq) Scan.grade DescentReview.Raw.least01 DescentReview.Raw.union01

theorem z2By (h : Derives Object.plain [] matrix) : Derives Object.plain [] z2Goal :=
  bareOfPair (reindexVia (b:=Walk.buildCode) ⟨[],[]⟩ (pairedBy h) (constant 0)) 0
    (fun _ => constE ..)

theorem omegaBy (h : Derives Object.plain [] matrix) : Derives Object.plain [] omegaGoal :=
  reindex ⟨[],[]⟩ (pairedBy h) Scan.grade

theorem z2By01 (h : Derives Object.plain [] matrix) : Derives Object.plain [] z2Goal01 :=
  fixedBy falseSeq (pair01By h) 0

theorem omegaBy01 (h : Derives Object.plain [] matrix) : Derives Object.plain [] omegaGoal01 :=
  reindexVia (b:=DescentReview.Raw.run01) falseSeq (pair01By h) Scan.grade

/-- Here g is the number of levels above Z₂. Unlike the original
    fixed-g matrix, no pair or external grade equality is supplied. -/
def levelGoal (g : Nat) :=
  bareMatrix g (Q.accepts (constant g) Walk.arg ⟨[],[]⟩)
    (Encoded.compose localChain (entryAt (constant g)))

def levelGoal01 (g : Nat) :=
  bareMatrix g (Q.accepts (constant g) Walk.arg falseSeq)
    (Encoded.compose DescentReview.Raw.local01 (entryAt (constant g)))

theorem levelBy (h : Derives Object.plain [] matrix) (g : Nat) :
    Derives Object.plain [] (levelGoal g) := fixedBy ⟨[],[]⟩ (pairedBy h) g

theorem levelBy01 (h : Derives Object.plain [] matrix) (g : Nat) :
    Derives Object.plain [] (levelGoal01 g) := fixedBy falseSeq (pair01By h) g

/-- One compiler theorem discharges all six endpoint forms at once. -/
theorem unpaired {raw : PR 1} (h : Plain.Builds raw) :
    Derives Object.plain [] z2Goal ∧ Derives Object.plain [] z2Goal01 ∧
    (∀ g, Derives Object.plain [] (levelGoal g)) ∧
    (∀ g, Derives Object.plain [] (levelGoal01 g)) ∧
    Derives Object.plain [] omegaGoal ∧ Derives Object.plain [] omegaGoal01 := by
  have a := uniform h
  exact ⟨z2By a,z2By01 a,levelBy a,levelBy01 a,omegaBy a,omegaBy01 a⟩

#print axioms unpaired
#print axioms closeFromStock
#print axioms z2By
#print axioms omegaBy
#print axioms z2By01
#print axioms omegaBy01
end Aperture.PRA.Finite.Expr.Native

import OriginalSeedRecoder.Transport.NativeEmbedding
import OriginalSeedRecoder.Transport.SourceConclusion

/-!
Plain PRA proves strict descent, legality, prefix preservation, and
reverse order embedding under the numerical checker alone. The free
term variable of the proof is the proof code itself. The finite grade
in the union case is computed by the same fixed PR description on the
original proof and needs no hypothesis.
-/
namespace Aperture.PRA.Finite.Expr.Native
open Object

theorem checked : Results :=
  resultsBy (Plain.buildsBy Plain.Finish.lawsChecked)

theorem z2 : Descent z2Goal z2Valid z2Embedding := checked.1
theorem z2_01 : Descent z2Goal01 z2Valid01 z2Embedding01 := checked.2.1
theorem atGrade (g : Nat) :
    Descent (levelGoal g) (levelValid g) (levelEmbedding g) := checked.2.2.1 g
theorem atGrade01 (g : Nat) :
    Descent (levelGoal01 g) (levelValid01 g) (levelEmbedding01 g) := checked.2.2.2.1 g
theorem omega : Descent omegaGoal omegaValid omegaEmbedding := checked.2.2.2.2.1
theorem omega_01 :
    Descent omegaGoal01 omegaValid01 omegaEmbedding01 := checked.2.2.2.2.2

theorem checkedMatrix : Derives Object.plain [] matrix :=
  uniform (Plain.buildsBy Plain.Finish.lawsChecked)

theorem checkedFixed (g : Nat) : Derives Object.plain [] (staticMatrix g) :=
  fixed (Plain.buildsBy Plain.Finish.lawsChecked) g

theorem checkedLegal : Derives Object.plain [] legalMatrix :=
  legal (Plain.buildsBy Plain.Finish.lawsChecked)

theorem checkedLegalFixed (g : Nat) : Derives Object.plain [] (legalGrade g) :=
  legalFixed (Plain.buildsBy Plain.Finish.lawsChecked) g

/-! Unfolded step conclusions, so the source and target are visible
    without reading a bundle or reducing any certificate term. -/
open Bridge Code Graded Graded.PrimitiveDescent DescentReview
open Aperture.PRA.Finite.Checker.Adapter (entryAt)
open DescentReview.Native (falseSeq minLocal minWide)

theorem z2Contradiction :
    Derives Object.plain [] (bareMatrix 0 (Q.fixedFor falseSeq) DescentReview.Raw.z2Chain01) :=
  z2_01.next

theorem z2Empty : Derives Object.plain [] (bareMatrix 0 Q.fixed z2Chain) := z2.next

theorem levelContradiction (g : Nat) : Derives Object.plain []
    (bareMatrix g (Q.accepts (constant g) Walk.arg falseSeq)
      (Encoded.compose DescentReview.Raw.local01 (entryAt (constant g)))) :=
  (atGrade01 g).next

theorem levelEmpty (g : Nat) : Derives Object.plain []
    (bareMatrix g (Q.accepts (constant g) Walk.arg ⟨[],[]⟩)
      (Encoded.compose localChain (entryAt (constant g)))) :=
  (atGrade g).next

theorem omegaContradiction :
    Derives Object.plain [] (bothMatrix (Q.omegaFor falseSeq) Scan.grade
      DescentReview.Raw.least01 DescentReview.Raw.union01) := omega_01.next

theorem omegaEmpty : Derives Object.plain [] (bothMatrix Q.omega Scan.grade minLocal minWide) :=
  omega.next

#print axioms z2Contradiction
#print axioms z2Empty
#print axioms levelContradiction
#print axioms levelEmpty
#print axioms omegaContradiction
#print axioms omegaEmpty
#print axioms checked
#print axioms z2
#print axioms z2_01
#print axioms atGrade
#print axioms atGrade01
#print axioms omega
#print axioms omega_01
#print axioms checkedMatrix
#print axioms checkedFixed
#print axioms checkedLegal
#print axioms checkedLegalFixed
end Aperture.PRA.Finite.Expr.Native

import NativeComplete
import NativeAudit
import PRDescentRank
import OmegaAdmittedRank
import OmegaHotelIndex
import OmegaHotelAudit
import StockTheory
import StockSetPath

/-! Toplevel theorems in the primary stack. They are all imported from
their owners except for the tiny typed reading below. No assumptions
about a source proof, transition, or well-order are suppressed. -/
open Aperture
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open Aperture.PRA.Object
open DescentReview

/-
Release scope: the roots below are Lean theorems about an object-language
PRA derivation, as indicated by `Derives plain []`. Their coded antecedent
recognizes an actual literal contradiction proof (empty antecedent, 0 = S 0).
The primitive-recursive program takes stage first, then proof code.
`rawUnion` extracts a finite grade from the proof code. None of these
declarations asserts well-foundedness inside PRA, a BM4 transfer, or a
Gentzen cut elimination algorithm.
-/
namespace Aperture.Umbrella
open PRA.Finite.Expr.Native

/-- Ordinary unpaired code of a second-order contradiction. The
antecedent is the evaluator of the stock proof alone. -/
theorem rawZ2 :
    Derives plain [] (bareMatrix 0 (Q.fixedFor DescentReview.Native.falseSeq)
      DescentReview.Raw.z2Chain01) := z2Contradiction

/-- Each fixed grade is checked with its own native comparator. -/
theorem rawFinite (g : Nat) :
    Derives plain [] (bareMatrix g
      (Q.accepts (constant g) Walk.arg DescentReview.Native.falseSeq)
      (Encoded.compose DescentReview.Raw.local01 (PRA.Finite.Checker.Adapter.entryAt (constant g)))) :=
  levelContradiction g

/-- Static union: select a finite grade from the input derivation. -/
theorem rawUnion :
    Derives plain [] (bothMatrix (Q.omegaFor DescentReview.Native.falseSeq) Scan.grade
      DescentReview.Raw.least01 DescentReview.Raw.union01) := omegaContradiction
end Aperture.Umbrella

#print axioms Aperture.Umbrella.rawZ2
#print axioms Aperture.Umbrella.rawFinite
#print axioms Aperture.Umbrella.rawUnion
#print axioms Aperture.PRA.Finite.Expr.Native.z2Empty
#print axioms Aperture.PRA.Finite.Expr.Native.levelEmpty
#print axioms Aperture.PRA.Finite.Expr.Native.omegaEmpty
#print axioms Aperture.PRA.Finite.Expr.Native.z2_01
#print axioms Aperture.PRA.Finite.Expr.Native.atGrade01
#print axioms Aperture.PRA.Finite.Expr.Native.omega_01
#print axioms Aperture.PRA.Finite.Expr.Plain.Finish.startsChecked
#print axioms Aperture.PRA.Finite.Expr.Plain.Finish.uniformChecked
#print axioms Aperture.PRA.Finite.Expr.Plain.Finish.atGradeChecked
#print axioms Aperture.Levels.Widths.fixedExact
#print axioms Aperture.Levels.Widths.limitExact
#print axioms Aperture.Graded.PrimitiveDescent.Admitted.fixedExact
#print axioms Aperture.Graded.PrimitiveDescent.Admitted.limitExact
#print axioms Aperture.Graded.PrimitiveDescent.Admitted.simultaneous
#print axioms Aperture.PRA.Hotel.allGrades
#print axioms Aperture.PRA.Hotel.embeddings
#print axioms Aperture.PRA.Hotel.omegaContradictionIndex
#print axioms Aperture.PRA.Hotel.wordProof
#print axioms Aperture.PRA.Hotel.fixedWordProof
#print axioms Aperture.PRA.Hotel.sliceProof
#print axioms Z3Source.Standard.equivalent
#print axioms Z3Source.Standard.equivalentConjunctive
#print axioms Aperture.PRA.Finite.Checker.SetInduction.adapter
#print axioms Aperture.PRA.Finite.Checker.SetInduction.fixedBundle
#print axioms Aperture.PRA.Finite.Checker.SetInduction.unionBundle

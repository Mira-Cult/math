import FiniteOrderCollapsingArithmetic.ClockNativeChecker

open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.PRA.Rows Aperture.PRA.Object
open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.PrimitiveDescent.Encoded
open FiniteTrace.ClockNative.Coding
open FiniteTrace.ClockNative.Raw.Source
open FiniteTrace.ClockNative.Raw.Checker
open Aperture.PRA.Finite.Expr.Native
open Aperture.PRA.Finite.Checker.Adapter
open DescentReview.Native (falseSeq)

namespace FiniteTrace.ClockNative.Raw.Source
variable {M : Type} [Ops M] [Model M]

theorem sourceDecodedAt (launch : PR 1) (p n : M) :
    at1 decodeSeat (at2 (sourceCollapsePR launch) p n) =
      seat (F (G (at1 launch p))) (F (at1 launch p))
        (History.word reverseDigits (at1 launch p) n) := by
  rw [sourceCollapseAt,allAt,decode_marker]

theorem sourceDecodedLength (launch : PR 1) (p n : M) :
    Rows.width (tail (G (at1 decodeSeat (at2 (sourceCollapsePR launch) p n)))) = n := by
  rw [sourceDecodedAt]
  unfold seat
  rw [sndPair,tailCons,oldWidth]

theorem sourceDecodedFields (launch : PR 1) (p n : M) :
    F (at1 decodeSeat (at2 (sourceCollapsePR launch) p n)) = F (G (at1 launch p)) ∧
      head (G (at1 decodeSeat (at2 (sourceCollapsePR launch) p n))) = F (at1 launch p) := by
  rw [sourceDecodedAt]
  unfold seat
  rw [fstPair,sndPair,headCons]
  exact ⟨rfl,rfl⟩

theorem fixedGrade (g : Nat) (p n : M) (ok : at1 (checker (constant g)) p=O) :
    F (at1 decodeSeat (at2 (sourceCollapsePR (launch (constant g))) p n)) = lit g := by
  let k : PR 1 := constant g
  let f := Encoded.compose DescentReview.Raw.local01 (entryAt k)
  let w := Encoded.compose DescentReview.Raw.wide01 (entryAt k)
  let ν := extend p (extend n (extend Z (fun _ => Z)))
  have path : PathAt (at1 k p) f w p n Z :=
    (readBothPath (checker k) k f w ν).mp
      (sound (rawPath01 checkedLegal k) (fun _ h => False.elim h) ν (by intro q h; cases h)) ok
  obtain ⟨_,grade,_⟩ := path
  have e : at2 w n p = at2 allGrades n (at1 (launch k) p) := by
    change at2 (Encoded.compose DescentReview.Raw.wide01 (entryAt k)) n p = _
    rw [composed]
    change at2 (Encoded.compose allGrades DescentReview.Raw.run01) n (at1 (entryAt k) p) = _
    rw [composed,launch,viaAt]
  rw [e,allAt] at grade
  rw [sourceDecodedFields (launch (constant g)) p n |>.1]
  unfold seat at grade
  rw [fstPair] at grade
  rw [grade,show at1 k p=lit g by unfold k at1;rw [constE]]

#print axioms sourceDecodedAt
#print axioms sourceDecodedLength
#print axioms sourceDecodedFields
#print axioms fixedGrade
end FiniteTrace.ClockNative.Raw.Source

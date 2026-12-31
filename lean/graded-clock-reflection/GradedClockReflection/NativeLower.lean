import OriginalSeedRecoder.Transport.NativeComplete
import GradedClockReflection.WideSeed

namespace GradedClockReflection.NativeLower
open StockProvability.Representation
open Aperture.Bridge Aperture.Code Aperture.PRA
open Aperture.Graded Aperture.Graded.PrimitiveDescent
open Aperture.PRA.Finite.Expr.Native
open Aperture.PRA.Finite.Checker.Adapter (entryAt)
open DescentReview.Native (falseSeq)
open GradedClockReflection.Consistency GradedClockReflection.Henkin GradedClockReflection.WideSeed
open Aperture.Names.Mixed.Numerics
open Z3Source GradedClockReflection.Matrix GradedClockReflection.StockUpper

def checker (g : Nat) : PR 1 := DescentReview.Q.accepts (constant g) Walk.arg falseSeq

theorem nativeWideSeed (g : Nat) : WideSeedLaw g (checker g) := by
  intro B p hp
  let k : PR 1 := constant g
  let f := Encoded.compose DescentReview.Raw.local01 (entryAt k)
  let w := Encoded.compose DescentReview.Raw.wide01 (entryAt k)
  let b := at1 DescentReview.Raw.run01 (at1 (entryAt k) p)
  refine ⟨b,?_⟩
  intro n
  let ν := Object.extend p (Object.extend n (Object.extend Z (fun _ => Z)))
  have path : PathAt (at1 k p) f w p n Z :=
    (readBothPath (checker g) k f w ν).mp
      (Object.sound (rawPath01 checkedLegal k) (fun _ h => False.elim h) ν (by intro q h; cases h)) hp
  have e : at2 w n p = at2 Encoded.allGrades n b := by
    change at2 (Encoded.compose DescentReview.Raw.wide01 (entryAt k)) n p = _
    rw [composed]
    change at2 (Encoded.compose Encoded.allGrades DescentReview.Raw.run01) n (at1 (entryAt k) p) = _
    rw [composed]
  obtain ⟨legal,grade,_⟩ := path
  rw [e] at legal grade
  refine ⟨?_,legal⟩
  exact grade.trans (by unfold k at1; rw [constE])

theorem nativeImplicationStock {k : Nat} (hk : 2≤k) (g : Nat) :
    ∃ f : Pf, infer (Ctx.empty k) f =
      some ⟨[],[.imp (sentence (gradeMatrix g)) (noAccept (checker g))]⟩ :=
  wideImplicationStock hk g (checker g) (nativeWideSeed g)

#print axioms nativeWideSeed
#print axioms nativeImplicationStock
end GradedClockReflection.NativeLower

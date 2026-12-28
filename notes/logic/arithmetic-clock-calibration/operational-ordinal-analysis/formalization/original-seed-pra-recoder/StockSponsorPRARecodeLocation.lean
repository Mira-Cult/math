import StockSponsorPRARecodeImage

/-!
**Search terms** · literalValid | graph-clock board | same grade and width | MotorPrice reserve | StockSponsor.Graph.index
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

namespace StockSponsor.PRA.Recode
open Aperture.Bridge (PR)
open Aperture.PRA
variable {M : Type} [Ops M] [Model M]

open Aperture.Graded.PrimitiveDescent
open Aperture.Graded.Wide (literalValid)
open Aperture.Code (unary)
open Aperture.Batch (decode encode)
open Aperture.PRA.Finite.Checker.Adapter (closeAt)

/-- The grade header is determined by the original support computation
on *all* inputs, independently of the acceptance test. -/
theorem launchGrade (p : M) : F (G (startCode p)) = at1 gradePR p := by
  have a : startCode p = at1 DescentReview.Raw.run01 (at1 inputPR p) := oneE ..
  rw [a,DescentReview.Raw.run01,Aperture.PRA.Finite.Expr.Native.viaAt]
  generalize e : at1 DescentReview.Raw.close (at1 inputPR p) = x
  have b : F x = at1 gradePR p := by
    rw [← e,closeAt,fstPair,inputAt,fstPair]
  unfold at1 Walk.buildCode Walk.stamp
  rw [pairE,pairE,sndPair,fstPair]
  unfold Aperture.Code.left Walk.arg
  rw [oneE,Equations.proj]
  exact b

/-- The reserve uses exactly the candidate's grade and width. -/
theorem protectSeat (g w t d : M) :
    ∃ u, at2 protect (seat g w t) d = seat g w u := by
  by_cases a : at1 literalValid (seat g w t) = O
  · exact ⟨t,protectEq _ _ a⟩
  refine ⟨consN Z (consN d Z),?_⟩
  unfold at2 protect
  rw [eqIfDiff,twoE,Equations.proj,Equations.proj]
  · change at2 StockSponsor.Live.WOEditor.Interval.Timed.Notation.smallPR (seat g w t) d = _
    rw [Motor.small,seat,fstPair,sndPair,consN,predS,fstPair]
    rfl
  rw [oneE,Equations.proj,incE,Equations.zero]
  exact a

/-- The map always lands on the graph board of the computed native
launch. A bare grade code alone would also pass literalValid. -/
theorem location (v : M) :
    at1 literalValid (at1 image v) = O ∧
    ∃ t, at1 image v = seat (at1 gradePR (F v)) (F (startCode (F v))) t := by
  refine ⟨imageValid v,?_⟩
  rw [imageAt,branchAt,launchGrade]
  exact protectSeat ..

private theorem pairNat (x y : Nat) : pairN x y = encode x y := by
  have e := pairE (.proj 0 : PR 2) (.proj 1) (push x (push y Fin.elim0))
  rw [Equations.proj,Equations.proj] at e
  exact e.symm.trans (Aperture.Code.runPair _ _ _)

private theorem seatNat (g d t : Nat) :
    seat g d t = Aperture.Graded.Wide.seat g d t := by
  rw [seat,consN,pairNat,pairNat]
  rfl

private theorem standard (m g l : PR 1) (v : Nat)
    (a : at1 literalValid (at1 m v) = O ∧
      ∃ t, at1 m v = seat (at1 g (F v)) (F (at1 l (F v))) t) :
    let p := (decode v).1
    unary literalValid (unary m v) = 1 ∧
    ∃ h, unary m v = StockSponsor.Graph.index (unary g p) (decode (unary l p)).1 h := by
  obtain ⟨valid,t,h⟩ := a
  refine ⟨valid,Aperture.KB.unpack t,?_⟩
  have firstNat (n : Nat) : F n = (decode n).1 := Aperture.Code.runFirst n
  rw [StockSponsor.Live.WOEditor.Interval.Timed.Notation.indexEq,Aperture.KB.pack_unpack]
  rw [firstNat v,firstNat,seatNat] at h
  exact h

/-- The standard interpretation reads back as Graph.index without any
assumption about termination of the clock. -/
theorem locationNat (v : Nat) :
    let p := (decode v).1
    unary literalValid (unary image v) = 1 ∧
    ∃ h, unary image v =
      StockSponsor.Graph.index (unary gradePR p) (decode (unary launchPR p)).1 h :=
  standard image gradePR launchPR v (location v)

#print axioms launchGrade
#print axioms protectSeat
#print axioms location
#print axioms locationNat
end StockSponsor.PRA.Recode

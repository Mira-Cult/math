import OriginalSeedRecoder.Transport.PrinterPadding
import OriginalSeedRecoder.Transport.PrinterCardWidth
import OriginalSeedRecoder.Transport.ZeroIntro

/-! Unpadded programs select exactly the declared private instruction
    after padding. Correct binding of an age-preserving de Bruijn index
    is checked, not assumed. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select)
variable {M : Type} [Ops M] [Model M]

theorem clipId {i n : M} (h : i <ₚ n) : Exec.clip i n = i := by
  have e : n ≠ Z := fun e => noSuccZ i (e ▸ h)
  have t : i ≤ₚ P n := by apply lePred;rw [pos e];exact h
  rcases ltOrEq t with a|a
  · exact Exec.small a _ _
  · rw [Exec.clip,a,Exec.large (leR _)]

theorem pick (d n g i : M) (h : i <ₚ width g) :
    Select d (width g) (ticketN d n (varN i)) (F (ticketN d n (varN i))) (Exec.Action.pick i) := by
  have u := Select.pick (d:=d) (n:=width g) i n
  rw [clipId h] at u
  rw [ticketHeight,ticketVar]
  exact u

theorem bind (d n g q : M) :
    let x := ticketN d (S n) (bindN q)
    let u := ticketN d n q
    Select d (width g) x (F x) (Exec.Action.bind u (F u)) := by
  dsimp only
  rw [ticketBind,predS,fstPair,ticketHeight]
  exact .bind (ticketHeight ..)

theorem feed (d n g q r : M) :
    let x := ticketN d (S n) (feedN q r)
    let u := ticketN d n q
    let v := ticketN d n r
    Select d (width g) x (F x) (Exec.Action.feed u (F u) v (F u)) := by
  dsimp only
  rw [ticketFeed,predS,fstPair,ticketHeight]
  exact .feed (ticketHeight ..) (ticketHeight ..)

theorem «seal» (d n g q w : M) :
    let x := ticketN d (S n) (sealN q w)
    let u := ticketN d n q
    Select d (width g) x (F x) (Exec.Action.seal u (F u) (cardN d w) d) := by
  dsimp only
  rw [ticketSeal,predS,fstPair,ticketHeight]
  exact .seal (ticketHeight ..) (cardHeight ..)

theorem replay (d n g q : M) :
    let x := ticketN d (S n) (replayN q)
    let u := ticketN d n q
    Select d (width g) x (F x) (Exec.Action.replay u (F u)) := by
  dsimp only
  rw [ticketReplay,predS,fstPair,ticketHeight]
  exact .replay (ticketHeight ..)

#print axioms Aperture.PRA.Finite.Expr.Plain.pick
#print axioms feed
#print axioms «seal»
end Aperture.PRA.Finite.Expr.Plain

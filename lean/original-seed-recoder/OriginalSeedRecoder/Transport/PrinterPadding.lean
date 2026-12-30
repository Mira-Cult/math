import OriginalSeedRecoder.Transport.PrinterTicket

/-! Constructor specialization of the private ticket equations.
    The depth n of the parent is independent of width d. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


theorem ticketVar (d n i : M) : ticketN d n (varN i) = pairN n (pairN Z i) := by
  rw [ticket0]
  · rw [varN,sndPair,sndPair]
  · rw [tagP,varN,sndPair,sndPair,fstPair]
theorem ticketBind (d n x : M) :
    ticketN d n (bindN x) = pairN n (pairN O (ticketN d (P n) x)) := by
  rw [ticket1]
  · simp only [tagP,bodyP,bindN,fstPair,sndPair]
  · rw [tagP,bindN,sndPair,sndPair,fstPair];exact Equations.nz _
  · rw [tagP,bindN,sndPair,sndPair,fstPair];exact twoNotOne.symm
  · rw [tagP,bindN,sndPair,sndPair,fstPair];exact ltNe (ltLit (show 1 < 3 by decide))
theorem ticketFeed (d n x y : M) : ticketN d n (feedN x y) =
    pairN n (pairN (lit 2) (pairN (ticketN d (P n) x) (ticketN d (P n) y))) := by
  rw [ticket2]
  · simp only [bodyP,feedN,fstPair,sndPair]
  · rw [tagP,feedN,sndPair,sndPair,fstPair]
theorem ticketSeal (d n x w : M) : ticketN d n (sealN x w) =
    pairN n (pairN (lit 3) (pairN (ticketN d (P n) x) (cardN d w))) := by
  rw [ticket3]
  · simp only [bodyP,sealN,fstPair,sndPair]
  · rw [tagP,sealN,sndPair,sndPair,fstPair]
theorem ticketReplay (d n x : M) :
    ticketN d n (replayN x) = pairN n (pairN (lit 4) (ticketN d (P n) x)) := by
  rw [ticket1]
  · simp only [tagP,bodyP,replayN,fstPair,sndPair]
  · rw [tagP,replayN,sndPair,sndPair,fstPair];exact Equations.nz _
  · rw [tagP,replayN,sndPair,sndPair,fstPair];exact (ltNe (ltLit (by decide))).symm
  · rw [tagP,replayN,sndPair,sndPair,fstPair];exact (ltNe (ltLit (by decide))).symm

#print axioms ticketVar
#print axioms ticketBind
#print axioms ticketFeed
#print axioms ticketSeal
#print axioms ticketReplay
end Aperture.PRA.Finite.Printer
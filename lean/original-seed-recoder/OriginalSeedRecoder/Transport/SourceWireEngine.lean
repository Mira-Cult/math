import OriginalSeedRecoder.Transport.SourceRelay

/-! Behaviour of the primitive recursive cursor at the four sorts of
    program points. The same equations hold for nonstandard payloads. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

namespace Relay
open View (arr neg double conj disj quant equal interp tm lookup wkScope Normal depth)
open Checker (bin substM underM)
open Exec (ltLit less large small)


open Graded.PrimitiveDescent.Walk (Journey arg)
open JourneyLaw

private theorem leftEval (a : PR 1) (x : M) : at1 (Code.left a) x = F (at1 a x) := by
  simp only [at1,pra_eval]
private theorem rightEval (a : PR 1) (x : M) : at1 (Code.right a) x = G (at1 a x) := by
  simp only [at1,pra_eval]
private theorem argEval (x : M) : at1 arg x = x := Tracks.arg _
private theorem zeroEval (x : M) : at1 (constant 0) x = Z := by
  simp only [at1,pra_eval];rfl

variable (L : PR 1) {t : M} {k : Nat} (h : Arm t k) (p v n f r b z w l j : M)
include h

theorem takeLeaf :
    at1 (atomJ (engine L)) (pairN (pairN t p) (bag v n f r b z w)) =
      at1 L (pairN (pairN (lit k) p) (bag v n f r b z w)) := by
  rw [atomArm _ h]
  simp only [engine,omega_quote,rightEval,leftEval,argEval,fstPair,sndPair]

theorem takeFirst :
    at1 (firstJ (engine L)) (pairN (pairN t p) (bag v n f r b z w)) =
      grab k p v n f r b z w := by
  rw [firstArm _ h]
  simp only [engine,restore,bag,omega_quote,rightEval,leftEval,argEval,fstPair,sndPair]

theorem takeSecond :
    at1 (secondJ (engine L)) (half (pairN (pairN t p) (bag v n f r b z w)) l) =
      hand k p l v n f r b z w := by
  rw [secondArm _ h]
  simp only [engine,restore,bag,omega_quote,rightEval,leftEval,argEval,half,firstRet,fstPair,sndPair]

theorem takeSingle :
    at1 (singleJ (engine L)) (half (pairN (pairN t p) (bag v n f r b z w)) l) =
      splice k p l Z v n f r b z w := by
  rw [singleArm _ h]
  simp only [engine,restore,bag,omega_quote,rightEval,leftEval,argEval,zeroEval,half,firstRet,fstPair,sndPair]

theorem takeDouble :
    at1 (doubleJ (engine L)) (full (pairN (pairN t p) (bag v n f r b z w)) l j) =
      splice k p l j v n f r b z w := by
  rw [doubleArm _ h]
  simp only [engine,restore,bag,omega_quote,rightEval,leftEval,argEval,full,lastRet,fstPair,sndPair]

#print axioms takeDouble
end Relay
end Aperture.PRA.Finite.Expr.Plain

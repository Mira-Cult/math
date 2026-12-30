import OriginalSeedRecoder.Arithmetic.PRAApply
import OriginalSeedRecoder.Arithmetic.PRAAtoms

/-!
The three non-hit wire instructions, uniformly over all models.
The private ticket carries actual child data; the public machine infers
both child heights from a positive stencil height. Equality to the
children's declared heights is a typing invariant, not an input here.
-/
namespace Aperture.PRA.Exec
variable {M : Type} [Ops M] [Model M]

theorem applyBlank (d g root x k y j b z r : M) :
    Rule d g root x k y j 7 (pairN (pairN b (pairN Z Z)) (pairN z r))
      (pairN b (pairN z r))
      (out (guardBox d (gapAt z) (flip r) x) k)
      (out (guardBox d (gapAt z) (flip r) y) j) Z := by
  have h := wireRule d g root x k y j (pairN b (pairN Z Z)) b z r
  simp only [ticketWire,wire,wireDigit,fstPair,sndPair,condZ,show (lit 0 : M) = Z from rfl] at h
  exact h

theorem applyArr (d g root x k y j h u v z r : M) :
    Rule d g root x k y j 7 (pairN (pairN (S h) (pairN (lit 2) (pairN u v))) (pairN z r))
      (pairN (S h) (pairN z r))
      (out (protect d (arrowBox u v z r x)) k)
      (out (protect d (arrowBox h h z r y)) j) O := by
  have e := wireRule d g root x k y j
    (pairN (S h) (pairN (lit 2) (pairN u v))) (S h) z r
  simp (config := { decide := true }) only
    [ticketWire,wire,wireDigit,fstPair,sndPair,condLit,condS,predS,eqvLit,ite_true,ite_false] at e
  exact e

theorem applyBox (d g root x k y j h u z r : M) :
    Rule d g root x k y j 7 (pairN (pairN (S h) (pairN (lit 3) u)) (pairN z r))
      (pairN (S h) (pairN z r))
      (out (protect d (pairBox u z r x)) k)
      (out (protect d (pairBox h z r y)) j) (lit 2) := by
  have e := wireRule d g root x k y j
    (pairN (S h) (pairN (lit 3) u)) (S h) z r
  simp (config := { decide := true }) only
    [ticketWire,wire,wireDigit,fstPair,sndPair,condLit,condS,predS,eqvLit,ite_true,ite_false] at e
  exact e

#print axioms applyBlank
#print axioms applyArr
#print axioms applyBox
end Aperture.PRA.Exec

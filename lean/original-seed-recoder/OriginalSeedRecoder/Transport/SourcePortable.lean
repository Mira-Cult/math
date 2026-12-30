import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceTwinDone
import OriginalSeedRecoder.Transport.SourceMirrorOps

/-! The emitted certificate uses no ghost tape. The synchronized fold
    and slot lemmas let us check it at every tape in every arithmetic
    model. The slot holding the input proof is not a separate parameter
    to the object compiler: it comes from the two live sequent ports. -/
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


def printed (v n f r b e D g a i : M) :=
  make leafTable v n f r b (zone e D g) a (askChild b (zone e D g) a i)

declare_model_quote qSourceprinted for printed [v, n, f, r, b, e, D, g, a, i]

theorem printedGhost (v n f r b e D E g a i : M) :
    printed v n f r b e D g a i = printed v n f r b e E g a i := by
  have m : scope (zone e D g) = scope (zone e E g) ∧ ports (zone e D g) = ports (zone e E g) := by
    simp only [scope,ports,zone,fstPair,sndPair,and_self]
  unfold printed
  rw [follows ⟨sameGrab,sameHand,sameSplice⟩ v n f r b a _ m]
  rw [askChild, askChild, (mirrorSink m b a).2]

theorem placed {v d c n f r s j k e D g a i : M}
    (w : Enforce v d c n f r (order s Z j k) (zone e D g) a)
    (u : Var g i (side e s Z j a)) :
    Proves nativeB v d D g (printed v n f r (order s Z j k) e Z g a i)
      (congrN v s a Z n f r (width g) (useN (width g ⊕ₚ delayN (S s) Z a) i))
      (side e s Z k a) := by
  let z := zone e D g
  let b := order s Z j k
  have en : Normal (scope z) := w.2.2.2.2.2.2.2.1
  have h : Var (ports z) i (origin b z a) := by
    simpa only [z,b,ports,scope,origin,zone,A,I,J,order,fstPair,sndPair] using u
  have q := synthesis v d c n f r b z a (askChild b z a i) w (sinkGiven en h)
  rw [Output,askProgram en] at q
  rw [printedGhost _ _ _ _ _ _ Z D]
  simpa only [printed,z,b,ghost,ports,scope,target,offset,zone,A,I,K,order,fstPair,sndPair] using q

#print axioms printedGhost
#print axioms placed
end Relay
end Aperture.PRA.Finite.Expr.Plain

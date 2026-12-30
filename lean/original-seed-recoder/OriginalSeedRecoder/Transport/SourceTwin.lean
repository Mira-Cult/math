import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceRelayFold

/-! The physical packet never inspects the ghost context. The equality
    of projections below is a quantifier-free predicate on two inputs,
    valid also for malformed zones and program fragments. -/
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



def image (p : M) :=
  restore (fun v n f r b z w => bag v n f r b (pairN (scope z) (ports z)) w) p
def Co (p q : M) := image p = image q

theorem coBag {v n f r b z w v' n' f' r' b' z' w' : M} :
    Co (bag v n f r b z w) (bag v' n' f' r' b' z' w') ↔
    v = v' ∧ n = n' ∧ f = f' ∧ r = r' ∧ b = b' ∧
      (scope z = scope z' ∧ ports z = ports z') ∧ w = w' := by
  rw [Co,image,image,restored,restored]
  simp only [bag,Checker.pairEq]

declare_model_quote qSourceimage for image [p] unfolding [image, restore]


#print axioms coBag
end Relay
end Aperture.PRA.Finite.Expr.Plain

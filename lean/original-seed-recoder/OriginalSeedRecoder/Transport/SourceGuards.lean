import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourcePlace

/-! The transport statement is tested by one arithmetic expression.
    External implication is eliminated before applying model induction. -/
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


open BoolCode (test le no)
def enforceN (v d c n f r b z x : M) :=
  both (test (width (G c)) (F c)) (both (le (A b) v)
    (both (le (View.eH (S (A b)) ⊕ₚ lit 12) d) (both (le (depth x ⊕ₚ lit 3) d)
    (both (no (test (Checker.wfM c x) Z)) (both (test (Checker.normF x) x)
      (placeN c n f r b z))))))
def inputN (v d b z x w : M) :=
  provesN nativeB v d (ghost (sink b z x)) (ports (sink b z x)) w (program w)
    (origin b (sink b z x) x)
def outputN (v d n f r b z x w y : M) :=
  provesN nativeB v d (ghost z) (ports z) y
    (congrN v (A b) x (I b) n f r (width (ports z)) (program w)) (target b z x)
def permitN (v d c n f r b z x w y : M) :=
  either (no (both (enforceN v d c n f r b z x) (inputN v d b z x w)))
    (outputN v d n f r b z x w y)

declare_model_quote qSourceenforceN for enforceN [v, d, c, n, f, r, b, z, x] unfolding [enforceN, Checker.wfM, Checker.normF, View.depth]
declare_model_quote qSourceinputN for inputN [v, d, b, z, x, w]
declare_model_quote qSourceoutputN for outputN [v, d, n, f, r, b, z, x, w, y]
declare_model_quote qSourcepermitN for permitN [v, d, c, n, f, r, b, z, x, w, y]


variable {v d c n f r b z x w y : M}
theorem enforceIff : enforceN v d c n f r b z x = O ↔ Enforce v d c n f r b z x := by
  simp only [enforceN,Enforce,BoolCode.both_iff,BoolCode.le_iff,BoolCode.test_iff,
    BoolCode.no_iff,ne_eq,Checker.ContextOK,placeIff,Place]

theorem permitIff : permitN v d c n f r b z x w y = O ↔ Permit v d c n f r b z x w y := by
  simp only [permitN,Permit,inputN,Input,outputN,Output,BoolCode.either_iff,
    BoolCode.no_iff,ne_eq,BoolCode.both_iff,enforceIff,provesIff,negPairImp]

#print axioms permitIff
end Relay
end Aperture.PRA.Finite.Expr.Plain

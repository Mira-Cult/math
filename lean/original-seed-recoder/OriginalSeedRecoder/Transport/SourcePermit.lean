import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceCursor
import OriginalSeedRecoder.Transport.SourceAtomNorm
import OriginalSeedRecoder.Transport.PortEnter
import OriginalSeedRecoder.Transport.SourceShift

/-! Arithmetic statement of the positive transport invariant. The incoming
    packet lives in the delayed zone, but the result lives at the caller. -/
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



def underB (b t : M) := order (A b) (underM (S (A b)) (I b) t)
  (underM (S (A b)) (J b) t) (underM (S (A b)) (K b) t)
def bindZone (z t : M) := zone (View.enter (scope z) t) (ghostB t (ghost z)) (ctxB t (ports z))

declare_model_quote qSourceoffset for offset [b, x]
declare_model_quote qSourceunderB for underB [b, t] unfolding [underB, Checker.underM]
declare_model_quote qSourcebindZone for bindZone [z, t]


def Enforce (v d c n f r b z x : M) :=
  Checker.ContextOK c ∧ A b ≤ₚ v ∧ View.eH (S (A b)) ⊕ₚ lit 12 ≤ₚ d ∧
  depth x ⊕ₚ lit 3 ≤ₚ d ∧ Checker.wfM c x ≠ Z ∧ Checker.normF x = x ∧
  Clean (ports z) ∧ Normal (scope z) ∧ Nums c (scope z) (ghost z) (ports z) n ∧
  Var (ports z) f (relation (scope z) (A b) (J b) (K b)) ∧ Var (ports z) r (opposed b z)

def Input (v d b z x w : M) := Proves nativeB v d (ghost (sink b z x)) (ports (sink b z x))
    w (program w) (origin b (sink b z x) x)
def Output (v d n f r b z x w y : M) := Proves nativeB v d (ghost z) (ports z)
  y (congrN v (A b) x (I b) n f r (width (ports z)) (program w)) (target b z x)
def Permit (v d c n f r b z x w y : M) :=
  Enforce v d c n f r b z x → Input v d b z x w → Output v d n f r b z x w y

end Relay
end Aperture.PRA.Finite.Expr.Plain

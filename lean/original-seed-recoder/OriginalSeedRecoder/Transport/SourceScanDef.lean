import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceScanSchema

/-! A row has the maximum local budget along the proof and the two
    sequent-wise streams of descriptors. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


def state (m l r : M) := pairN m (pairN l r)
def costN (p : M) := F (rowN p)
def prior (p : M) := F (G (rowN p))
def post (p : M) := G (G (rowN p))

declare_model_quote qSourcecostN for costN [x]

declare_model_quote qSourceprior for prior [x]

declare_model_quote qSourcepost for post [x]

end Aperture.PRA.Finite.Expr.Plain

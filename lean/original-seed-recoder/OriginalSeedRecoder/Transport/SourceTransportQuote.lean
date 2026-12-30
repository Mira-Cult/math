import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceOutline
import OriginalSeedRecoder.Transport.SourceTransport
import OriginalSeedRecoder.Transport.SourceWiresQuote

/-! Reify unbounded changers only through the previously counted folds. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


declare_model_quote qSourcedirN for dirN [s, j, x]

declare_model_quote qSourceframeN for frameN [v, s, i, n, f, r, l, x]

declare_model_quote qSourcesyN for syN [s]

declare_model_quote qSourcesymN for symN [s, x]

declare_model_quote qSourcedelayN for delayN [s, i, x] unfolding [delayN, readN, result]

declare_model_quote qSourcecongrN for congrN [v, s, x, i, n, f, r, l, y] unfolding [congrN, result]

declare_model_quote qSourcesubstN for substN [v, s, x, n, l, h, i]

declare_model_quote qSourcespecNatN for specNatN [x]

declare_model_quote qSourcespecSetN for specSetN [v, s, x, n, l]

declare_model_quote qSourcespecN for specN [v, s, x, n, l]

declare_model_quote qSourcecompreN for compreN [v, s, x, n, l]


#print axioms qSourcecompreN
end Aperture.PRA.Finite.Expr.Plain

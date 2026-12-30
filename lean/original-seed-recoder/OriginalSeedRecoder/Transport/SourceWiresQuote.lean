import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceWires

/-! Reification of the literal wire compositors. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


declare_model_quote qSourcedblWN for dblWN [x]

declare_model_quote qSourceandWN for andWN [x, y]

declare_model_quote qSourceorWN for orWN [x, y]

declare_model_quote qSourcebothWN for bothWN [x, y]

declare_model_quote qSourcequantWN for quantWN [s, x]

declare_model_quote qSourceexpandN for expandN [s, x, y, z]

declare_model_quote qSourcebasisN for basisN [s, x]

declare_model_quote qSourcerootMN for rootMN [s, x]

declare_model_quote qSourcerootBN for rootBN [s, x]

declare_model_quote qSourcememberWN for memberWN [s, x, y]

declare_model_quote qSourceequalWN for equalWN [s, x, y]

declare_model_quote qSourcespecWireN for specWireN [v, s, x]

declare_model_quote qSourceunboxWireN for unboxWireN [v, s, x]


#print axioms qSourcespecWireN
end Aperture.PRA.Finite.Expr.Plain

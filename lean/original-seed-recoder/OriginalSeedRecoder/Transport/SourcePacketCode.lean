import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourcePacket
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

declare_model_quote qSourcebox for box [a, b, c]

declare_model_quote qSourceprogram for program [a]

declare_model_quote qSourcederiv for deriv [a]

declare_model_quote qSourcevariableAt for variableAt [a, b]

declare_model_quote qSourcefetchAt for fetchAt [a, b]

declare_model_quote qSourceintroA for introA [a, b]

declare_model_quote qSourceintroU for introU [a]

declare_model_quote qSourcecallAt for callAt [a, b, c]

declare_model_quote qSourceinsertAt for insertAt [a, b, c, d]

declare_model_quote qSourcerepeatAt for repeatAt [a, b, c]

declare_model_quote qSourcecastAt for castAt [a, b, c]

declare_model_quote qSourcelamAt for lamAt [a, b]

declare_model_quote qSourceappAt for appAt [a, b]

@[omega_quote] theorem qProvesN (B : Backend) (v d D g w p t : PR 1) (u : M) :
    at1 (provesN B v d D g w p t) u =
      provesN B (at1 v u) (at1 d u) (at1 D u) (at1 g u) (at1 w u) (at1 p u) (at1 t u) := by
  simp only [provesN,omega_quote]

#print axioms qSourcecallAt
end Aperture.PRA.Finite.Expr.Plain

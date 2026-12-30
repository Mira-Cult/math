import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.PrinterPadding
import OriginalSeedRecoder.Transport.PrinterCardWidth
import OriginalSeedRecoder.Transport.ZeroIntro

/-! Reification support for the internal compiler notation. Evaluating
    its PR symbols commutes with each ordinary constructor. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select)
variable {M : Type} [Ops M] [Model M]

declare_model_quote qmaximumN for maximumN [a, b]

declare_model_quote qpw for pw [a]

declare_model_quote qblankN for blankN []

declare_model_quote qhitN for hitN [a]

declare_model_quote qarrN for arrN [a, b]

declare_model_quote qboxN for boxN [a]

declare_model_quote qvarN for varN [a]

declare_model_quote qbindN for bindN [a]

declare_model_quote qfeedN for feedN [a, b]

declare_model_quote qsealN for sealN [a, b]

declare_model_quote qreplayN for replayN [a]

declare_model_quote qquadruple for quadruple [a]

declare_model_quote qcardN for cardN [a, b] unfolding [cardN, result]

declare_model_quote qticketN for ticketN [a, b, c] unfolding [ticketN, result]

declare_model_quote qportsN for portsN [a, b, c, d, e]

declare_model_quote qwidthN for widthN [a, b] unfolding [widthN, reserveN, bodyN, visit, result]

declare_model_quote qbodyN for bodyN [a, b] unfolding [bodyN, visit, result]

#print axioms qticketN
end Aperture.PRA.Finite.Expr.Plain

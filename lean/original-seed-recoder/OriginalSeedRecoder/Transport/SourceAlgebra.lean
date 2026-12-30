import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceNumerals
import OriginalSeedRecoder.Transport.SourcePacketCode
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


@[omega_quote] theorem qSourceident (u : M) :
    at1 (ident ) u = ident  := by
  simp only [ident,omega_quote]

@[omega_quote] theorem qSourcestabR (u : M) :
    at1 (stabR ) u = stabR  := by
  simp only [stabR,omega_quote]

@[omega_quote] theorem qSourcestabNeg (u : M) :
    at1 (stabNeg ) u = stabNeg  := by
  simp only [stabNeg,omega_quote]

declare_model_quote qSourcestabArr for stabArr [a]

declare_model_quote qSourcestabPoly for stabPoly [a]

declare_model_quote qSourcestabMem for stabMem [a]

declare_model_quote qSourcehitWN for hitWN [a, b]

declare_model_quote qSourcenatWireN for natWireN [a]

declare_model_quote qSourceprodWireN for prodWireN [a]

@[omega_quote] theorem qSourcezeroN (u : M) :
    at1 (zeroN ) u = zeroN  := by
  simp only [zeroN,omega_quote]

declare_model_quote qSourceriseN for riseN [a]

declare_model_quote qSourceplusN for plusN [a, b, c]

declare_model_quote qSourcetimesN for timesN [a, b, c]

declare_model_quote qSourcepacketN for packetN [a, b]

declare_model_quote qSourceindN for indN [a]

declare_model_quote qSourceouterN for outerN [a]

declare_model_quote qSourcereflN for reflN [a, b]

@[omega_quote] theorem qSourceextN (u : M) :
    at1 (extN ) u = extN  := by
  simp only [extN,omega_quote]

@[omega_quote] theorem qSourceinjN (u : M) :
    at1 (injN ) u = injN  := by
  simp only [injN,omega_quote]

declare_model_quote qSourcearithN for arithN [a, b]

declare_model_quote qSourcenumberN for numberN [a, b, c, d] unfolding [numberN, result]

declare_model_quote qSourcemarkN for markN [a, b, c, d] unfolding [markN, readN, result]

declare_model_quote qSourcenewLN for newLN [a, b]

declare_model_quote qSourcenewNN for newNN [a, b, c]

declare_model_quote qSourcefrontN for frontN [a, b]

declare_model_quote qSourcenoWire for noWire [a]

declare_model_quote qSourceapplyN for applyN [a, b, c, d, e, f]

declare_model_quote qSourcepicked for picked [a, b] unfolding [picked, Checker.updateM, result]

#print axioms qSourceindN
#print axioms qSourcearithN
end Aperture.PRA.Finite.Expr.Plain

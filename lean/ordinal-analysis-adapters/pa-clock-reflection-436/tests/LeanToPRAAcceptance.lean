import LeanToPRA
import OrdinalAnalysisAdaptersPAClockReflection436.ReverseGraphStop
import OrdinalAnalysisAdaptersPAClockReflection436.ClockReflectionReverse

/-! Real prior derivation acceptance test, outside the generic compiler
package: use the actual fixed graph-receipt readback and stack code. -/
set_option autoImplicit false
set_option warningAsError true
namespace LeanToPRA.ReflectionAcceptance
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge Aperture.Code
open Aperture.PRA.LiteralDiagonal (remainingPR)
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt
open OrdinalAnalysis.PAReflection.Reverse

attribute [local irreducible] remainingPR verifyPR

def quotedStop : LeanToPRA.Compiled :=
  pra_quote (fun (M : Type) [Ops M] [Model M] (r w n : M) => stopModelB n w r)

theorem exactStop : quotedStop.formula =
    .imp (.eq (.three verifyPR (.one bodyProgramB (.var 2))
      (.two pack2 .zero (.var 1)) (.var 0)) (.succ .zero))
    (.eq (.two remainingPR (.var 2) (.three stopTime (.var 2) (.var 1) (.var 0))) .zero) := rfl

theorem quotedStopDerives : Object.Derives plain
    [.eq (.three verifyPR (.one bodyProgramB (.var 2)) (.two pack2 .zero (.var 1)) (.var 0)) (.succ .zero)]
    (.eq (.two remainingPR (.var 2) (.three stopTime (.var 2) (.var 1) (.var 0))) .zero) := by
  have d := quotedStop.derivation
  rw [exactStop] at d
  exact .impE (.weaken (fun _ h=>False.elim (List.not_mem_nil h)) d) (.hyp List.mem_cons_self)

#print axioms quotedStopDerives
end LeanToPRA.ReflectionAcceptance

namespace LeanToPRA.ReflectionAcceptance
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge
open OrdinalAnalysis.PAReflection.Reverse OrdinalAnalysis.PAReflection.Source
open OrdinalAnalysis.PAReflection.Source.At
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.Spec.PA.Certificate.NumericalCheck.Model

def quotedAccepted (d : Templates) : LeanToPRA.Compiled :=
  pra_quote (fun (M : Type) [Ops M] [Model M] (n : M) => clockProofIndexAcceptedWith d n)

theorem exactAccepted (d : Templates) : (quotedAccepted d).formula =
    .eq (.two checkedPR (.one (clockProofIndexWith d) (.var 0))
      (.one sentencePR (.one bodyProgramB (.var 0)))) (.succ .zero) := rfl

theorem quotedAcceptedDerives (d : Templates) : Object.Derives plain []
    (.eq (.two checkedPR (.one (clockProofIndexWith d) (.var 0))
      (.one sentencePR (.one bodyProgramB (.var 0)))) (.succ .zero)) := by
  rw [←exactAccepted d]
  exact (quotedAccepted d).derivation

#print axioms quotedAcceptedDerives
end LeanToPRA.ReflectionAcceptance

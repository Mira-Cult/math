import OrdinalAnalysisAdaptersPAClockReflection436.LiteralDiagonal
import PRALogic.Quantified

/-! Independent quantified termination sentence on the *literal* diagonal
stack code, in the conservative quantified PRA presentation. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysis.PAReflection
open Aperture.PRA Aperture.PRA.Object Aperture.PRA.Quantified
open Aperture.PRA.LiteralDiagonal (remainingPR)
open Aperture.Bridge

def clockFormula : Formula := .all (.ex (.matrix (.eq (.two remainingPR (.var 1) (.var 0)) .zero)))

def quantifiedTruth (p : Formula) : Prop := ∀ ν : Nat→Nat, p.holds ν

theorem clockModel {M : Type} [Ops M] [Model M] (ν : Nat→M) :
    clockFormula.holds ν ↔ ∀ n : M, ∃ t : M, at2 remainingPR n t=Z := by
  simp only [clockFormula,Formula.holds,Fm.holds,Tm.valTwo,Tm.valZero,Tm.val]
  rfl

#print axioms clockModel
end OrdinalAnalysis.PAReflection

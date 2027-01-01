import OrdinalAnalysisAdaptersEditor436.StockEdits
import OrdinalAnalysisAdaptersEditor436.EditDischargeObstruction
import OrdinalAnalysis.Refutation

/-! Closing the literal caller-directed session can return a proof
with its original owed cut. This is a separate scope from the guarded
automatic normalizer. -/
set_option autoImplicit false
namespace OrdinalAnalysisAdaptersEditor436.StockEdits.Refutations
open OrdinalAnalysis OrdinalAnalysis.Adapters OrdinalAnalysis.Operational
open OrdinalAnalysis.Capability.Reduction
open OrdinalAnalysisAdaptersEditor436.EditDischargeObstruction (oldInput oldOwed)

theorem noTerminalNormalization :
    ¬ TerminalNormalization (target (k:=2) (by decide)) (machine 2) := by
  intro H
  have reach : Reached oldInput (.closed oldInput) :=
    .next (l := .quiet none) .start rfl
  have inv : (machine 2).invariant oldInput (.closed oldInput) :=
    ⟨reach, preserved reach⟩
  have done : (target (k:=2) (by decide)).finished ((machine 2).view (.closed oldInput)) oldInput := rfl
  exact (H oldInput (.closed oldInput) oldInput inv done).2 [0] oldOwed

abbrev Device := Target (sig 2) × Machine (sig 2)
def key : AdapterKey :=
  ⟨"Stock Z2", "literal caller-directed edit session, original cut-free terminal grammar", none⟩
def profile : Profile key Device := ⟨target (by decide), machine 2⟩
abbrev Normalizes (d : Device) := TerminalNormalization d.1 d.2
scoped instance terminalNormalizationRefuted : Refutes profile Normalizes :=
  refute _ _ noTerminalNormalization
open scoped OrdinalAnalysisAdaptersEditor436.StockEdits.Refutations in
theorem noNormalizationDictionary : Normalizes profile.target → False :=
  refutation profile Normalizes

#print axioms terminalNormalizationRefuted
#print axioms noNormalizationDictionary
end OrdinalAnalysisAdaptersEditor436.StockEdits.Refutations

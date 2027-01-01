import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressDSetPR
import ArithmeticHenkin.DefinableGraphRead

/-! Actual graph evaluation in arbitrary native arithmetic contexts,
combining the canonical PA graph readback and exact ordinary-ID
primitive-recursion equality. -/
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open L2Logic.ACA0.DefinableSets L2Logic.ACA0.Context
open PALogic.Spec.PA (Term)
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local instance instOpsOpenProgressDSetGraphRead : Ops M := modelOps parity s
local notation "A" => modelArithmetic parity s
local notation "P" => thresholdPred parity s
local notation "Q" => bundledRows parity s

theorem actualGraphRead {k : Nat} (p : PR k) (ts : Fin k→PALogic.Spec.PA.Term) (t : PALogic.Spec.PA.Term)
    (ρ : NEnv M) (sets : SEnv A P Q) :
    holds A (graph p ts t) ρ sets ↔ eval p (fun i=>termEval A ρ (ts i))=termEval A ρ t := by
  have h := numericGraphRead (modelPAWithPredicates parity s) (modelNames parity s)
    (emptySetEnv parity s) (modelNamesRepeated parity s) p ts t ρ sets
  change holds A (graph p ts t) ρ sets ↔ paEval parity s p (fun i=>termEval A ρ (ts i))=termEval A ρ t at h
  rw [paEvalEq parity s] at h
  exact h

#print axioms actualGraphRead
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress

import OrdinalAnalysisAdaptersPAClockReflection436.SchemaReplay
import PAHenkinReplay436.PAFullInduction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 50000000
set_option maxRecDepth 10000
schema_replay L2Logic.ACA0.ArithmeticHenkin.Seed.diagram
schema_replay L2Logic.ACA0.ArithmeticHenkin.numberModel
schema_replay L2Logic.ACA0.ArithmeticHenkin.relationTruth
schema_replay L2Logic.ACA0.ArithmeticHenkin.fullInduction
schema_replay L2Logic.ACA0.ArithmeticHenkin.fromDeny
schema_replay L2Logic.ACA0.ArithmeticHenkin.Seed.hasHyp

namespace PALogic.Schematic
open L2Logic.L2
open SchemaProofReplay.L2Logic.ACA0.ArithmeticHenkin

/-- The same arithmetic Henkin diagram argument yields genuine finite
schematic proof data, not the empty-set-erasure PA proof. -/
theorem diagramComplete (p : L2Logic.L2.Form)
    (h : ∀ s : Seed (fun _ => False), s.Has p) : Nonempty (Derives p) := by
  classical
  apply Classical.byContradiction
  intro bad
  let s : Seed (fun _=>False) := ⟨[.neg p], by
    intro d
    apply bad
    have d' := fromDeny (Γ:=[]) (p:=p) d
    exact d' (fun _ e=>False.elim e)⟩
  exact (s.diagram.neg p).mp (s.hasHyp (n:=0) (by change L2Logic.L2.Form.neg p ∈ [L2Logic.L2.Form.neg p]; simp)) (h s)
#print axioms diagramComplete
end PALogic.Schematic

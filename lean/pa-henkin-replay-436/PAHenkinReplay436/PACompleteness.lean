import PAHenkinReplay436.PAModelReplay
set_option warningAsError true
pa_replay L2Logic.ACA0.ArithmeticHenkin.fromDeny
pa_replay L2Logic.ACA0.ArithmeticHenkin.Seed.hasHyp
namespace L2Logic.PAOnly
open L2Logic.L2
open PAProofReplay.L2Logic.ACA0.ArithmeticHenkin
open PALogic.Spec
/-- Literal PA completeness relative to the actual replayed arithmetic diagrams. -/
theorem diagramComplete (p : Form)
    (h : ∀ s : Seed (fun _ => False), s.Has p) : PA.Derives (erase p) := by
  classical
  apply Classical.byContradiction
  intro bad
  let s : Seed (fun _=>False) := ⟨[.neg p], by
    intro d
    apply bad
    have d' := fromDeny (Γ:=[]) (p:=p) d
    exact d' (fun _ e=>False.elim e)⟩
  exact (s.diagram.neg p).mp (s.hasHyp (n:=0) (by change Form.neg p ∈ [Form.neg p]; simp)) (h s)
#print axioms diagramComplete
end L2Logic.PAOnly

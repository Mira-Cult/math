import GuardedSequent.CutProof.InternalNames
import GuardedSequent.Automation.TargetDataPlan

/-! Actual model-specific carrier and the three operations which differ. -/
declare_target_data RichGentzen.Internal RichGentzen.Fact RichGentzen.Fact.bot
  guardedFreshOp (Fact.atom k (.ap (.p (i+1) j) (name i u)))
  guardedEqualOp (Fact.atom k (.eq (read 0 (eval ρ σ x).1) (read 0 (eval ρ σ y).1)))
  guardedQuantifyOp (Fact.all (fun u : Allowed k s => (eval ρ (push ⟨s,u.val⟩ σ) x).2))

import GuardedSequent.Normalize.DirectIdentity
import GuardedSequent.Automation.TargetDataPlan

/-! Actual model-specific carrier and the three operations which differ. -/
declare_target_data RichGentzen.Direct RichGentzen.Direct.F RichGentzen.Direct.F.bot
  guardedFreshOp (F.atom k (.p (i+1) j) (name i u))
  guardedEqualOp (F.eq k (read 0 (eval ρ σ x).1) (read 0 (eval ρ σ y).1))
  guardedQuantifyOp (F.all (fun u : Allowed k s => name s u.val) (fun u : Allowed k s => (eval ρ (push ⟨s,u.val⟩ σ) x).2))

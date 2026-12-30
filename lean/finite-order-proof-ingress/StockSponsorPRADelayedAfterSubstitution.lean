import StockSponsorPRADelayedPathInduction

/-!
**Search terms** · object PRA | Zω | arbitrary-model EqSubst | residual provider checks

The original substitution request now supplies all Matrix hypotheses.
Only the three earlier theory requests enter this reduction.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.PRA.Delayed
open Aperture.PRA
open Aperture.PRA.Object (Derives plain)
open Static.Provider (make0 make1 make2)

structure Three (M : Type) [Ops M] [Model M] : Prop where
  comp : TreeSound (M:=M) 23 make0.out.pr
  ext : TreeSound (M:=M) 24 make1.out.pr
  ind : TreeSound (M:=M) 25 make2.out.pr

theorem afterSubstitution (theory : ∀ (N : Type) [Ops N] [Model N], Three N) :
    Derives plain [] StockSponsor.PRA.Object.targetMatrix ∧
    Derives plain [] StockSponsor.PRA.Object.orderEmbedMatrix := by
  apply Linked.afterRefl
  intro N _ _
  obtain ⟨c,e,i⟩ := theory N
  exact ⟨c,e,i,Paths.substitution⟩

#print axioms Paths.substitution
#print axioms afterSubstitution
end StockSponsor.PRA.Delayed

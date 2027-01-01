import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.BoundedGuard Aperture.Code.BoundedReceiptGuard
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

/-- The core constructor roster uses only direct earlier-code
references, never the bounded all constructor which changes owner. -/
def noAll : BoundedReceiptGuard→Prop
  | .all _ _=>False
  | .both a b|.either a b=>noAll a ∧ noAll b
  | _=>True

theorem holdsMonoEarlier (P Q:M→Prop)(p:M)(g:BoundedReceiptGuard)
    (safe:noAll g)(ih:∀q:M,q<ₚp→P q→Q q):
    holdsM P (.proj 0) p g→holdsM Q (.proj 0) p g:=by
  induction g with
  | yes=>exact fun h=>h
  | no=>exact fun h=>h
  | equal a b=>exact fun h=>h
  | less a b=>exact fun h=>h
  | prior a=>
    intro h
    simp only [holdsM] at h ⊢
    have ep:at1 (.proj 0) p=p:=by unfold at1;rw [Equations.proj];rfl
    rw [ep] at h ⊢
    exact ⟨h.1,ih _ h.1 h.2⟩
  | both a b ia ib=>
    intro h
    exact ⟨ia safe.1 h.1,ib safe.2 h.2⟩
  | either a b ia ib=>
    intro h
    exact h.elim (fun h=>.inl (ia safe.1 h)) (fun h=>.inr (ib safe.2 h))
  | all a g ig=>exact False.elim safe

theorem properCoreMono (leaf leaf':PR 1)(h:∀p:M,at1 leaf p=O→at1 leaf' p=O)(p:M):
    properCore leaf p→properCore leaf' p:=by
  apply strongQF (fun q:M=>properCore leaf q→properCore leaf' q) (by unfold properCore;pra_matrix)
  intro q ih old
  obtain ⟨v,large,acc,roster⟩:=(properCoreRoster leaf q).mp old
  apply (properCoreRoster leaf' q).mpr
  refine ⟨v,large,acc,?_⟩
  rcases roster with ax|a|c|i|r|e|l
  · exact .inl (holdsMonoEarlier _ _ _ _ (by unfold resourceAxG oneBit eqSelf;simp [noAll]) ih ax)
  · exact .inr (.inl (holdsMonoEarlier _ _ _ _ (by unfold accG oneBit leGuard eqSelf;simp [noAll]) ih a))
  · exact .inr (.inr (.inl (holdsMonoEarlier _ _ _ _ (by unfold logicalCutG oneBit eqSelf;simp [noAll]) ih c)))
  · exact .inr (.inr (.inr (.inl (holdsMonoEarlier _ _ _ _ (by unfold logicalInversionG oneBit eqSelf;simp [noAll]) ih i))))
  · exact .inr (.inr (.inr (.inr (.inl (holdsMonoEarlier _ _ _ _ (by unfold logicalReductionG oneBit eqSelf;simp [noAll]) ih r)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl (holdsMonoEarlier _ _ _ _ (by unfold logicalEliminationG eqSelf;simp [noAll]) ih e))))))
  · simp only [checkedLeafG,holdsM,oneBit] at l ⊢
    right;right;right;right;right;right
    refine ⟨l.1,?_⟩
    unfold at1 at l ⊢
    simp only [constE] at l ⊢
    exact h q l.2

#print axioms properCoreMono
end PALogic.Spec.PA.Signed.Preproof

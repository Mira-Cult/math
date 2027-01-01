import OrdinalAnalysisAdaptersPAClockReflection436.StepDownReceipts
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.StepDown
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows Aperture.PRA.Packed.Course
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
def weakM (a b:M):Prop:=a=b∨lessM a b=O
theorem weakTrans {a b c:M}(h:weakM a b)(q:weakM b c):weakM a c:=by
  rcases h with e|e
  · rwa [e]
  · rcases q with f|f
    · rw [←f];exact .inr e
    · exact .inr (lessTrans _ _ _ e f)
def orderCheck : PR 1:=eqIf (one stepAcceptPR (.proj 0)) (constant 1)
  (eqIf bottomP topP (constant 1) (two rawLess bottomP topP)) (constant 1)
theorem orderCheckExact (p:M):at1 orderCheck p=O↔stepAccept p→weakM (bottomM p) (topM p) := by
  unfold orderCheck at1
  simp only [eqIfE',twoE,oneE,Equations.proj,constE]
  change (if stepAccept p then if bottomM p=topM p then O else lessM (bottomM p) (topM p) else O)=O ↔ _
  unfold weakM
  by_cases h:stepAccept p <;> by_cases e:bottomM p=topM p <;> simp [h,e]
theorem stepOrder (p:M)(h:stepAccept p):weakM (bottomM p) (topM p) := by
  have all:∀ p:M,at1 orderCheck p=O := by
    apply strongBool1
    intro p ih
    apply (orderCheckExact _).mpr
    intro hp
    obtain ⟨_,_,rules⟩:=(stepLocal p).mp hp
    rcases rules with fund|comp|pref|omega
    · rw [fund.2]
      by_cases e:topM p=Z
      · exact .inl (by rw [e,fundZero])
      · exact .inr (fundDrop _ _ e)
    · obtain ⟨_,⟨hl,al⟩,⟨hr,ar⟩,ht,hb,hm,_⟩:=comp
      have l:weakM (bottomM (leftM p)) (topM (leftM p)):=(orderCheckExact _).mp (ih _ hl) al
      have r:weakM (bottomM (rightM p)) (topM (rightM p)):=(orderCheckExact _).mp (ih _ hr) ar
      rw [hm] at l
      rw [ht,hb]
      exact weakTrans r l
    · obtain ⟨_,⟨hl,al⟩,ht,hb,_⟩:=pref
      rcases (orderCheckExact _).mp (ih _ hl) al with e|lt
      · exact .inl (by rw [ht,hb,e])
      · exact .inr (by rw [ht,hb];exact appendLess _ _ _ lt)
    · obtain ⟨_,⟨hl,al⟩,ht,hb,_⟩:=omega
      rcases (orderCheckExact _).mp (ih _ hl) al with e|lt
      · exact .inl (by rw [ht,hb,e])
      · exact .inr (by rw [ht,hb];exact headLower _ _ _ _ lt)
  exact (orderCheckExact _).mp (all p) h
#print axioms stepOrder
end Aperture.PRA.LiteralDiagonal.StepDown

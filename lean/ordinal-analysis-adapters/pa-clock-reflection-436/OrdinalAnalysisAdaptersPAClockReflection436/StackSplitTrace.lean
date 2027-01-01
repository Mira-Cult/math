import OrdinalAnalysisAdaptersPAClockReflection436.StackSubtrace
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace Aperture.PRA.LiteralDiagonal.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Course Aperture.PRA.Packed.Rows
open Aperture.Bridge Aperture.Code
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Coded OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Bounded stopping-time selection for the actual stack. It counts
only ticks whose predecessor state has a nonempty stack. -/
def stopTimePR : PR 2 := .recN .zero
  (chooseZero (one first (two runStatePR (.proj 1) (.proj 2))) (.proj 0) (inc (.proj 0)))
def stopTime (t s:M):M:=at2 stopTimePR t s
theorem stopTimeZero (s:M):stopTime Z s=Z := by
  unfold stopTime at2 stopTimePR
  rw [Equations.recZ,Equations.zero]
theorem stopTimeSucc (t s:M):stopTime (S t) s=
    if F (runState t s)=Z then stopTime t s else S (stopTime t s) := by
  unfold stopTime at2 stopTimePR
  rw [Equations.recS,chooseE,oneE,twoE]
  simp only [Equations.proj,fE,incE]
  change cond (F (runState t s)) _ _=_
  by_cases e:F (runState t s)=Z
  · rw [ite_eq_left e,e,condZ];rfl
  · rw [ite_eq_right e,condNZ e];rfl
theorem stopTimeSpec (t s:M):
    stopTime t s≤ₚt ∧ runState (stopTime t s) s=runState t s ∧
      (F (runState t s)≠Z → stopTime t s=t) := by
  apply Model.induction (fun t=>stopTime t s≤ₚt ∧ runState (stopTime t s) s=runState t s ∧
      (F (runState t s)≠Z → stopTime t s=t))
    (by unfold stopTime runState;pra_matrix) ?_ ?_ t
  · rw [stopTimeZero];exact ⟨leZ _,rfl,fun _=>rfl⟩
  · intro i ih
    rw [stopTimeSucc]
    by_cases e:F (runState i s)=Z
    · rw [ite_eq_left e,runStateSucc,moveEmptyModel _ e]
      exact ⟨leTrans ih.1 (leStep _),ih.2.1,fun h=>False.elim (h e)⟩
    · rw [ite_eq_right e,ih.2.2 e]
      exact ⟨leR _,rfl,fun _=>rfl⟩

theorem stopTimeTail (t s r:M):runState (stopTime t s) (withTail s r)=withTail (runState t s) r := by
  apply Model.induction (fun t=>runState (stopTime t s) (withTail s r)=withTail (runState t s) r)
    (by unfold stopTime runState withTail;pra_matrix)
  · rw [stopTimeZero,runStateZero,runStateZero]
  · intro i ih
    rw [stopTimeSucc]
    by_cases e:F (runState i s)=Z
    · rw [ite_eq_left e,runStateSucc,moveEmptyModel _ e]
      exact ih
    · rw [ite_eq_right e,runStateSucc,ih,moveWithTail _ _ e,runStateSucc]
theorem runStateAdd (u v s:M):runState (u⊕ₚv) s=runState v (runState u s) := by
  apply Model.induction (fun v=>runState (u⊕ₚv) s=runState v (runState u s))
    (by unfold runState;pra_matrix)
  · rw [addZ,runStateZero]
  · intro i ih;rw [addS,runStateSucc,ih,runStateSucc]

/-- A terminal run of a concatenated stack splits effectively into
terminal prefix and suffix runs, with exact intermediate value and
remaining time. -/
theorem splitTerminal (t s r:M)(h:F (runState t (withTail s r))=Z):
    let k:=stopTime t s
    let y:=G (runState t s)
    k≤ₚt ∧ F (runState k s)=Z ∧
      runState t (withTail s r)=runState (t⊖ₚk) (pairN r y) := by
  dsimp only
  have hs:=prefixHalts t s r h
  have spec:=stopTimeSpec t s
  refine ⟨spec.1,by rw [spec.2.1,hs],?_⟩
  have eq:stopTime t s ⊕ₚ (t⊖ₚstopTime t s)=t:=invSub _ _ spec.1
  rw [←eq,runStateAdd,stopTimeTail]
  unfold withTail
  rw [hs,appendZero]
  -- right side arithmetic difference uses original t, not rewritten t
  rw [eq]
#print axioms stopTimeSpec
#print axioms stopTimeTail
#print axioms splitTerminal
end Aperture.PRA.LiteralDiagonal.Model

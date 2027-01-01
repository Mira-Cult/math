import OrdinalAnalysisAdaptersBuchholzPi11Proof436.RuntimeConstructors
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.PRA.ParameterFreePathModel Aperture.KB
open ParameterFreeReaders.Numeric
attribute [local instance] Classical.propDecidable
variable {B : Bank}

def ClosureReady (history : PR 2) (op : PR 3) (i : Nat) (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) :=
    ∀ Γ u d,PRAReady history op d→PRAReady history op (hB Γ u d)

namespace PRAReady
theorem appEvalBack (history : PR 2) (op : PR 3) (i f x : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.appEvalBack history op i f x hB hi e k q) := by
  unfold Closure.appEvalBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν c d l hg h1 h2
    have hq := hg _ List.mem_cons_self
    rw [argFrameEq] at hq
    have hq := (constructorGuardModel history op 1 3 [.num x,e,k] rfl q ν).mp hq
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at h1 ⊢ hq
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil,numeralPackM] at h1
    rw [directEvalM] at h1 ⊢
    rw [directStepM,h1,appEvalRM] at h2
    rw [hq]
    by_cases h:l=Z
    · rw [ite_eq_left h] at h2
      exact (Equations.inj _ _ h2).symm
    · rw [ite_eq_right h] at h2
      exact False.elim (Equations.nz d h2.symm)

theorem appArgBack (history : PR 2) (op : PR 3) (i x : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (v e k q b : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.appArgBack history op i x hB hi v e k q b) := by
  unfold Closure.appArgBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν c d l hg h1 h2
    have hq := hg _ List.mem_cons_self
    have hb := hg _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [argFrameEq] at hq
    rw [fnFrameEq] at hb
    have hq := (constructorGuardModel history op 1 3 [.num x,e,k] rfl q ν).mp hq
    have hb := (constructorGuardModel history op 2 2 [v,k] rfl b ν).mp hb
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hq hb h1 ⊢
    rw [directRetM,hq] at h1
    rw [directStepM,h1,appArgRM] at h2
    rw [directEvalM,hb]
    by_cases h:l=Z
    · rw [ite_eq_left h] at h2
      exact (Equations.inj _ _ h2).symm
    · rw [ite_eq_right h] at h2
      exact False.elim (Equations.nz d h2.symm)

theorem appFnBack (history : PR 2) (op : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (v a k b : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.appFnBack history op i hB hi v a k b) := by
  unfold Closure.appFnBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν c d l hg h1 h2
    have hb := hg _ List.mem_cons_self
    rw [fnFrameEq] at hb
    have hb := (constructorGuardModel history op 2 2 [v,k] rfl b ν).mp hb
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hb h1 ⊢
    rw [directRetM,hb] at h1
    rw [directStepM,h1,appFnRM] at h2
    rw [directCallM]
    by_cases h:l=Z
    · rw [ite_eq_left h] at h2
      exact (Equations.inj _ _ h2).symm
    · rw [ite_eq_right h] at h2
      exact False.elim (Equations.nz d h2.symm)

#print axioms appEvalBack
#print axioms appArgBack
#print axioms appFnBack
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates

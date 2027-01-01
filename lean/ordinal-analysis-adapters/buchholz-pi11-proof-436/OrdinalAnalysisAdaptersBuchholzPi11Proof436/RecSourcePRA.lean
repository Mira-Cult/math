import OrdinalAnalysisAdaptersBuchholzPi11Proof436.MoreRuntimeSourcePRA
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel Aperture.KB
open ParameterFreeReaders.Numeric
attribute [local instance] Classical.propDecidable
variable {B : Bank}
namespace PRAReady

theorem recZBack (history : PR 2) (op : PR 3) (i s : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (v n e k r b : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.recZBack history op i s hB hi v n e k r b) := by
  unfold Closure.recZBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hr := (constructorGuardModel history op 5 4 [n,.num s,e,k] rfl r ν).mp (hg _ List.mem_cons_self)
    have hb := (constructorGuardModel history op 6 3 [n,v,k] rfl b ν).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM,modelNTermSucc] at hr hb h1 ⊢
    rw [directRetM,hr] at h1
    rw [directStepM,h1,recZRM] at h2
    rw [directEvalM,hb]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem recSBack (history : PR 2) (op : PR 3) (i  : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (f n z k b : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.recSBack history op i  hB hi f n z k b) := by
  unfold Closure.recSBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hb := (constructorGuardModel history op 6 3 [n,z,k] rfl b ν).mp (hg _ List.mem_cons_self)
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM,modelNTermSucc] at hb h1 ⊢
    rw [directRetM,hb] at h1
    rw [directStepM,h1,recSRM] at h2
    rw [directLoopM]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem loopSuccBack (history : PR 2) (op : PR 3) (i  : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (j n z f k v a : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.loopSuccBack history op i  hB hi j n z f k v a) := by
  unfold Closure.loopSuccBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hv := (constructorGuardModel history op 0 1 [j] rfl v ν).mp (hg _ List.mem_cons_self)
    have ha := (constructorGuardModel history op 7 5 [j,n,z,f,k] rfl a ν).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM,modelNTermSucc] at hv ha h1 ⊢
    rw [directLoopM] at h1
    rw [directStepM,h1,loopSuccRM] at h2
    rw [directCallM,hv,ha]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem recAtBack (history : PR 2) (op : PR 3) (i  : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (g j n z f k a b : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.recAtBack history op i  hB hi g j n z f k a b) := by
  unfold Closure.recAtBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have ha := (constructorGuardModel history op 7 5 [j,n,z,f,k] rfl a ν).mp (hg _ List.mem_cons_self)
    have hb := (constructorGuardModel history op 8 4 [j,n,f,k] rfl b ν).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM,modelNTermSucc] at ha hb h1 ⊢
    rw [directRetM,ha] at h1
    rw [directStepM,h1,recAtRM] at h2
    rw [directCallM,hb]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem recNextBack (history : PR 2) (op : PR 3) (i  : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (z j n f k b : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.recNextBack history op i  hB hi z j n f k b) := by
  unfold Closure.recNextBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hb := (constructorGuardModel history op 8 4 [j,n,f,k] rfl b ν).mp (hg _ List.mem_cons_self)
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM,modelNTermSucc] at hb h1 ⊢
    rw [directRetM,hb] at h1
    rw [directStepM,h1,recNextRM] at h2
    rw [directLoopM]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

#print axioms recNextBack
#print axioms loopSuccBack
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates

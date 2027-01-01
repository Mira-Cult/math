import OrdinalAnalysisAdaptersBuchholzPi11Proof436.AppSourcePRA
import ParameterFreeReadersCoding.VirtualReaderClosureFunctions
import ParameterFreeReadersCoding.VirtualReaderClosureRecursion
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

theorem genEvalBack (history : PR 2) (op : PR 3) (i t : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.genEvalBack history op i t hB hi e k v) := by
  unfold Closure.genEvalBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hv := hg _ List.mem_cons_self
    have eq : polyValuePR=constructorPR 2 2 := rfl
    rw [eq] at hv
    have hv := (constructorGuardModel history op 2 2 [.num t,e] rfl v ν).mp hv
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hv h1 ⊢
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil] at h1
    rw [directEvalM] at h1
    rw [directStepM,h1,genEvalRM] at h2
    rw [directRetM,hv]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem specEvalBack (history : PR 2) (op : PR 3) (i t : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.specEvalBack history op i t hB hi e k q) := by
  unfold Closure.specEvalBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hq := hg _ List.mem_cons_self
    have eq : openFramePR=constructorPR 3 1 := rfl
    rw [eq] at hq
    have hq := (constructorGuardModel history op 3 1 [k] rfl q ν).mp hq
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hq h1 ⊢
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil] at h1
    rw [directEvalM] at h1
    rw [directStepM,h1,specEvalRM] at h2
    rw [directEvalM,hq]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem openReturnBack (history : PR 2) (op : PR 3) (i  : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (v k q : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.openReturnBack history op i  hB hi v k q) := by
  unfold Closure.openReturnBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hq := hg _ List.mem_cons_self
    have eq : openFramePR=constructorPR 3 1 := rfl
    rw [eq] at hq
    have hq := (constructorGuardModel history op 3 1 [k] rfl q ν).mp hq
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hq h1 ⊢
    rw [directRetM,hq] at h1
    rw [directStepM,h1,openReturnRM] at h2
    rw [directOpenM]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem lamEvalBack (history : PR 2) (op : PR 3) (i t : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.lamEvalBack history op i t hB hi e k v) := by
  unfold Closure.lamEvalBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hv := hg _ List.mem_cons_self
    have eq : lamValuePR=constructorPR 1 2 := rfl
    rw [eq] at hv
    have hv := (constructorGuardModel history op 1 2 [.num t,e] rfl v ν).mp hv
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hv h1 ⊢
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil] at h1
    rw [directEvalM] at h1
    rw [directStepM,h1,lamEvalRM] at h2
    rw [directRetM,hv]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem lamCallBack (history : PR 2) (op : PR 3) (i t : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e v a k e' : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.lamCallBack history op i t hB hi e v a k e') := by
  unfold Closure.lamCallBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hv := hg _ List.mem_cons_self
    have eq : lamValuePR=constructorPR 1 2 := rfl
    rw [eq] at hv
    have hv := (constructorGuardModel history op 1 2 [.num t,e] rfl v ν).mp hv
    have he := hg _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have he := (envConsGraphM history op a e e' ν).mp he
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hv he h1 ⊢
    rw [directCallM,hv] at h1
    rw [directStepM,h1,lamCallRM] at h2
    rw [directEvalM,he]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem varBack (history : PR 2) (op : PR 3) (i j : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.varBack history op i j hB hi e k v) := by
  unfold Closure.varBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hv := hg _ List.mem_cons_self
    have hv := (envLookupGraphM history op j e v ν).mp hv
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hv h1 ⊢
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil] at h1
    rw [directEvalM] at h1
    rw [directStepM,h1] at h2
    rw [directRetM,hv]
    exact varEvalRM op _ _ _ _ _ h2

theorem primEvalBack (history : PR 2) (op : PR 3) (i c t u : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.primEvalBack history op i c t u hB hi e k q) := by
  unfold Closure.primEvalBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hq := hg _ List.mem_cons_self
    have eq : primLFramePR=constructorPR 9 4 := rfl
    rw [eq] at hq
    have hq := (constructorGuardModel history op 9 4 [.num c,.num u,e,k] rfl q ν).mp hq
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hq h1 ⊢
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil] at h1
    rw [directEvalM] at h1
    rw [directStepM,h1,primEvalRM] at h2
    rw [directEvalM,hq]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem recEvalBack (history : PR 2) (op : PR 3) (i n z s : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.recEvalBack history op i n z s hB hi e k q) := by
  unfold Closure.recEvalBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hq := hg _ List.mem_cons_self
    have hq := (constructorGuardModel history op 4 4 [.num z,.num s,e,k] rfl q ν).mp hq
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hq h1 ⊢
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil] at h1
    rw [directEvalM] at h1
    rw [directStepM,h1,recEvalRM] at h2
    rw [directEvalM,hq]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

theorem recNBack (history : PR 2) (op : PR 3) (i z s : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (v n e k q r : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.recNBack history op i z s hB hi v n e k q r) := by
  unfold Closure.recNBack
  apply guardedRosterOf
  · exact hc
  · apply guardedStepClauseOfModel
    intro M _ _ ν x0 d l hg h1 h2
    have hq := hg _ List.mem_cons_self
    have hq := (constructorGuardModel history op 4 4 [.num z,.num s,e,k] rfl q ν).mp hq
    have hv := hg _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have hv := (constructorGuardModel history op 0 1 [n] rfl v ν).mp hv
    have hr := hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    have hr := (constructorGuardModel history op 5 4 [n,.num s,e,k] rfl r ν).mp hr
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at hq hv hr h1 ⊢
    rw [directRetM,hq,hv] at h1
    rw [directStepM,h1,recNRM] at h2
    rw [directEvalM,hr]
    split at h2
    · exact (Equations.inj _ _ h2).symm
    · exact False.elim (Equations.nz d h2.symm)

#print axioms openReturnBack
#print axioms recNBack
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates

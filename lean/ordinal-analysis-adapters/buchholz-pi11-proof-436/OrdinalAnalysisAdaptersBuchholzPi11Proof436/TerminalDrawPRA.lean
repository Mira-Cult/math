import OrdinalAnalysisAdaptersBuchholzPi11Proof436.DrawSourcePRA
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel Aperture.KB
open ParameterFreeReaders.Numeric (field)
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
attribute [local instance] Classical.propDecidable
variable {B : Bank} {truth : Nat→List Nat→Bool}

def terminalStepRoster (step src : Nat) (as : List NTerm) : Sequent :=
    [.arith step [.var 0,.var 2,.var 1] false,.arith src (guardedShift as++[.var 2]) false]

theorem terminalRosterOf (i step src : Nat) (as : List NTerm)
    (hB : ConfigClosureRule B truth i step) (hi : i<B.operators.length)
    (h : ∀ env c d l,truth src (as.map (NTerm.eval env)++[c])=true→truth step [d,c,l]≠true)
    (history : PR 2) (op : PR 3)
    (hc : ∀ Γ u d,PRAReady history op d→PRAReady history op (hB Γ u d))
    (hClause : ClauseProof history op (terminalStepRoster step src as)) :
    PRAReady history op (Closure.terminalGraph i step src as hB hi h) := by
  unfold Closure.terminalGraph
  apply PRAReady.all
  apply PRAReady.mergeDisj
  apply hc
  apply PRAReady.all
  apply PRAReady.all
  apply PRAReady.mergeDisj
  all_goals (repeat' first
    | assumption
    | strip_ready_cast
    | apply PRAReady.disj
    | apply PRAReady.weaken
    | apply PRAReady.atomic
    | exact hClause
    | rfl
    | simp only [List.map_nil,List.append_nil,List.map_map,Formula.rename_comp,NTerm.rename_comp,
      Function.comp_def,Formula.rename,Formula.subst,NTerm.rename,argSub,subLift])
  all_goals simp [List.map_map,List.map_cons,List.map_append,Formula.rename,NTerm.rename_comp,Function.comp_def,Nat.succ_eq_add_one]
  all_goals (repeat' first | rfl | apply And.intro | (intro))
  all_goals (rename_i a ha;cases a <;> rfl)

theorem terminalClauseOfModel (history : PR 2) (op : PR 3) (step src : Nat) (as : List NTerm)
    (law : ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M) (c d l : M),
      directModel history op src (termValues ν as++[c])→ ¬directModel history op step [d,c,l]) :
    ClauseProof history op (terminalStepRoster step src as) := by
  apply clauseProofOfModel
  · simp [terminalStepRoster,Formula.arithmeticLiteral]
  · intro M _ _ ν
    by_cases h:(praLiteral history op (.arith src (guardedShift as++[.var 2]) true)).holds ν
    · have hh := (directModelRead history op src _ ν).mp h
      have eq : termValues ν (guardedShift as++[NTerm.var 2])=
          termValues (fun n=>ν (n+3)) as++[ν 2] := by
        unfold termValues
        rw [List.map_append]
        exact congrArg (·++[ν 2]) (termValuesShift ν as)
      rw [eq] at hh
      refine ⟨_,List.mem_cons_self,?_⟩
      have he := law M (fun n=>ν (n+3)) (ν 2) (ν 0) (ν 1) hh
      exact fun hp=>he ((directModelRead history op step [.var 0,.var 2,.var 1] ν).mp hp)
    · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,h⟩

namespace PRAReady

theorem terminalDone (history : PR 2) (op : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history op) i stepSymbol) (hi : i<B.operators.length) (v : NTerm)
    (hc : ClosureReady history op i hB) :
    PRAReady history op (Closure.terminalDone history op i hB hi v) := by
  unfold Closure.terminalDone
  refine terminalRosterOf i stepSymbol 7 [v,.num (pack [0])] hB hi ?_ history op hc ?_
  · intro env c d l h1 h2
    change runtimeTruth history op 7 [v.eval env,pack [0],c]=true at h1
    rw [truthRet] at h1
    rw [truthStep,h1,terminalRaw] at h2
    omega
  · apply terminalClauseOfModel
    intro M _ _ ν c d l h1 h2
    simp only [termValues,List.map_cons,List.map_nil,List.cons_append,List.nil_append,numeralTermM] at h1
    rw [numeralPackM] at h1
    simp only [List.map_cons,List.map_nil] at h1
    rw [directRetM] at h1
    rw [directStepM,h1,terminalRM] at h2
    exact Equations.nz d h2.symm

theorem retValueClause (history : PR 2) (op : PR 3) (v k c : NTerm) :
    PRAReady history op (Candidates.retValueClause (B:=B) history op v k c) := by
  intro A hA
  have eq : A=[.arith 1 [v] true,.arith 21 [k,c] false,(graphAtom (field 1 (.proj 0 : PR 1)) [c] v).neg] := by
    simpa [Candidates.retValueClause,StandardProof.atomicRoster] using hA
  subst A
  apply arithmeticImpModel history op _ [.arith 21 [k,c] true,graphAtom (field 1 (.proj 0 : PR 1)) [c] v]
    (by trivial) (by simp [Formula.arithmeticLiteral,graphAtom])
  intro M _ _ ν h
  have hR := (directModelRead history op 21 [k,c] ν).mp (h _ List.mem_cons_self)
  have hv := (graphAtomModel history op (field 1 (.proj 0 : PR 1)) [c] rfl v ν).mp (h _ (by simp))
  rw [fieldM,Equations.proj,modelValuationCons] at hv
  change (praNTerm v).val ν=slot (modelNumeral 1) ((praNTerm c).val ν) at hv
  have hR := (directNumReturnM history op ((praNTerm k).val ν) ((praNTerm c).val ν)).mp hR
  apply (numeralAtomModel history op v ν).mpr
  rw [hv]
  exact hR.2

theorem retGraphClause (history : PR 2) (op : PR 3) (v k c : NTerm) :
    PRAReady history op (Candidates.retGraphClause (B:=B) history op v k c) := by
  intro A hA
  have eq : A=[.arith 7 [v,k,c] true,.arith 21 [k,c] false,(graphAtom (field 1 (.proj 0 : PR 1)) [c] v).neg] := by
    simpa [Candidates.retGraphClause,StandardProof.atomicRoster] using hA
  subst A
  apply arithmeticImpModel history op _ [.arith 21 [k,c] true,graphAtom (field 1 (.proj 0 : PR 1)) [c] v]
    (by trivial) (by simp [Formula.arithmeticLiteral,graphAtom])
  intro M _ _ ν h
  have hR := (directModelRead history op 21 [k,c] ν).mp (h _ List.mem_cons_self)
  have hv := (graphAtomModel history op (field 1 (.proj 0 : PR 1)) [c] rfl v ν).mp (h _ (by simp))
  rw [fieldM,Equations.proj,modelValuationCons] at hv
  change (praNTerm v).val ν=slot (modelNumeral 1) ((praNTerm c).val ν) at hv
  have hR := (directNumReturnM history op ((praNTerm k).val ν) ((praNTerm c).val ν)).mp hR
  apply (retAtomModel history op v k c ν).mpr
  rw [hv]
  exact hR.1
#print axioms terminalDone
#print axioms retGraphClause
end PRAReady
end ParameterFreeReaders.Buchholz.ID.Candidates

import ParameterFreeReadersCoding.OracleEntryTotal
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (inst2 shiftAssignment shiftPredRename paramSubstComp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def analyticEntryTemplate (eq oracle : Nat) (W F : Formula) : Formula :=
  analyticEntry eq oracle W.shiftParams.shiftParams F (.var 1) (.var 0)

theorem analyticEntryInst (eq oracle : Nat) (W F : Formula) (k z : NTerm) (ρ : Nat→NTerm) :
    inst2 (analyticEntryTemplate eq oracle W F) z k ρ=
      analyticEntry eq oracle (W.subst (subLift ρ)) F k z := by
  unfold inst2 analyticEntryTemplate
  rw [analyticEntrySubst]
  have hW : W.shiftParams.shiftParams.subst (subLift (fun | 0=>z | 1=>k | i+2=>ρ i))=W.subst (subLift ρ) := by
    simp only [Formula.shiftParams,shiftPredRename]
    change Candidates.paramSubst (Candidates.shiftPred (Candidates.shiftPred W)) (fun | 0=>z | 1=>k | i+2=>ρ i)=_
    unfold Candidates.shiftPred
    rw [paramSubstComp,paramSubstComp]
    rfl
  change analyticEntry eq oracle (W.shiftParams.shiftParams.subst (subLift (fun | 0=>z | 1=>k | i+2=>ρ i))) F k z=analyticEntry eq oracle (W.subst (subLift ρ)) F k z
  rw [hW]

theorem analyticEntryTotalInst (eq oracle : Nat) (W F : Formula) (k : NTerm) (ρ : Nat→NTerm) :
    oracleEntryTotal (analyticEntryTemplate eq oracle W F) k ρ=
      analyticTotalFormula eq oracle (W.subst (subLift ρ)) F k := by
  unfold oracleEntryTotal analyticTotalFormula
  rw [analyticEntryInst]
  have hW : W.subst (subLift (shiftAssignment ρ))=(W.subst (subLift ρ)).shiftParams := by
    rw [Formula.shiftParams,shiftPredRename]
    change Candidates.paramSubst W (shiftAssignment ρ)=Candidates.shiftPred (Candidates.paramSubst W ρ)
    unfold Candidates.shiftPred
    rw [paramSubstComp]
    rfl
  rw [hW]

noncomputable def analyticEntryTotalProof (parity : PRSource.GraphParity truth) (eq oracle : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (W F : Formula) (k : NTerm) (ρ : Nat→NTerm) :
    StandardProof B truth [oracleEntryTotal (analyticEntryTemplate eq oracle W F) k ρ] := by
  rw [analyticEntryTotalInst]
  exact analyticTotal parity eq oracle hEq _ F k

#print axioms analyticEntryTotalProof
end ParameterFreeReaders.Buchholz.ID.ND

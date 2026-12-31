import ParameterFreeReadersCoding.ProofSafetyAlias
import ParameterFreeReadersCoding.ProofSafetySpecialization
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 512
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank}
attribute [local simp] extremeRead extremeShift truePredRead structuredPoly Formula.neg_neg
attribute [local simp] extremePoly extremeWitness truePred falsePred
theorem extremeCompleteCore_safe (history : PR 2) (p : PR 3) (s : RuntimeSymbols) (names ρ : Nat→Formula) (v : NTerm) (allow : Nat→Bool) :
    (extremeCompleteCore (B:=B) history p s names ρ v).leastAllowed allow=true := by
  simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [extremeCompleteCore, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]
  all_goals repeat' first
    | assumption
    | strip_proof_cast
    | apply_proof_safety
    | apply_support_assumption
    | (intro)
    | singleton_roster_eq
    | subst_proof_index
    | constructor
    | split
    | (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at *; subst_vars)
    | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def, StandardProof.leastAllowed, *]
  all_goals first
    | (rw [Formula.rename_as_subst] <;> rfl)
    | (change structuredBad s extremePoly (shiftPred ∘ names) (shiftPred ∘ ρ) (v.rename Nat.succ) extremeWitness=(structuredBad s extremePoly names ρ v extremeWitness).subst shiftNum; rw [structuredBadNumSubst _ extremePoly (by trivial),NTerm.rename_as_subst];rfl)
attribute [simp] extremeCompleteCore_safe
private theorem openAtZeroSafety (s : RuntimeSymbols) (v : NTerm) :
    (openOK s ((v.rename Nat.succ).rename Nat.succ) (.var 0)).at (.var 0)=openOK s (v.rename Nat.succ) (.var 0) := by
  rw [Formula.at,openOK_subst]
  have h (t : NTerm) : (t.rename Nat.succ).subst (argSub (.var 0))=t := by
    rw [NTerm.rename_subst]; exact NTerm.subst_var t
  rw [h]; rfl
theorem extremeSoundCore_safe (history : PR 2) (p : PR 3) (s : RuntimeSymbols) (names ρ : Nat→Formula)
    (v : NTerm) (W : WitnessData) (Q : Formula) (allow : Nat→Bool) :
    (extremeSoundCore (B:=B) history p s names ρ v W Q).leastAllowed allow=true := by
  cases W <;> simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [extremeSoundCore, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]
  all_goals repeat' first
    | assumption
    | strip_proof_cast
    | apply_proof_safety
    | apply_support_assumption
    | (intro)
    | singleton_roster_eq
    | subst_proof_index
    | constructor
    | split
    | (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at *; subst_vars)
    | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def, StandardProof.leastAllowed, *]
  all_goals first
    | exact openAtZeroSafety s v
    | (rw [←extremeRead,←extremeRead,Formula.rename_as_subst,readSubst]; change read (shiftPred (extremePred s)) (v.rename Nat.succ)=_;rw [extremeShift])
attribute [simp] extremeSoundCore_safe
theorem extremeAliasProof_safe (history : PR 2) (p : PR 3) (s : RuntimeSymbols)
    (names : Nat→Formula) (i : Nat) (h : names i=extremePred s) (allow : Nat→Bool) :
    (extremeAliasProof (B:=B) history p s names i h).allowed allow := by
  unfold AliasWitnessProof.allowed extremeAliasProof
  constructor <;> intros
  all_goals repeat' first | strip_proof_cast | apply_proof_safety | rfl | simp [extremeShift, *]
#print axioms extremeAliasProof_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

import ParameterFreeReadersCoding.ProofSafetyEnvironment
import ParameterFreeReadersCoding.AdmissiblePositive
set_option autoImplicit false
set_option maxRecDepth 512
set_option maxHeartbeats 250000
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
variable {B : Bank} {truth : Nat→List Nat→Bool}
set_option linter.unusedSimpArgs false
attribute [local simp] envRosterShift structuredGoodLocal witnessedGoodLocal shiftLocal good_param inst_param envRosterRename entryShiftPred instRename compRename
derive_safety WitnessedSource.fromLocal
attribute [simp] WitnessedSource.fromLocal_safe
derive_safety WitnessedSource.generalize
attribute [simp] WitnessedSource.generalize_safe
derive_safety SourceWith.unrestricted
attribute [simp] SourceWith.unrestricted_safe
derive_safety SourceWith.fixed
attribute [simp] SourceWith.fixed_safe
derive_safety FixedWitnessedSource.admissible
attribute [simp] FixedWitnessedSource.admissible_safe
theorem SourceWith.localComp_safe {M : NameAdmission} {s : RuntimeSymbols}
    {Γ : List NamedTy} (hΓ : ∀ a∈Γ,a.localType) {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : SourceWith M B truth s Γ t a) (names : Nat→Formula) (hn : M.holds names) (ρ : Nat→Formula) (e : NTerm)
    (allow : Nat→Bool) (hd : ∀ names hn ρ e k W,(d names hn ρ e k W).leastAllowed allow=true) :
    (d.localComp hΓ ha names hn ρ e).leastAllowed allow=true := by
  unfold SourceWith.localComp
  apply compIntro_safe
  simp only
  all_goals repeat' first
    | apply_support_assumption
    | strip_proof_cast
    | rfl
    | (rw [envRosterShift _ _ hΓ] <;> rfl)
    | (rw [structuredGoodLocal _ _ ha,witnessedGoodLocal _ _ ha,←shiftLocal _ _ _ _ ha] <;> rfl)
    | (rw [structuredGoodLocal _ _ ha] <;> rfl)
    | (rw [witnessedGoodLocal _ _ ha] <;> rfl)
    | (rw [←localPred_param _ _ _ _ ha, ←good_param, inst_param] <;> rfl)
    | simp only [Formula.neg_neg,←good_param,inst_param,read,shiftPred,Function.comp_def,List.map_map]
attribute [simp] SourceWith.localComp_safe
derive_safety SourceWith.fromLocal
attribute [simp] SourceWith.fromLocal_safe
theorem SourceWith.localCompParams_safe {M : NameAdmission} {s : RuntimeSymbols}
    {Γ : List NamedTy} (hΓ : ∀ a∈Γ,a.localType) {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : SourceWith M B truth s Γ t a) (names : Nat→Formula) (hnames : M.holds names)
    (U : Nat→Formula) (e : NTerm) (ρ : Nat→NTerm) (allow : Nat→Bool)
    (hd : ∀ names hn ρ e k W,(d names hn ρ e k W).leastAllowed allow=true) :
    (d.localCompParams hΓ ha names hnames U e ρ).leastAllowed allow=true := by
  unfold SourceWith.localCompParams
  all_goals repeat' first
    | strip_proof_cast
    | apply SourceWith.localComp_safe
    | assumption
    | rfl
    | (rw [←compParam] <;> rfl)
    | (rw [localPred_param _ _ _ _ ha] <;> rfl)
    | (rw [←envRosterFromParam _ _ hΓ] <;> rfl)
attribute [simp] SourceWith.localCompParams_safe
derive_safety SourceWith.localLam
attribute [simp] SourceWith.localLam_safe
derive_safety SourceWith.localApp
attribute [simp] SourceWith.localApp_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

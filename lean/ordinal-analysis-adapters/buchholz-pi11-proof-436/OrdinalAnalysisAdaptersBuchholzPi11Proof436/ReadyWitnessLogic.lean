import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyLocalFunctions
import ParameterFreeReadersCoding.VirtualReaderClosureWitnesses
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 2048
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
attribute [local simp] envRosterShift structuredGoodLocal witnessedGoodLocal shiftLocal good_param inst_param envRosterRename entryShiftPred instRename compRename
theorem WitnessedSource.fromLocal_ready {B : Bank} {truth : Nat→List Nat→Bool} {s : RuntimeSymbols}
    {Γ : List NamedTy} {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : ∀ names ρ e, ND.Derives B truth (envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (comp s (localPred s names ρ a) (.num t) e NTerm.var))
    (history : PR 2) (op : PR 3) (hd : ∀ names ρ e,PRAReady history op (d names ρ e)) :
    ∀ names ρ e k W,PRAReady history op (WitnessedSource.fromLocal ha d names ρ e k W) := by
  intro names ρ e k W
  unfold WitnessedSource.fromLocal
  all_goals (repeat' first
    | assumption
    | strip_ready_id
    | strip_ready_cast
    | apply_proof_ready
    | apply_ready_assumption
    | rfl
    | simp [structuredGoodLocal _ _ ha,witnessedGoodLocal _ _ ha])

derive_ready WitnessedSource.generalize
derive_ready SourceWith.unrestricted
derive_ready SourceWith.fixed
derive_ready FixedWitnessedSource.admissible
theorem SourceWith.fromLocal_ready {B : Bank} {truth : Nat→List Nat→Bool} {M : NameAdmission} {s : RuntimeSymbols}
    {Γ : List NamedTy} {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : ∀ names, M.holds names → ∀ ρ e, ND.Derives B truth (envRoster (Γ.map (localPred s names ρ)) e NTerm.var)
      (comp s (localPred s names ρ a) (.num t) e NTerm.var))
    (history : PR 2) (op : PR 3) (hd : ∀ names hn ρ e,PRAReady history op (d names hn ρ e)) :
    ∀ names hn ρ e k W,PRAReady history op (SourceWith.fromLocal ha d names hn ρ e k W) := by
  intro names hn ρ e k W
  unfold SourceWith.fromLocal
  all_goals (repeat' first
    | assumption
    | strip_ready_id
    | strip_ready_cast
    | apply_proof_ready
    | apply_ready_assumption
    | rfl
    | simp [structuredGoodLocal _ _ ha,witnessedGoodLocal _ _ ha])

variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem SourceWith.localComp_ready {M : NameAdmission} {s : RuntimeSymbols}
    {Γ : List NamedTy} (hΓ : ∀ a∈Γ,a.localType) {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : SourceWith M B truth s Γ t a) (names : Nat→Formula) (hn : M.holds names) (ρ : Nat→Formula) (e : NTerm)
    (history : PR 2) (op : PR 3) (hd : ∀ names hn ρ e k W,PRAReady history op (d names hn ρ e k W)) :
    PRAReady history op (d.localComp hΓ ha names hn ρ e) := by
  unfold SourceWith.localComp
  apply compIntro_ready
  simp only
  all_goals repeat' first
    | apply_ready_assumption
    | strip_ready_id
    | strip_ready_cast
    | rfl
    | (rw [envRosterShift _ _ hΓ] <;> rfl)
    | (rw [structuredGoodLocal _ _ ha,witnessedGoodLocal _ _ ha,←shiftLocal _ _ _ _ ha] <;> rfl)
    | (rw [structuredGoodLocal _ _ ha] <;> rfl)
    | (rw [witnessedGoodLocal _ _ ha] <;> rfl)
    | (rw [←localPred_param _ _ _ _ ha, ←good_param, inst_param] <;> rfl)
    | simp only [Formula.neg_neg,←good_param,inst_param,read,shiftPred,Function.comp_def,List.map_map]

theorem SourceWith.localCompParams_ready {M : NameAdmission} {s : RuntimeSymbols}
    {Γ : List NamedTy} (hΓ : ∀ a∈Γ,a.localType) {t : Nat} {a : NamedTy} (ha : a.localType)
    (d : SourceWith M B truth s Γ t a) (names : Nat→Formula) (hnames : M.holds names)
    (U : Nat→Formula) (e : NTerm) (ρ : Nat→NTerm) (history : PR 2) (op : PR 3)
    (hd : ∀ names hn ρ e k W,PRAReady history op (d names hn ρ e k W)) :
    PRAReady history op (d.localCompParams hΓ ha names hnames U e ρ) := by
  unfold SourceWith.localCompParams
  all_goals repeat' first
    | strip_ready_id
    | strip_ready_cast
    | apply SourceWith.localComp_ready
    | assumption
    | rfl
    | (rw [←compParam] <;> rfl)
    | (rw [localPred_param _ _ _ _ ha] <;> rfl)
    | (rw [←envRosterFromParam _ _ hΓ] <;> rfl)
#print axioms SourceWith.localComp_ready
#print axioms SourceWith.localCompParams_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

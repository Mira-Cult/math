import ParameterFreeReadersCoding.ProofSafetySpecialization
import ParameterFreeReadersCoding.AdmissibleGen
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
variable {B : Bank}
private theorem envRosterNegShift (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ))) (e.rename Nat.succ) NTerm.var).map Formula.neg=
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>(x.rename Nat.succ).neg) := by
  rw [←envRosterShift s Γ hΓ names ρ e,List.map_map]
  rfl
attribute [local simp] envRosterNegShift genEnvPreds structuredGoodRename envRosterShift PRSource.graphRename PRSource.graphBody retOK_rename evalRenameSafety
attribute [local simp] NamedTy.general
private theorem genEnvNegSafety (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (N R : Nat→Formula) (U : Formula) (e : NTerm) :
    (envRoster (Γ.map (fun a=>localPred s N (extendAssignment U R) (a.rename Nat.succ))) e NTerm.var).map Formula.neg =
      (envRoster (Γ.map (localPred s N R)) e NTerm.var).map Formula.neg := by
  have h := genEnvPreds s Γ hΓ N R U
  rw [List.map_map] at h
  exact congrArg (fun Ps=>(envRoster Ps e NTerm.var).map Formula.neg) h
theorem genBadElimWith_safe {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (C : NamedTy) (_hc : C.general)
    (sub : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) (Γ.map (NamedTy.rename Nat.succ)) t C)
    (names : Nat→Formula) (hnames : M.holds names) (ρ : Nat→Formula) (e v : NTerm) (W : WitnessData) (Q : Formula)
    (allow : Nat→Bool) (hs : ∀ N hn R e k W,(sub N hn R e k W).leastAllowed allow=true) :
    (genBadElimWith history p i t Γ hΓ C _hc sub names hnames ρ e v W Q).leastAllowed allow=true := by
  cases W <;> simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [genBadElimWith, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]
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
    | exact envRosterNegShift (codedRuntimeSymbols i) Γ hΓ names ρ e
    | (rw [structuredPoly])
    | (apply genEnvNegSafety; exact hΓ)
    | rfl
attribute [simp] genBadElimWith_safe
theorem SourceWith.gen_safe {B : Bank} {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy)
    (hΓ : ∀ a∈Γ,a.localType) (C : NamedTy) (hc : C.general)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) (Γ.map (NamedTy.rename Nat.succ)) t C)
    (allow : Nat→Bool) (hs : ∀ N hn R e k W,(sub N hn R e k W).leastAllowed allow=true)
    (names : Nat→Formula) (hn : M.holds names) (ρ : Nat→Formula) (e k : NTerm) (W : WitnessData) :
    (SourceWith.gen history p i t Γ hΓ C hc hB hi sub names hn ρ e k W).leastAllowed allow=true := by
  simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [SourceWith.gen, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]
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
    | (simp only [List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] at *; subst_vars)
    | simp [Formula.neg_neg,Formula.neg_subst,Formula.neg_rename,List.map_map,Function.comp_def,StandardProof.leastAllowed, *]
  all_goals first
    | exact congrArg Formula.neg (structuredGoodRename (codedRuntimeSymbols i) (.all C) hc names ρ k W).symm
    | exact envRosterNegShift (codedRuntimeSymbols i) Γ hΓ names ρ e
attribute [simp] SourceWith.gen_safe
#print axioms genBadElimWith_safe
#print axioms SourceWith.gen_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

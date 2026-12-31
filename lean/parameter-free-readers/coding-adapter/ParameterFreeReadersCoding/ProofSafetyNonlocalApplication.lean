import ParameterFreeReadersCoding.ProofSafetySpecialization
import ParameterFreeReadersCoding.ProofSafetyArgumentWitness
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 300000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
attribute [local simp] envRosterShift structuredGoodRename instRename compRename PRSource.graphRename PRSource.graphBody retOK_rename evalRenameSafety
attribute [local simp] structuredGoodLocal witnessedGoodLocal shiftLocal structuredGoodAt structuredPoly polyBodyAt structuredArr arrBodyAAt arrBodyKAt
attribute [local simp] readSingleton singletonShift localReadGood localReadShift compShiftPred
private theorem envRosterNegShiftApp (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ))) (e.rename Nat.succ) NTerm.var).map Formula.neg=
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>(x.rename Nat.succ).neg) := by
  rw [←envRosterShift s Γ hΓ names ρ e,List.map_map]
  rfl
theorem SourceWith.appNonlocal_safe {B : Bank} {M : NameAdmission} (history : PR 2) (p : PR 3) (i f x : Nat) (Γ : List NamedTy)
    (hΓ : ∀ a∈Γ,a.localType) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hn : ¬(NamedTy.arr A C).localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (df : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ f (.arr A C))
    (dx : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ x A)
    (allow : Nat→Bool) (hf : ∀ N hn R e k W,(df N hn R e k W).leastAllowed allow=true)
    (hx : ∀ N hn R e k W,(dx N hn R e k W).leastAllowed allow=true)
    (names : Nat→Formula) (hnames : M.holds names) (ρ : Nat→Formula) (e k : NTerm) (W : WitnessData) :
    (SourceWith.appNonlocal history p i f x Γ hΓ A C ha hc hn hB hi df dx names hnames ρ e k W).leastAllowed allow=true := by
  simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [SourceWith.appNonlocal, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]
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
    | exact congrArg Formula.neg (structuredGoodRename (codedRuntimeSymbols i) C hc names ρ k W).symm
    | exact envRosterNegShiftApp (codedRuntimeSymbols i) Γ hΓ names ρ e
attribute [simp] SourceWith.appNonlocal_safe
#print axioms SourceWith.appNonlocal_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

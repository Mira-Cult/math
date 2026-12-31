import ParameterFreeReadersCoding.ProofSafetySourceWith
import ParameterFreeReadersCoding.ProofSafetyPositiveWitness
import ParameterFreeReadersCoding.AdmissiblePositive
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 300000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
attribute [local simp] envRosterShift structuredGoodRename instRename compRename PRSource.graphRename PRSource.graphBody retOK_rename evalRenameSafety
attribute [local simp] structuredGoodLocal witnessedGoodLocal shiftLocal structuredGoodAt structuredPoly polyBodyAt structuredArr arrBodyAAt arrBodyKAt
attribute [local simp] readSingleton singletonShift localReadGood localReadShift compShiftPred
@[local simp] theorem envRosterShiftExpanded (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    envRoster (Γ.map (localPred s names ρ)) e (fun i=>NTerm.rename Nat.succ (NTerm.var i))=
      envRoster (Γ.map (localPred s (fun i=>shiftPred (names i)) (fun i=>shiftPred (ρ i)))) e NTerm.var :=
  envRosterFromShift s Γ hΓ 0 names ρ e
@[local simp] theorem envRosterNegShiftSafety (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (fun i=>shiftPred (names i)) (fun i=>shiftPred (ρ i)))) (e.rename Nat.succ) NTerm.var).map Formula.neg=
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>(x.rename Nat.succ).neg) := by
  change (envRoster (Γ.map (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ))) (e.rename Nat.succ) NTerm.var).map Formula.neg=_
  rw [←envRosterShift s Γ hΓ names ρ e,List.map_map]
  rfl
attribute [local simp] NamedTy.general
@[local simp] theorem instantiatedGoodRenameSafety (s : RuntimeSymbols) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    (structuredGood s (C.instantiate D) names ρ k W).rename Nat.succ=
      structuredGood s (C.instantiate D) (shiftPred ∘ names) (shiftPred ∘ ρ) (k.rename Nat.succ) W.shiftFamily :=
    structuredGoodRename s _ (instantiatedGeneral C D hc hd) names ρ k W
derive_safety usePolyShape
attribute [simp] usePolyShape_safe
derive_safety useLamShape
attribute [simp] useLamShape_safe
theorem SourceWith.spec_safe {B : Bank} {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy)
    (hΓ : ∀ a∈Γ,a.localType) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) Γ t (.all C))
    (allow : Nat→Bool) (hs : ∀ N hn R e k W,(sub N hn R e k W).leastAllowed allow=true)
    (names : Nat→Formula) (hn : M.holds names) (ρ : Nat→Formula) (e k : NTerm) (W : WitnessData) :
    (SourceWith.spec history p i t Γ hΓ C D hc hd hB hi sub names hn ρ e k W).leastAllowed allow=true := by
  simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [SourceWith.spec, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]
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
    | exact congrArg Formula.neg (instantiatedGoodRenameSafety (codedRuntimeSymbols i) C D hc hd names ρ k W).symm
    | exact envRosterNegShiftSafety (codedRuntimeSymbols i) Γ hΓ names ρ e
attribute [simp] SourceWith.spec_safe
#print axioms SourceWith.spec_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyNonlocalSpec
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveCases
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option warning.simp.otherHead false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
attribute [local simp] envRosterShift structuredGoodRename instRename compRename PRSource.graphRename PRSource.graphBody retOK_rename evalOK_rename
attribute [local simp] structuredGoodLocal witnessedGoodLocal shiftLocal structuredGoodAt structuredPoly polyBodyAt structuredArr arrBodyAAt arrBodyKAt
attribute [local simp] readSingleton singletonShift localReadGood localReadShift compShiftPred
attribute [local simp] envRosterShiftExpandedReady envRosterNegShiftReady instantiatedGoodRenameSpecReady NamedTy.general
attribute [local simp] genEnvPreds
@[local simp] theorem allGoodRenameGenReady (s : RuntimeSymbols) (C : NamedTy) (hc : C.general)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    (structuredGood s (.all C) names ρ k W).rename Nat.succ =
      structuredGood s (.all C) (fun x=>shiftPred (names x)) (fun x=>shiftPred (ρ x)) (k.rename Nat.succ) W.shiftFamily :=
  structuredGoodRename s (.all C) hc names ρ k W
@[local simp] theorem genEnvNegReady (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (N R : Nat→Formula) (U : Formula) (e : NTerm) :
    (envRoster (Γ.map (fun a=>localPred s N (extendAssignment U R) (a.rename Nat.succ))) e NTerm.var).map Formula.neg =
      (envRoster (Γ.map (localPred s N R)) e NTerm.var).map Formula.neg := by
  have h := genEnvPreds s Γ hΓ N R U
  rw [List.map_map] at h
  exact congrArg (fun Ps=>(envRoster Ps e NTerm.var).map Formula.neg) h
derive_ready_cases genBadElimWith
derive_ready_discharge Closure.SourceWith.gen
#print axioms Closure.SourceWith.gen_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

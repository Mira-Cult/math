import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessHighCore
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
@[local simp] theorem envRosterShiftExpandedReady (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    envRoster (Γ.map (localPred s names ρ)) e (fun i=>NTerm.rename Nat.succ (NTerm.var i))=
      envRoster (Γ.map (localPred s (fun i=>shiftPred (names i)) (fun i=>shiftPred (ρ i)))) e NTerm.var :=
  envRosterFromShift s Γ hΓ 0 names ρ e
@[local simp] theorem envRosterNegShiftReady (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (fun i=>shiftPred (names i)) (fun i=>shiftPred (ρ i)))) (e.rename Nat.succ) NTerm.var).map Formula.neg=
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>(x.rename Nat.succ).neg) := by
  change (envRoster (Γ.map (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ))) (e.rename Nat.succ) NTerm.var).map Formula.neg= _
  rw [←envRosterShift s Γ hΓ names ρ e,List.map_map]
  rfl
attribute [local simp] NamedTy.general
@[local simp] theorem instantiatedGoodRenameSpecReady (s : RuntimeSymbols) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    (structuredGood s (C.instantiate D) names ρ k W).rename Nat.succ=
      structuredGood s (C.instantiate D) (shiftPred ∘ names) (shiftPred ∘ ρ) (k.rename Nat.succ) W.shiftFamily :=
  structuredGoodRename s _ (instantiatedGeneral C D hc hd) names ρ k W
derive_ready_discharge usePolyShape
derive_ready_discharge useLamShape
derive_ready_discharge Closure.SourceWith.spec
derive_ready_discharge Closure.SourceWith.appNonlocal
#print axioms Closure.SourceWith.spec_ready
#print axioms Closure.SourceWith.appNonlocal_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

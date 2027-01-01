import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyLamBody
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveCases
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option warning.simp.otherHead false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
attribute [local simp] envRosterShift structuredGoodRename instRename compRename PRSource.graphRename PRSource.graphBody retOK_rename evalOK_rename
attribute [local simp] structuredGoodLocal witnessedGoodLocal shiftLocal structuredGoodAt structuredPoly polyBodyAt structuredArr arrBodyAAt arrBodyKAt
attribute [local simp] readSingleton singletonShift localReadGood localReadShift compShiftPred
attribute [local simp] envRosterShiftExpandedReady envRosterNegShiftReady instantiatedGoodRenameSpecReady NamedTy.general
@[local simp] theorem envRosterNegShiftTwiceLamReady (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (shiftPred ∘ (shiftPred ∘ names)) (shiftPred ∘ (shiftPred ∘ ρ)))) ((e.rename Nat.succ).rename Nat.succ) NTerm.var).map Formula.neg=
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>((x.rename Nat.succ).rename Nat.succ).neg) := by
  rw [←envRosterShift s Γ hΓ (shiftPred ∘ names) (shiftPred ∘ ρ) (e.rename Nat.succ),←envRosterShift s Γ hΓ names ρ e,List.map_map,List.map_map]
  rfl
@[local simp] theorem nonlocalArrowBoolReady (A C : NamedTy) (hn : ¬(NamedTy.arr A C).localType) :
    localBool (.arr A C)=false := by
  cases h:localBool (.arr A C) with
  | false=>rfl
  | true=>exact False.elim (hn ((localBoolExact _).mp h))
@[local simp] theorem envRosterNegMapShiftLamReady (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (fun x=>shiftPred (names x)) (fun x=>shiftPred (ρ x)))) (e.rename Nat.succ) NTerm.var).map (fun x=>(x.rename Nat.succ).neg) =
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>((x.rename Nat.succ).rename Nat.succ).neg) := by
  change (envRoster (Γ.map (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ))) (e.rename Nat.succ) NTerm.var).map _ = _
  rw [←envRosterShift s Γ hΓ names ρ e,List.map_map]
  rfl
@[local simp] theorem arrGoodRenameLamReady (s : RuntimeSymbols) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    (structuredGood s (.arr A C) names ρ k W).rename Nat.succ =
      structuredGood s (.arr A C) (fun x=>shiftPred (names x)) (fun x=>shiftPred (ρ x)) (k.rename Nat.succ) W.shiftFamily :=
  structuredGoodRename s (.arr A C) ⟨ha,hc⟩ names ρ k W
attribute [local simp] structuredBad
derive_ready_cases Closure.lamBadElimWith
derive_ready_discharge Closure.SourceWith.lamNonlocal
#print axioms Closure.SourceWith.lamNonlocal_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

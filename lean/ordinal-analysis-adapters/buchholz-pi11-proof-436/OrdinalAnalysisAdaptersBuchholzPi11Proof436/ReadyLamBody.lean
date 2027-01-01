import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyNonlocalSpec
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
attribute [local simp] envRosterNegShift localReadShift structuredGoodRename envRosterShift PRSource.graphRename PRSource.graphBody retOK_rename evalOK_rename
attribute [local simp] NamedTy.general
private theorem callOKRenameReady (s : RuntimeSymbols) (v a k : NTerm) :
    (callOK s v a k).rename Nat.succ=callOK s (v.rename Nat.succ) (a.rename Nat.succ) (k.rename Nat.succ) := by
  rw [Formula.rename_as_subst,callOK_subst]
  rfl
private theorem envRosterNegShiftTwice (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (shiftPred ∘ (shiftPred ∘ names)) (shiftPred ∘ (shiftPred ∘ ρ)))) ((e.rename Nat.succ).rename Nat.succ) NTerm.var).map Formula.neg=
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>((x.rename Nat.succ).rename Nat.succ).neg) := by
  rw [←envRosterShift s Γ hΓ (shiftPred ∘ names) (shiftPred ∘ ρ) (e.rename Nat.succ),←envRosterShift s Γ hΓ names ρ e,List.map_map,List.map_map]
  rfl
theorem Closure.lamBadBodyWith_ready {Adm : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith Adm B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C)
    (names : Nat→Formula) (hnames : Adm.holds names) (ρ : Nat→Formula) (e v a k : NTerm) (W : WitnessData) (Q : Formula)
    (hready : ClosureReady history p i hB) (hs : ∀ N hn R e k W,PRAReady history p (sub N hn R e k W)) :
    PRAReady history p (Closure.lamBadBodyWith history p i t Γ hΓ A C ha hc hB hi sub names hnames ρ e v a k W Q) := by
  unfold Closure.lamBadBodyWith
  apply withGraph_ready
  try simp only [id]
  all_goals repeat' strip_ready_cast
  · simp only [List.map_cons,List.map_nil,PRSource.graphBody,Formula.neg_rename]
  · rw [localReadShift _ _ ha]
  · rw [structuredGoodRename _ _ hc]
  · rw [callOKRenameReady]
  · rw [PRSource.graphRename]
  · rw [envRosterShift _ _ hΓ] <;> rfl
  apply ND.contradiction_ready
  · apply useBack_ready
    · apply PRAReady.lamCallBack; exact hready
    · apply useSequent_ready
      · apply hs
      · intro g hg
        split
        · subst g; apply ND.hyp_ready
        · apply extendRoster_ready
          · apply ND.hyp_ready
          · apply ND.hyp_ready
          · intro g hg; apply ND.hyp_ready
    · intro g hg
      split
      · subst g; apply ND.hyp_ready
      · singleton_roster_eq; apply ND.hyp_ready
  · apply ND.hyp_ready

#print axioms Closure.lamBadBodyWith_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

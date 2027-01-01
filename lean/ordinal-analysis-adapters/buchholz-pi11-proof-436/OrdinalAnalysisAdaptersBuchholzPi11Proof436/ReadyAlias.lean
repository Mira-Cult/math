import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessHighCore
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem aliasFoldGood_ready (s : RuntimeSymbols) (names : Nat→Formula) (i : Nat) (A : NamedTy)
    (C : AliasWitnessProof B truth s names i A) (ρ : Nat→Formula) (k : NTerm) (W : WitnessData)
    (history : Aperture.Bridge.PR 2) (op : Aperture.Bridge.PR 3) (hC : C.ready history op) :
    PRAReady history op (aliasFoldGood s names i A C ρ k W) := by
  unfold aliasFoldGood
  apply structuredGoodIntro_ready
  try simp only [id]
  strip_ready_cast
  · simp only [List.map_cons,List.map_nil,structuredGoodRename _ (.named i) (by trivial)]
  · apply ND.orElim_ready
    · apply structuredGoodElim_ready
      apply ND.hyp_ready
    · apply ND.orLeft_ready
      apply ND.weaken_ready
      apply hC.1
    · apply ND.orRight_ready
      apply ND.hyp_ready

theorem aliasUnfoldGood_ready (s : RuntimeSymbols) (names : Nat→Formula) (i : Nat) (A : NamedTy) (ha : A.general)
    (C : AliasWitnessProof B truth s names i A) (ρ : Nat→Formula) (k : NTerm) (W : WitnessData)
    (history : Aperture.Bridge.PR 2) (op : Aperture.Bridge.PR 3) (hC : C.ready history op) :
    PRAReady history op (aliasUnfoldGood s names i A ha C ρ k W) := by
  unfold aliasUnfoldGood
  apply structuredGoodIntro_ready
  try simp only [id]
  strip_ready_cast
  · simp [structuredGoodRename _ _ ha] <;> rfl
  · apply ND.orElim_ready
    · apply em_ready
    · apply ND.orElim_ready
      · apply structuredGoodElim_ready
        apply ND.hyp_ready
      · apply ND.weaken_ready
        apply hC.2
      · apply ND.orRight_ready
        apply ND.hyp_ready
    · apply ND.orLeft_ready
      apply ND.hyp_ready

theorem FixedWitnessedSource.foldAlias_ready {s : RuntimeSymbols} {names : Nat→Formula} {Γ : List NamedTy} {t i : Nat} {A : NamedTy}
    (C : AliasWitnessProof B truth s names i A)
    (d : FixedWitnessedSource B truth s names Γ t A) (history : Aperture.Bridge.PR 2) (op : Aperture.Bridge.PR 3)
    (hC : C.ready history op) (hd : ∀ ρ e k W,PRAReady history op (d ρ e k W)) :
    ∀ ρ e k W,PRAReady history op ((d.foldAlias C) ρ e k W) := by
  intro ρ e k W
  unfold FixedWitnessedSource.foldAlias
  apply useSequent_ready
  · apply hd
  · intro a ha
    split
    · subst a
      apply ND.weaken_ready
      exact aliasFoldGood_ready _ _ _ _ _ _ _ _ _ _ hC
    · apply ND.hyp_ready

theorem FixedWitnessedSource.unfoldAlias_ready {s : RuntimeSymbols} {names : Nat→Formula} {Γ : List NamedTy} {t i : Nat} {A : NamedTy}
    (ha : A.general) (C : AliasWitnessProof B truth s names i A)
    (d : FixedWitnessedSource B truth s names Γ t (.named i)) (history : Aperture.Bridge.PR 2) (op : Aperture.Bridge.PR 3)
    (hC : C.ready history op) (hd : ∀ ρ e k W,PRAReady history op (d ρ e k W)) :
    ∀ ρ e k W,PRAReady history op ((d.unfoldAlias ha C) ρ e k W) := by
  intro ρ e k W
  unfold FixedWitnessedSource.unfoldAlias
  apply useSequent_ready
  · apply hd
  · intro a ha'
    split
    · subst a
      apply ND.weaken_ready
      exact aliasUnfoldGood_ready _ _ _ _ _ _ _ _ _ _ _ hC
    · apply ND.hyp_ready
#print axioms FixedWitnessedSource.foldAlias_ready
#print axioms FixedWitnessedSource.unfoldAlias_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

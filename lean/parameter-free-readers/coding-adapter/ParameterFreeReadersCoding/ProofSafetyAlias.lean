import ParameterFreeReadersCoding.ProofSafetySourceWith
import ParameterFreeReadersCoding.ProofSafetyPositiveWitness
import ParameterFreeReadersCoding.WitnessedExtremeAlias
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders
variable {B : Bank} {truth : Nat→List Nat→Bool}
def AliasWitnessProof.allowed {s names i A}
    (C : AliasWitnessProof B truth s names i A) (allow : Nat→Bool) : Prop :=
   (∀ ρ,(C.complete ρ).leastAllowed allow=true) ∧
   ∀ ρ v W Q,(C.sound ρ v W Q).leastAllowed allow=true

theorem aliasFoldGood_safe (s : RuntimeSymbols) (names : Nat→Formula) (i : Nat) (A : NamedTy)
    (C : AliasWitnessProof B truth s names i A) (ρ : Nat→Formula) (k : NTerm) (W : WitnessData)
    (allow : Nat→Bool) (hC : C.allowed allow) :
    (aliasFoldGood s names i A C ρ k W).leastAllowed allow=true := by
  unfold aliasFoldGood
  apply structuredGoodIntro_safe
  simp only [id]
  strip_proof_cast
  · simp only [List.map_cons,List.map_nil,structuredGoodRename _ (.named i) (by trivial)]
  · apply ND.orElim_safe
    · apply structuredGoodElim_safe
      apply ND.hyp_safe
    · apply ND.orLeft_safe
      apply ND.weaken_safe
      apply hC.1
    · apply ND.orRight_safe
      apply ND.hyp_safe

theorem aliasUnfoldGood_safe (s : RuntimeSymbols) (names : Nat→Formula) (i : Nat) (A : NamedTy) (ha : A.general)
    (C : AliasWitnessProof B truth s names i A) (ρ : Nat→Formula) (k : NTerm) (W : WitnessData)
    (allow : Nat→Bool) (hC : C.allowed allow) :
    (aliasUnfoldGood s names i A ha C ρ k W).leastAllowed allow=true := by
  unfold aliasUnfoldGood
  apply structuredGoodIntro_safe
  simp only [id]
  strip_proof_cast
  · simp [structuredGoodRename _ _ ha] <;> rfl
  · apply ND.orElim_safe
    · apply em_safe
    · apply ND.orElim_safe
      · apply structuredGoodElim_safe
        apply ND.hyp_safe
      · apply ND.weaken_safe
        apply hC.2
      · apply ND.orRight_safe
        apply ND.hyp_safe
    · apply ND.orLeft_safe
      apply ND.hyp_safe

theorem FixedWitnessedSource.foldAlias_safe {s : RuntimeSymbols} {names : Nat→Formula} {Γ : List NamedTy} {t i : Nat} {A : NamedTy}
    (C : AliasWitnessProof B truth s names i A)
    (d : FixedWitnessedSource B truth s names Γ t A) (allow : Nat→Bool)
    (hC : C.allowed allow) (hd : ∀ ρ e k W,(d ρ e k W).leastAllowed allow=true) :
    ∀ ρ e k W,((d.foldAlias C) ρ e k W).leastAllowed allow=true := by
  intro ρ e k W
  unfold FixedWitnessedSource.foldAlias
  apply useSequent_safe
  · apply hd
  · intro a ha
    split
    · subst a
      apply ND.weaken_safe
      exact aliasFoldGood_safe _ _ _ _ _ _ _ _ _ hC
    · apply ND.hyp_safe

theorem FixedWitnessedSource.unfoldAlias_safe {s : RuntimeSymbols} {names : Nat→Formula} {Γ : List NamedTy} {t i : Nat} {A : NamedTy}
    (ha : A.general) (C : AliasWitnessProof B truth s names i A)
    (d : FixedWitnessedSource B truth s names Γ t (.named i)) (allow : Nat→Bool)
    (hC : C.allowed allow) (hd : ∀ ρ e k W,(d ρ e k W).leastAllowed allow=true) :
    ∀ ρ e k W,((d.unfoldAlias ha C) ρ e k W).leastAllowed allow=true := by
  intro ρ e k W
  unfold FixedWitnessedSource.unfoldAlias
  apply useSequent_safe
  · apply hd
  · intro a ha'
    split
    · subst a
      apply ND.weaken_safe
      exact aliasUnfoldGood_safe _ _ _ _ _ _ _ _ _ _ hC
    · apply ND.hyp_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

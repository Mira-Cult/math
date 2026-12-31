import ParameterFreeReadersCoding.ProofSafetyApplication
import ParameterFreeReadersCoding.ProofSafetyGround
import ParameterFreeReadersCoding.NumeralCandidateRule
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename evalRenameSafety bodyHypAt envHypAt bodyHypRename entryAt entryRename instShiftAt envRosterRename envRosterFromRename
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives)
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource
variable {B : Bank}
derive_safety lamEvalBack
attribute [simp] lamEvalBack_safe
derive_safety lamCallBack
attribute [simp] lamCallBack_safe
derive_safety lamShapeClause
attribute [simp] lamShapeClause_safe
derive_safety bodyHypElim
attribute [simp] bodyHypElim_safe
theorem lambdaValueCore_safe (history : PR 2) (p : PR 3) (i t : Nat) (A C : Formula) (e v : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (lambdaValueCore history p i t A C e v ρ hB hi).leastAllowed allow=true := by
  unfold lambdaValueCore
  apply arrowIntro_safe
  · simp only
    apply useSequent_safe
    · apply lamShapeClause_safe
    · intro a ha
      singleton_roster_eq
      apply ND.hyp_safe
  · simp only [id]
    strip_proof_cast
    · simp [instRename,bodyHypRename,PRSource.graphRename,NTerm.rename] <;> repeat' constructor
    · apply withGraph_safe
      try simp only [id]
      strip_proof_cast
      · simp [instRename,bodyHypRename,PRSource.graphRename,PRSource.graphBody,NTerm.rename] <;> repeat' constructor
      · strip_proof_cast
        · simp [Formula.rename_as_subst,callOK_subst,←NTerm.rename_as_subst] <;> repeat' constructor
        · apply useBack_safe
          · apply lamCallBack_safe
          · apply compElim_safe
            · apply bodyHypElim_safe <;> apply ND.hyp_safe
            · apply ND.hyp_safe
          · intro a ha
            split
            · subst a; apply ND.hyp_safe
            · singleton_roster_eq; apply ND.hyp_safe
attribute [simp] lambdaValueCore_safe
derive_safety lambdaFundamentalCore
attribute [simp] lambdaFundamentalCore_safe
derive_safety varBack
attribute [simp] varBack_safe
derive_safety entryElim
attribute [simp] entryElim_safe
derive_safety entryIntro
attribute [simp] entryIntro_safe
derive_safety variableFundamentalCore
attribute [simp] variableFundamentalCore_safe
derive_safety consLookupZeroClause
attribute [simp] consLookupZeroClause_safe
derive_safety consLookupSuccClause
attribute [simp] consLookupSuccClause_safe
derive_safety candidateEquality
attribute [simp] candidateEquality_safe
derive_safety entryConsZeroCore
attribute [simp] entryConsZeroCore_safe
derive_safety entryConsSuccCore
attribute [simp] entryConsSuccCore_safe

theorem extendEntries_safe (history : PR 2) (p : PR 3) (cs : List Formula) (j : Nat)
    (a e e' : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (hcons : Derives B (runtimeTruth history p) Γ (graphAtom envConsPR [a,e] e'))
    (old : ∀ g∈envRosterFrom j cs e ρ,Derives B (runtimeTruth history p) Γ g)
    (allow : Nat→Bool) (hC : hcons.leastAllowed allow=true)
    (hOld : ∀ g hg,(old g hg).leastAllowed allow=true) :
    ∀ g hg,(extendEntries history p cs j a e e' ρ Γ hcons old g hg).leastAllowed allow=true := by
  induction cs generalizing j with
  | nil=>intro g hg; simp [envRosterFrom] at hg
  | cons C cs ih=>
    intro g hg
    simp only [extendEntries]
    split
    · rename_i h
      subst g
      all_goals repeat' first | assumption | strip_proof_cast | apply_proof_safety | apply hOld | (intro) | singleton_roster_eq | subst_proof_index | constructor | split | simp [StandardProof.leastAllowed, *]
    · apply ih
      intro q hq
      exact hOld q _
attribute [simp] extendEntries_safe
derive_safety extendRoster
attribute [simp] extendRoster_safe
derive_safety bodyHypFrom
attribute [simp] bodyHypFrom_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

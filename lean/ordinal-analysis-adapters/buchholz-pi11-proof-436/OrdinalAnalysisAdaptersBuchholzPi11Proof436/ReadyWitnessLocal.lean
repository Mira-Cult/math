import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyWitnessLogic
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives)
open PRSource (graphAtom)
variable {B : Bank}
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename entryRename envRosterRename
theorem extendEntries_ready (history : PR 2) (p : PR 3) (cs : List Formula) (j : Nat)
    (a e e' : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (hcons : Derives B (runtimeTruth history p) Γ (graphAtom envConsPR [a,e] e'))
    (old : ∀ g∈envRosterFrom j cs e ρ,Derives B (runtimeTruth history p) Γ g)
    (hC : PRAReady history p hcons)
    (hOld : ∀ g hg,PRAReady history p (old g hg)) :
    ∀ g hg,PRAReady history p (extendEntries history p cs j a e e' ρ Γ hcons old g hg) := by
  induction cs generalizing j with
  | nil=>intro g hg; simp [envRosterFrom] at hg
  | cons C cs ih=>
    intro g hg
    simp only [extendEntries]
    split
    · rename_i h
      subst g
      all_goals (repeat' first
        | assumption | strip_ready_id | strip_ready_cast | apply_proof_ready | apply_ready_assumption
        | intro_ready_aux | singleton_roster_eq | subst_proof_index | apply And.intro | split | rfl | simp [*])
    · apply ih
      intro q hq
      exact hOld q _
derive_ready extendRoster
derive_ready bodyHypFrom
derive_ready Closure.SourceWith.localLam
derive_ready Closure.SourceWith.localApp
#print axioms Closure.SourceWith.localLam_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

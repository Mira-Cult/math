import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTaskTotal
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge
variable {B : Bank}
theorem tagTotal_ready (history : PR 2) (p : PR 3)
    (hEq : ∀ x y,runtimeTruth history p eqSymbol [x,y]=true ↔ x=y)
    (ps : List (Nat×Formula)) (t : NTerm)
    (total : ∀ n P, (n,P)∈ps→StandardProof B (runtimeTruth history p) [.ex P])
    (hTotal : ∀ n P h,PRAReady history p (total n P h)) :
    PRAReady history p (tagTotal eqSymbol hEq ps t total) := by
  induction ps with
  | nil=>
    unfold tagTotal
    apply Candidates.ND.existsIntro_ready
    strip_ready_cast
    · simp [tagTotalAt,tagCases]
    · apply numEqProof_ready
  | cons a ps ih=>
    rcases a with ⟨n,P⟩
    unfold tagTotal
    apply Candidates.ND.orElim_ready
    · apply em_ready
    · apply Candidates.ND.existsElim_ready
      · apply Candidates.ND.theoremIn_ready; apply hTotal
      · apply Candidates.ND.existsIntro_ready
        strip_ready_cast
        · simp [liftRenameAt]
        · apply Candidates.ND.orLeft_ready
          apply Candidates.ND.andIntro_ready
          · apply Candidates.ND.hyp_ready
          · strip_ready_cast
            · simp [liftRenameAt]
            · apply Candidates.ND.hyp_ready
    · apply Candidates.ND.existsElim_ready
      · apply Candidates.ND.theoremIn_ready
        apply ih
        intro n P h; apply hTotal
      · apply Candidates.ND.existsIntro_ready
        strip_ready_cast
        · simp [liftRenameAt]
        · apply Candidates.ND.orRight_ready
          apply Candidates.ND.andIntro_ready <;> apply Candidates.ND.hyp_ready
theorem tagRead_ready (history : PR 2) (p : PR 3)
    (hEq : ∀ x y,runtimeTruth history p eqSymbol [x,y]=true ↔ x=y)
    (ps : List (Nat×Formula)) (t z : NTerm) (n : Nat) (P : Formula)
    (hp : (n,P)∈ps) (hu : ∀ Q,(n,Q)∈ps→Q=P) :
    PRAReady history p (tagRead (B:=B) eqSymbol hEq ps t z n P hp hu) := by
  induction ps with
  | nil=>exact False.elim (List.not_mem_nil hp)
  | cons a ps ih=>
    rcases a with ⟨m,Q⟩
    unfold tagRead
    apply Candidates.ND.orElim_ready
    · apply Candidates.ND.hyp_ready
    · split
      · subst m
        have hq := hu Q List.mem_cons_self
        subst Q
        apply Candidates.ND.andRight_ready; apply Candidates.ND.hyp_ready
      · apply Candidates.ND.contradiction_ready
        · apply Candidates.ND.andLeft_ready; apply Candidates.ND.hyp_ready
        · apply useSequent_ready
          · apply PRAReady.tagDistinct
          · intro a h; singleton_roster_eq; apply Candidates.ND.hyp_ready
    · split
      · subst m; apply Candidates.ND.contradiction_ready
        · apply Candidates.ND.hyp_ready
        · apply Candidates.ND.andLeft_ready; apply Candidates.ND.hyp_ready
      · apply useSequent_ready
        · apply ih
        · intro a ha
          split
          · subst a; apply Candidates.ND.andRight_ready; apply Candidates.ND.hyp_ready
          · singleton_roster_eq; apply Candidates.ND.hyp_ready
#print axioms tagTotal_ready
#print axioms tagRead_ready
end ParameterFreeReaders.Buchholz.ID.ND

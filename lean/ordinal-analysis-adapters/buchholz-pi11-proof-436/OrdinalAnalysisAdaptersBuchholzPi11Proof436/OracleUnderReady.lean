import OrdinalAnalysisAdaptersBuchholzPi11Proof436.HistoryReadyDerive
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyCandidateCore
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveDischarge
import ParameterFreeReadersCoding.OracleReplaceUnder
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open Candidates (PRAReady paramSubst)
variable {B : Bank} {truth : Nat→List Nat→Bool}
namespace OracleUnder
variable {H W V : Formula} {history : PR 2} {op : PR 3}
def ready (h : OracleUnder B truth H W V) (history : PR 2) (op : PR 3) : Prop :=
  (∀ σ t,PRAReady history op (h.forward σ t)) ∧ (∀ σ t,PRAReady history op (h.backward σ t))
theorem symm_ready (h : OracleUnder B truth H W V) (hr : h.ready history op) : h.symm.ready history op := ⟨hr.2,hr.1⟩
theorem shift_ready (h : OracleUnder B truth H W V) (hr : h.ready history op) : h.shift.ready history op := by
  have e (P : Formula) (σ : Nat→NTerm) : paramSubst P.shiftParams σ=paramSubst P (fun i=>σ (i+1)) := by
    rw [Formula.shiftParams,Candidates.shiftPredRename]
    unfold Candidates.shiftPred
    rw [Candidates.paramSubstComp];rfl
  have eH (σ : Nat→NTerm) : (H.rename Nat.succ).subst σ=H.subst (fun i=>σ (i+1)) := by
    rw [Formula.rename_as_subst,Formula.subst_comp];rfl
  constructor <;> intro σ t <;> unfold OracleUnder.shift <;>
    (repeat' first | exact hr.1 _ _ | exact hr.2 _ _ | strip_ready_cast | strip_ready_id | rfl | rw [e] | rw [eH])
theorem atForward_ready (h : OracleUnder B truth H W V) (hr : h.ready history op) (t : NTerm) :
    PRAReady history op (h.atForward t) := by
  have e (P : Formula) : paramSubst P NTerm.var=P := by
    unfold paramSubst
    have hh : subLift NTerm.var=NTerm.var:=by funext i; cases i <;> rfl
    rw [hh,Formula.subst_var]
  unfold OracleUnder.atForward
  repeat' first | exact hr.1 _ _ | strip_ready_cast | strip_ready_id | rfl | rw [Formula.subst_var] | rw [e]
end OracleUnder

theorem useTwo_ready {Γ : Sequent} {A C D : Formula} {history : PR 2} {op : PR 3}
    (d : Candidates.ND.Derives B truth [A,C] D) (ha : Candidates.ND.Derives B truth Γ A) (hc : Candidates.ND.Derives B truth Γ C)
    (hdR : PRAReady history op d) (haR : PRAReady history op ha) (hcR : PRAReady history op hc) :
    PRAReady history op (useTwo d ha hc) := by
  unfold useTwo
  apply Candidates.useSequent_ready
  · exact hdR
  · intro q h
    split
    · subst q;exact haR
    · rename_i hne
      have he' : q=C := by simpa [hne] using h
      subst q;exact hcR

theorem replaceUnder_ready (j : Nat) (F H W V : Formula) (h : OracleUnder B truth H W V)
    {history : PR 2} {op : PR 3} (hr : h.ready history op) : PRAReady history op (replaceUnder j F H W V h) := by
  induction F generalizing H W V with
  | arith s ts b =>
    unfold replaceUnder
    apply Candidates.ND.hyp_ready
  | row k t b =>
    by_cases he:k=j
    · subst k
      cases b
      · unfold replaceUnder
        simp only [↓reduceDIte,↓reduceIte]
        repeat' first | apply OracleUnder.atForward_ready | exact OracleUnder.symm_ready _ hr | apply useTwo_ready | apply Candidates.ND.negIntro_ready | apply Candidates.ND.hyp_ready | strip_ready_cast | strip_ready_id | rfl | simp [Formula.replace,Formula.neg_neg,Formula.at,Formula.neg_subst, *]
      · unfold replaceUnder
        simp only [↓reduceDIte,↓reduceIte]
        repeat' first | exact OracleUnder.atForward_ready h hr t | strip_ready_cast | strip_ready_id | rfl | simp [Formula.replace]
    · unfold replaceUnder
      simp only [he,↓reduceDIte,↓reduceIte]
      repeat' first | apply Candidates.ND.hyp_ready | strip_ready_cast | strip_ready_id | rfl | simp [Formula.replace,Formula.neg_neg,Formula.at,Formula.neg_subst, *]
  | conj A C ihA ihC =>
    unfold replaceUnder
    apply Candidates.ND.andIntro_ready
    · apply useTwo_ready
      · exact ihA _ _ _ _ hr
      · apply Candidates.ND.hyp_ready
      · apply Candidates.ND.andLeft_ready;apply Candidates.ND.hyp_ready
    · apply useTwo_ready
      · exact ihC _ _ _ _ hr
      · apply Candidates.ND.hyp_ready
      · apply Candidates.ND.andRight_ready;apply Candidates.ND.hyp_ready
  | disj A C ihA ihC =>
    unfold replaceUnder
    apply Candidates.ND.orElim_ready
    · apply Candidates.ND.hyp_ready
    · apply Candidates.ND.orLeft_ready
      apply useTwo_ready
      · exact ihA _ _ _ _ hr
      · apply Candidates.ND.hyp_ready
      · apply Candidates.ND.hyp_ready
    · apply Candidates.ND.orRight_ready
      apply useTwo_ready
      · exact ihC _ _ _ _ hr
      · apply Candidates.ND.hyp_ready
      · apply Candidates.ND.hyp_ready
  | all C ih =>
    unfold replaceUnder
    apply Candidates.ND.allIntro_ready
    apply useTwo_ready
    · exact ih _ _ _ _ (OracleUnder.shift_ready _ hr)
    · apply Candidates.ND.hyp_ready
    · repeat' first | strip_ready_cast | strip_ready_id | apply Candidates.ND.allElim_ready | apply Candidates.ND.hyp_ready | rfl | rw [Candidates.liftRenameAt]
  | ex C ih =>
    unfold replaceUnder
    apply Candidates.ND.existsElim_ready
    · apply Candidates.ND.hyp_ready
    · apply Candidates.ND.existsIntro_ready
      repeat' first | strip_ready_cast | strip_ready_id | apply useTwo_ready | exact ih _ _ _ _ (OracleUnder.shift_ready _ hr) | apply Candidates.ND.hyp_ready | rfl | rw [Candidates.liftRenameAt]
#print axioms replaceUnder_ready
end ParameterFreeReaders.Buchholz.ID.ND

import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyLocalFunctions
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 2048
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
attribute [local simp] instRename compRename PRSource.graphRename retOK_rename PRSource.graphBody
attribute [local simp] NTerm.rename_comp Nat.succ_eq_add_one loopAllRename loopOKRename loopTemplateAt loopTemplateSucc
attribute [local simp] loopBodyJ loopBodyZ loopBodyF loopBodyK
@[local simp] theorem renameSuccRecReady (n : NTerm) (r : Nat→Nat) : n.succ.rename r=(n.rename r).succ := by cases n <;> rfl
@[local simp] theorem renameVarRecReady (r : Nat→Nat) (n : Nat) : (NTerm.var n).rename r=.var (r n) := rfl
@[local simp] theorem evalRenameRecReady (s : RuntimeSymbols) (t e k : NTerm) (r : Nat→Nat) :
    (evalOK s t e k).rename r=evalOK s (t.rename r) (e.rename r) (k.rename r) := by
  rw [Formula.rename_as_subst,evalOK_subst]
  rfl
theorem loopElim_ready {B : Bank} {truth : Nat→List Nat→Bool}
    (i : Nat) (A : Formula) (j n z f k : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : ND.Derives B truth Γ (loopAll i A n ρ))
    (hz : ND.Derives B truth Γ (inst A z ρ))
    (hf : ND.Derives B truth Γ (inst (stepCandidate (codedRuntimeSymbols i) A) f ρ))
    (hk : ND.Derives B truth Γ (inst (good (codedRuntimeSymbols i) A) k ρ))
    (history : PR 2) (op : PR 3)
    (hd : PRAReady history op d) (hZ : PRAReady history op hz)
    (hF : PRAReady history op hf) (hK : PRAReady history op hk) :
    PRAReady history op (loopElim i A j n z f k ρ Γ d hz hf hk) := by
  unfold loopElim
  all_goals (repeat' first
    | assumption
    | strip_ready_id
    | strip_ready_cast
    | apply ND.impElim_ready
    | apply ND.allElim_ready
    | rfl
    | simp only [loopBodyJ,loopBodyZ,loopBodyF,loopBodyK])

theorem loopIntro_ready {B : Bank} {truth : Nat→List Nat→Bool}
    (i : Nat) (A : Formula) (n : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : ND.Derives B truth
      (inst (good (codedRuntimeSymbols i) A) (.var 0)
        (shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ))))::
       inst (stepCandidate (codedRuntimeSymbols i) A) (.var 1)
        (shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ))))::
       inst A (.var 2) (shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ))))::
       (((Γ.map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ))
      (loopOK i (.var 3) ((((n.rename Nat.succ).rename Nat.succ).rename Nat.succ).rename Nat.succ)
        (.var 2) (.var 1) (.var 0)))
    (history : PR 2) (op : PR 3) (hd : PRAReady history op d) :
    PRAReady history op (loopIntro i A n ρ Γ d) := by
  unfold loopIntro
  apply ND.allIntro_ready
  apply ND.allIntro_ready
  apply ND.allIntro_ready
  apply ND.allIntro_ready
  apply ND.impIntro_ready
  apply ND.impIntro_ready
  apply ND.impIntro_ready
  exact hd

#print axioms loopIntro_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTagged
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity graphBody)
open Candidates
open Candidates.ND (Derives hyp theoremIn andIntro existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}
noncomputable def analyticTotalWith (parity : GraphParity truth) (eq oracle : Nat)
    (_hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (W F : Formula) (k : NTerm)
    (tagTotalProof : ∀ W e t,StandardProof B truth [tagTotalFormula eq (taggedEntryRoster eq oracle W F e) t]) :
    StandardProof B truth [analyticTotalFormula eq oracle W F k] := by
  change Derives B truth [] (analyticTotalFormula eq oracle W F k)
  apply withGraph parity tableTagPR [k] rfl
  rw [analyticTotalRename]
  let k₁:=k.rename Nat.succ
  let Γ₁:=[graphAtom tableTagPR [k₁] (.var 0)]
  change Derives B truth Γ₁ (analyticTotalFormula eq oracle W.shiftParams F k₁)
  apply withGraph parity tableEnvPR [k₁] rfl
  rw [analyticTotalRename]
  let k₂:=k₁.rename Nat.succ
  let W₂:=W.shiftParams.shiftParams
  let Γ₂:=[graphAtom tableEnvPR [k₂] (.var 0),graphAtom tableTagPR [k₂] (.var 1)]
  change Derives B truth Γ₂ (analyticTotalFormula eq oracle W₂ F k₂)
  let P:=tagCases eq (tagRename (taggedEntryRoster eq oracle W₂ F (.var 0)) Nat.succ) (.var 2) (.var 0)
  apply existsElim (theoremIn (tagTotalProof W₂ (.var 0) (.var 1)) : Derives B truth Γ₂ (.ex P))
  rw [analyticTotalRename]
  let k₃:=k₂.rename Nat.succ
  let W₃:=W₂.shiftParams
  let Γ₃:=[P,graphAtom tableEnvPR [k₃] (.var 1),graphAtom tableTagPR [k₃] (.var 2)]
  change Derives B truth Γ₃ (analyticTotalFormula eq oracle W₃ F k₃)
  unfold analyticTotalFormula
  apply existsIntro (.var 0)
  rw [analyticTotalAt]
  apply analyticEntryIntro _ _ _ _ _ _ (.var 2) (.var 1)
  · exact hyp (by simp [Γ₃])
  · exact hyp (by simp [Γ₃])
  · have hR : tagRename (taggedEntryRoster eq oracle W₂ F (.var 0)) Nat.succ=
        taggedEntryRoster eq oracle W₃ F (.var 1) := by
      unfold tagRename
      have h : (NTerm.var ∘ renLift Nat.succ)=subLift (NTerm.var ∘ Nat.succ) := by
        funext i; cases i <;> rfl
      simp only [Formula.rename_as_subst,h]
      change (taggedEntryRoster eq oracle W₂ F (.var 0)).map
        (fun (n,P)=>(n,P.subst (subLift (NTerm.var ∘ Nat.succ))))=_
      rw [taggedEntryRosterSubst,←h,←Formula.rename_as_subst]
      rfl
    unfold taggedEntry
    rw [←hR]
    exact hyp List.mem_cons_self


attribute [local simp] analyticEntryAtTag analyticEntryAtEnv analyticTotalAt analyticTotalRename
derive_ready_relative analyticEntryIntro
@[local simp] theorem tagRenameRosterReady (eq oracle : Nat) (W F : Formula) (e : NTerm) :
    tagRename (taggedEntryRoster eq oracle W F e) Nat.succ =
      taggedEntryRoster eq oracle W.shiftParams F (e.rename Nat.succ) := by
  unfold tagRename
  have h : (NTerm.var ∘ renLift Nat.succ)=subLift (NTerm.var ∘ Nat.succ) := by
    funext i; cases i <;> rfl
  simp only [Formula.rename_as_subst,h]
  change (taggedEntryRoster eq oracle W F e).map
    (fun (n,P)=>(n,P.subst (subLift (NTerm.var ∘ Nat.succ))))=_
  rw [taggedEntryRosterSubst,←h,←Formula.rename_as_subst]
  rfl
derive_ready_relative analyticTotalWith
theorem analyticTotalReady (history : PR 2) (p : PR 3) (parity : GraphParity (runtimeTruth history p)) (oracle : Nat)
    (hEq : ∀ x y,runtimeTruth history p eqSymbol [x,y]=true ↔ x=y) (W F : Formula) (k : NTerm) :
    Nonempty {d : StandardProof B (runtimeTruth history p) [analyticTotalFormula eqSymbol oracle W F k] // Candidates.PRAReady history p d} := by
  let obtainTag := fun W e t=>(Classical.choice (taggedEntryTotalReady (B:=B) history p hEq oracle W F e t)).val
  have hTag : ∀ W e t,Candidates.PRAReady history p (obtainTag W e t) := fun W e t=>(Classical.choice (taggedEntryTotalReady (B:=B) history p hEq oracle W F e t)).property
  exact ⟨⟨analyticTotalWith parity eqSymbol oracle hEq W F k obtainTag,analyticTotalWith_ready history p parity oracle hEq W F k obtainTag hTag⟩⟩
theorem analyticEntryTotalProofReady (history : PR 2) (p : PR 3) (parity : GraphParity (runtimeTruth history p)) (oracle : Nat)
    (hEq : ∀ x y,runtimeTruth history p eqSymbol [x,y]=true ↔ x=y) (W F : Formula) (k : NTerm) (ρ : Nat→NTerm) :
    Nonempty {d : StandardProof B (runtimeTruth history p) [oracleEntryTotal (analyticEntryTemplate eqSymbol oracle W F) k ρ] // Candidates.PRAReady history p d} := by
  rw [analyticEntryTotalInst]
  exact analyticTotalReady history p parity oracle hEq _ F k
#print axioms analyticEntryTotalProofReady
end ParameterFreeReaders.Buchholz.ID.ND

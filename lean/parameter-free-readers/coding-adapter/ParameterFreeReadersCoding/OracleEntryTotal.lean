import ParameterFreeReadersCoding.OracleEntrySubst
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity graphBody)
open Candidates (withGraph shiftPredAt shiftPredRename useSequent)
open Candidates.ND (Derives hyp theoremIn andIntro existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def analyticTotalFormula (eq oracle : Nat) (W F : Formula) (k : NTerm) : Formula :=
  .ex (analyticEntry eq oracle W.shiftParams F (k.rename Nat.succ) (.var 0))

theorem analyticTotalAt (eq oracle : Nat) (W F : Formula) (k z : NTerm) :
    (analyticEntry eq oracle W.shiftParams F (k.rename Nat.succ) (.var 0)).at z=
      analyticEntry eq oracle W F k z := by
  rw [Formula.at,analyticEntrySubst,shiftCancel]
  have hW : W.shiftParams.subst (subLift (argSub z))=W := by
    rw [Formula.shiftParams,shiftPredRename]
    exact shiftPredAt _ _
  rw [hW]
  rfl

theorem analyticTotalRename (eq oracle : Nat) (W F : Formula) (k : NTerm) (r : Nat→Nat) :
    (analyticTotalFormula eq oracle W F k).rename r=
      analyticTotalFormula eq oracle (W.rename (renLift r)) F (k.rename r) := by
  rw [Formula.rename_as_subst]
  simp only [analyticTotalFormula,Formula.subst,analyticEntrySubst,renameShiftSub]
  have h : subLift (NTerm.var ∘ r)=NTerm.var ∘ renLift r := by
    funext i; cases i <;> rfl
  have hW : W.shiftParams.subst (subLift (subLift (NTerm.var ∘ r)))=
      (W.rename (renLift r)).shiftParams := by
    have hh:=Candidates.shiftPredUnder W (NTerm.var ∘ r)
    simp only [Candidates.paramSubst,←shiftPredRename,Formula.rename_as_subst] at hh
    simp only [Formula.shiftParams,Formula.rename_as_subst,←h]
    exact hh
  rw [hW,←NTerm.rename_as_subst]
  rfl

def analyticEntryIntro (eq oracle : Nat) (W F : Formula) (k z t e : NTerm) (Γ : Sequent)
    (ht : Derives B truth Γ (graphAtom tableTagPR [k] t))
    (he : Derives B truth Γ (graphAtom tableEnvPR [k] e))
    (hd : Derives B truth Γ (taggedEntry eq oracle W F e t z)) :
    Derives B truth Γ (analyticEntry eq oracle W F k z) := by
  unfold analyticEntry
  apply existsIntro t
  rw [analyticEntryAtTag]
  unfold analyticEntryInner
  apply existsIntro e
  rw [analyticEntryAtEnv]
  exact andIntro ht (andIntro he hd)

noncomputable def analyticTotal (parity : GraphParity truth) (eq oracle : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (W F : Formula) (k : NTerm) :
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
  apply existsElim (theoremIn (taggedEntryTotal eq oracle hEq W₂ F (.var 0) (.var 1)) : Derives B truth Γ₂ (.ex P))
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

#print axioms analyticTotal
end ParameterFreeReaders.Buchholz.ID.ND

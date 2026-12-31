import ParameterFreeReadersCoding.OracleTaggedEntry
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates (shiftPredRename shiftPredUnder)
open PRSource (graphAtom)
open Aperture.Bridge

theorem taggedEntryRosterSubst (eq oracle : Nat) (W F : Formula) (e : NTerm) (σ : Nat→NTerm) :
    (taggedEntryRoster eq oracle W F e).map (fun (n,P)=>(n,P.subst (subLift σ)))=
      taggedEntryRoster eq oracle (W.subst (subLift σ)) F (e.subst σ) := by
  have hW : W.shiftParams.subst (subLift (subLift σ))=(W.subst (subLift σ)).shiftParams := by
    simp only [Formula.shiftParams,shiftPredRename]
    exact shiftPredUnder W σ
  simp only [taggedEntryRoster,List.map_cons,List.map_map,Function.comp_def,
    bitSpecSubst,taskSpecSubst,hW,renameShiftSub]
  rfl

theorem taggedEntrySubst (eq oracle : Nat) (W F : Formula) (e t z : NTerm) (σ : Nat→NTerm) :
    (taggedEntry eq oracle W F e t z).subst σ=
      taggedEntry eq oracle (W.subst (subLift σ)) F (e.subst σ) (t.subst σ) (z.subst σ) := by
  rw [taggedEntry,tagCasesSubst,taggedEntryRosterSubst]
  rfl

/-- The entry stores a value of the unique finite task assigned to the
decoded address. Decoding is independent from which formula is selected. -/
def analyticEntry (eq oracle : Nat) (W F : Formula) (k z : NTerm) : Formula :=
  .ex (.ex (.conj (graphAtom tableTagPR [shiftT2 k] (.var 1))
    (.conj (graphAtom tableEnvPR [shiftT2 k] (.var 0))
      (taggedEntry eq oracle W.shiftParams.shiftParams F (.var 0) (.var 1) (shiftT2 z)))))

theorem analyticEntrySubst (eq oracle : Nat) (W F : Formula) (k z : NTerm) (σ : Nat→NTerm) :
    (analyticEntry eq oracle W F k z).subst σ=
      analyticEntry eq oracle (W.subst (subLift σ)) F (k.subst σ) (z.subst σ) := by
  have hW : W.shiftParams.shiftParams.subst (subLift (subLift (subLift σ)))=
      (W.subst (subLift σ)).shiftParams.shiftParams := by
    simp only [Formula.shiftParams,shiftPredRename]
    change Candidates.paramSubst (Candidates.shiftPred (Candidates.shiftPred W)) (subLift (subLift σ))=_
    rw [shiftPredUnder,shiftPredUnder]
    rfl
  simp only [analyticEntry,Formula.subst,graphSubst,List.map_cons,List.map_nil,shiftT2Lift,taggedEntrySubst,hW]
  rfl

def analyticEntryInner (eq oracle : Nat) (W F : Formula) (k z t : NTerm) : Formula :=
  .ex (.conj (graphAtom tableTagPR [k.rename Nat.succ] (t.rename Nat.succ))
    (.conj (graphAtom tableEnvPR [k.rename Nat.succ] (.var 0))
      (taggedEntry eq oracle W.shiftParams F (.var 0) (t.rename Nat.succ) (z.rename Nat.succ))))

theorem analyticEntryAtTag (eq oracle : Nat) (W F : Formula) (k z t : NTerm) :
    (Formula.ex (.conj (graphAtom tableTagPR [shiftT2 k] (.var 1))
      (.conj (graphAtom tableEnvPR [shiftT2 k] (.var 0))
        (taggedEntry eq oracle W.shiftParams.shiftParams F (.var 0) (.var 1) (shiftT2 z))))).at t=
      analyticEntryInner eq oracle W F k z t := by
  have hW : W.shiftParams.shiftParams.subst (subLift (subLift (argSub t)))=W.shiftParams := by
    simp only [Formula.shiftParams,shiftPredRename]
    change Candidates.paramSubst (Candidates.shiftPred (Candidates.shiftPred W)) (subLift (argSub t))=_
    rw [shiftPredUnder,Candidates.shiftPredAt]
  simp only [analyticEntryInner,Formula.at,Formula.subst,graphSubst,List.map_cons,List.map_nil,
    shiftT2,renameShiftSub,shiftCancel,taggedEntrySubst,hW]
  rfl

theorem analyticEntryAtEnv (eq oracle : Nat) (W F : Formula) (k z t e : NTerm) :
    (Formula.conj (graphAtom tableTagPR [k.rename Nat.succ] (t.rename Nat.succ))
      (.conj (graphAtom tableEnvPR [k.rename Nat.succ] (.var 0))
        (taggedEntry eq oracle W.shiftParams F (.var 0) (t.rename Nat.succ) (z.rename Nat.succ)))).at e=
      .conj (graphAtom tableTagPR [k] t)
        (.conj (graphAtom tableEnvPR [k] e) (taggedEntry eq oracle W F e t z)) := by
  have hW : W.shiftParams.subst (subLift (argSub e))=W := by
    rw [Formula.shiftParams,shiftPredRename]
    exact Candidates.shiftPredAt _ _
  simp only [Formula.at,Formula.subst,graphSubst,List.map_cons,List.map_nil,shiftCancel,taggedEntrySubst,hW]
  rfl

#print axioms analyticEntrySubst
end ParameterFreeReaders.Buchholz.ID.ND

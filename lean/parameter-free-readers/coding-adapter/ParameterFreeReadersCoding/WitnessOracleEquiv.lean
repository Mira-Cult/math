import ParameterFreeReadersCoding.WitnessOracleColumns
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem instSlice (W : Formula) (tag x : NTerm) (ρ : Nat→NTerm) :
    inst (slice W tag) x ρ=.ex (.conj
      (graphAtom pairIndexPR [(tag.subst ρ).rename Nat.succ,x.rename Nat.succ] (.var 0))
      (inst W (.var 0) (shiftAssignment ρ))) := by
  unfold slice inst
  simp only [Formula.subst,graphAtom,List.map_cons,List.map_nil,Formula.subst_comp,renameShiftSub]
  let σ : Nat→NTerm := fun | 0=>x | j+1=>ρ j
  have hTag : (tag.rename Nat.succ).subst σ=tag.subst ρ := by
    rw [NTerm.rename_subst]; rfl
  have hEnv : (fun n=>(match n with | 0=>NTerm.var 0 | j+1=>env 2 j).subst (subLift σ))=
    (fun | 0=>NTerm.var 0 | j+1=>shiftAssignment ρ j) := by
    funext n; cases n with
    | zero=>rfl
    | succ n=>
      simp only [env,NTerm.subst]
      rw [show 2+n=n+1+1 by omega]; rfl
  change Formula.ex (.conj (graphAtom pairIndexPR [((tag.rename Nat.succ).subst σ).rename Nat.succ,x.rename Nat.succ] (.var 0))
    (W.subst (fun n=>(match n with | 0=>NTerm.var 0 | j+1=>env 2 j).subst (subLift σ))))=_
  rw [hTag,hEnv]
  rfl

def sliceEquiv {A C : Formula} (d : InstEquiv B truth A C) (tag : NTerm) :
    InstEquiv B truth (slice A tag) (slice C tag) := by
  constructor <;> intro x ρ <;> rw [instSlice,instSlice]
  · exact mapEx _ _ (mapConjRight _ _ _ (d.1 (.var 0) (shiftAssignment ρ)))
  · exact mapEx _ _ (mapConjRight _ _ _ (d.2 (.var 0) (shiftAssignment ρ)))

/-- Selecting the family coordinate after introducing its fresh
numerical parameter reproduces the original binary family formula. -/
def freshFamilyEquiv (history : PR 2) (p : PR 3) (Q : Formula) :
    InstEquiv B (runtimeTruth history p) (slice (shiftPred (packFamily Q)) (.var 0)) Q := by
  unfold shiftPred
  rw [packFamilyParam]
  let V:=Q.subst (subLift (subLift (fun n=>.var (n+1))))
  change InstEquiv B (runtimeTruth history p) (slice (packFamily V) (.var 0)) Q
  have d:=sliceFamilyEquiv (B:=B) history p V (.var 0)
  have e : V.subst (fun | 0=>.var 0 | 1=>(NTerm.var 0).rename Nat.succ | i+2=>.var (i+1))=Q := by
    unfold V
    rw [Formula.subst_comp]
    have h : (fun n=>(subLift (subLift (fun n=>NTerm.var (n+1))) n).subst
      (fun | 0=>.var 0 | 1=>(NTerm.var 0).rename Nat.succ | i+2=>.var (i+1)))=NTerm.var := by
      funext n; cases n with
      | zero=>rfl
      | succ n=>cases n <;> rfl
    rw [h,Formula.subst_var]
  exact cast (congrArg (InstEquiv B (runtimeTruth history p) (slice (packFamily V) (.var 0))) e) d

inductive WitnessEquiv (B : Bank) (truth : Nat→List Nat→Bool) : WitnessData→WitnessData→Type where
  | dummy : WitnessEquiv B truth .dummy .dummy
  | arr {A K F G : Formula} {W V : WitnessData} :
      InstEquiv B truth A F → InstEquiv B truth K G → WitnessEquiv B truth W V →
      WitnessEquiv B truth (.arr A K W) (.arr F G V)
  | poly {A K F G : Formula} {W V : WitnessData} :
      InstEquiv B truth A F → InstEquiv B truth K G → WitnessEquiv B truth W V →
      WitnessEquiv B truth (.poly A K W) (.poly F G V)

noncomputable def WitnessEquiv.trans {A C E : WitnessData} (d : WitnessEquiv B truth A C) (e : WitnessEquiv B truth C E) :
    WitnessEquiv B truth A E := by
  induction d generalizing E with
  | dummy=>cases e; exact .dummy
  | arr hA hK hW ih=>
    cases e with
    | arr gA gK gW=>exact .arr (instEquivTrans hA gA) (instEquivTrans hK gK) (ih gW)
  | poly hA hK hW ih=>
    cases e with
    | poly gA gK gW=>exact .poly (instEquivTrans hA gA) (instEquivTrans hK gK) (ih gW)

noncomputable def WitnessEquiv.subst {A C : WitnessData} (d : WitnessEquiv B truth A C) (σ : Nat→NTerm) :
    WitnessEquiv B truth (A.subst σ) (C.subst σ) := by
  induction d generalizing σ with
  | dummy=>exact .dummy
  | arr hA hK hW ih=>exact .arr (instEquivParam hA σ) (instEquivParam hK σ) (ih (subLift σ))
  | poly hA hK hW ih=>exact .poly (instEquivParam hA σ) (instEquivParam hK σ) (ih (subLift σ))

noncomputable def unpackWitnessEquiv (A : NamedTy) {W V : Formula} (d : InstEquiv B truth W V) :
    WitnessEquiv B truth (unpackWitness A W) (unpackWitness A V) := by
  induction A generalizing W V with
  | nat | var | named=>exact .dummy
  | arr A C _ ih=>
    cases h:localBool (.arr A C) with
    | true=>simp only [unpackWitness,h,↓reduceIte]; exact .dummy
    | false=>
      simp only [unpackWitness,h,Bool.false_eq_true,↓reduceIte]
      exact .arr (sliceEquiv d (.num 0)) (sliceEquiv d (.num 1))
        (ih (sliceEquiv (instEquivParam (sliceEquiv d (.num 2)) _) (.var 0)))
  | all C ih=>
    exact .poly (sliceEquiv d (.num 0)) (sliceEquiv d (.num 1))
      (ih (sliceEquiv (instEquivParam (sliceEquiv d (.num 2)) _) (.var 0)))

/-- The nested family column unpacks coherently: select column two,
then select the new returned-value coordinate. -/
noncomputable def packedNextEquiv (history : PR 2) (p : PR 3)
    (A K : Formula) (W : WitnessData) :
    InstEquiv B (runtimeTruth history p)
      (slice (shiftPred (slice (packColumns A K (packFamily (packWitness W))) (.num 2))) (.var 0))
      (packWitness W) :=
  instEquivTrans
    (sliceEquiv (instEquivParam (columnEquiv history p A K (packFamily (packWitness W)) 2 (by decide)) _) (.var 0))
    (freshFamilyEquiv history p (packWitness W))

noncomputable def packedNormalizedEquiv (history : PR 2) (p : PR 3) (A : NamedTy) (W : WitnessData) :
    WitnessEquiv B (runtimeTruth history p)
      (unpackWitness A (packWitness (normalizeWitness A W))) (normalizeWitness A W) := by
  induction A generalizing W with
  | nat | var | named=>exact .dummy
  | arr A C _ ih=>
    cases h:localBool (.arr A C) with
    | true=>simp only [normalizeWitness,unpackWitness,h,↓reduceIte]; exact .dummy
    | false=>
      cases W with
      | dummy | poly _ _ _=>
        simp only [normalizeWitness,h,Bool.false_eq_true,↓reduceIte,packWitness,unpackWitness]
        exact .arr (columnEquiv history p _ _ _ 0 (by decide)) (columnEquiv history p _ _ _ 1 (by decide))
          (WitnessEquiv.trans (unpackWitnessEquiv C (packedNextEquiv history p _ _ _)) (ih .dummy))
      | arr Arg K W=>
        simp only [normalizeWitness,h,Bool.false_eq_true,↓reduceIte,packWitness,unpackWitness]
        exact .arr (columnEquiv history p _ _ _ 0 (by decide)) (columnEquiv history p _ _ _ 1 (by decide))
          (WitnessEquiv.trans (unpackWitnessEquiv C (packedNextEquiv history p _ _ _)) (ih W))
  | all C ih=>
    cases W with
    | dummy | arr _ _ _=>
      simp only [normalizeWitness,packWitness,unpackWitness]
      exact .poly (columnEquiv history p _ _ _ 0 (by decide)) (columnEquiv history p _ _ _ 1 (by decide))
        (WitnessEquiv.trans (unpackWitnessEquiv C (packedNextEquiv history p _ _ _)) (ih .dummy))
    | poly U K W=>
      simp only [normalizeWitness,packWitness,unpackWitness]
      exact .poly (columnEquiv history p _ _ _ 0 (by decide)) (columnEquiv history p _ _ _ 1 (by decide))
        (WitnessEquiv.trans (unpackWitnessEquiv C (packedNextEquiv history p _ _ _)) (ih W))

#print axioms packedNormalizedEquiv
#print axioms freshFamilyEquiv
end ParameterFreeReaders.Buchholz.ID.Candidates

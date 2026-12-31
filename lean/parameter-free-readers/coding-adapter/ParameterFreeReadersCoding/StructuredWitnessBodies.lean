import ParameterFreeReadersCoding.StructuredWitnessNumeric
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

theorem shiftPredAt (C : Formula) (t : NTerm) : paramSubst (shiftPred C) (argSub t)=C := by
  unfold shiftPred
  rw [paramSubstComp]
  change paramSubst C NTerm.var=C
  unfold paramSubst
  have h : subLift NTerm.var=NTerm.var := by funext i; cases i <;> rfl
  rw [h,Formula.subst_var]

theorem shiftFamilyAt (W : WitnessData) (t : NTerm) : W.shiftFamily.subst (subLift (argSub t))=W := by
  unfold WitnessData.shiftFamily
  rw [WitnessData.substComp]
  have h : (fun i=>(subLift shiftNum i).subst (subLift (argSub t)))=NTerm.var := by
    funext i
    cases i with
    | zero=>rfl
    | succ i=>rfl
  rw [h]
  induction W with
  | dummy=>rfl
  | arr a k W ih | poly a k W ih=>
    have hsub : subLift NTerm.var=NTerm.var := by funext i; cases i <;> rfl
    simp [WitnessData.subst,paramSubst,hsub,Formula.subst_var,ih]

theorem shiftExtend (U : Formula) (ρ : Nat→Formula) :
    shiftPred ∘ extendAssignment U ρ=extendAssignment (shiftPred U) (shiftPred ∘ ρ) := by
  funext i; cases i <;> rfl

def polyFailureBody (s : RuntimeSymbols) (C : NamedTy) (names ρ : Nat→Formula) (v : NTerm) (U K : Formula) (W : WitnessData) : Formula :=
  .conj (read (shiftPred K) (.var 0))
    (.conj (structuredGood s C (shiftPred ∘ names) (extendAssignment (shiftPred U) (shiftPred ∘ ρ)) (.var 0) W.shiftFamily)
      (openOK s (v.rename Nat.succ) (.var 0)).neg)

theorem structuredPoly (s : RuntimeSymbols) (C : NamedTy) (names ρ : Nat→Formula) (v : NTerm) (U K : Formula) (W : WitnessData) :
    structuredBad s (.all C) names ρ v (.poly U K W)=.disj (.arith s.poly [v] false) (.ex (polyFailureBody s C names ρ v U K W)) := by
  simp only [structuredBad,polyFailureBody,structuredGood,shiftTwicePred,shiftAssignments]
  rw [shiftExtend]
  rfl

theorem polyBodyAt (s : RuntimeSymbols) (C : NamedTy) (ha : C.general) (names ρ : Nat→Formula) (v k : NTerm)
    (U K : Formula) (W : WitnessData) :
    (polyFailureBody s C names ρ v U K W).at k=
      .conj (read K k) (.conj (structuredGood s C names (extendAssignment U ρ) k W) (openOK s v k).neg) := by
  simp only [polyFailureBody,Formula.at,Formula.subst,Formula.neg_subst,readSubst,shiftPredAt,structuredGoodNumSubst _ _ ha,openOK_subst,extendAssignmentSubst,shiftFamilyAt]
  have h (f : Nat→Formula) : (fun i=>paramSubst ((shiftPred ∘ f) i) (argSub k))=f := by funext i; exact shiftPredAt _ _
  rw [h names,h ρ]
  have hv : (v.rename Nat.succ).subst (argSub k)=v := by rw [NTerm.rename_subst]; exact NTerm.subst_var v
  rw [hv]
  rfl

/-- Body of the two literal existential fields of a nonlocal arrow
negative witness, after the first argument field has been fixed. -/
def arrFailureK (s : RuntimeSymbols) (A C : NamedTy) (names ρ : Nat→Formula) (v a : NTerm) (Arg K : Formula) (W : WitnessData) : Formula :=
  .conj (read (shiftPred Arg) (a.rename Nat.succ))
    (.conj (read (shiftPred K) (.var 0))
      (.conj (read (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ) A) (a.rename Nat.succ))
        (.conj (structuredGood s C (shiftPred ∘ names) (shiftPred ∘ ρ) (.var 0) W.shiftFamily)
          (callOK s (v.rename Nat.succ) (a.rename Nat.succ) (.var 0)).neg)))

def arrFailureA (s : RuntimeSymbols) (A C : NamedTy) (names ρ : Nat→Formula) (v : NTerm) (Arg K : Formula) (W : WitnessData) : Formula :=
  .ex (arrFailureK s A C (shiftPred ∘ names) (shiftPred ∘ ρ) (v.rename Nat.succ) (.var 0) (shiftPred Arg) (shiftPred K) W.shiftFamily)

theorem structuredArr (s : RuntimeSymbols) (A C : NamedTy) (h : ¬(NamedTy.arr A C).localType)
    (names ρ : Nat→Formula) (v : NTerm) (Arg K : Formula) (W : WitnessData) :
    structuredBad s (.arr A C) names ρ v (.arr Arg K W)=
      .disj (.arith s.lambda [v] false) (.ex (arrFailureA s A C names ρ v Arg K W)) := by
  have hb : localBool (.arr A C)=false := by
    cases he:localBool (.arr A C) with
    | false=>rfl
    | true=>exact False.elim (h ((localBoolExact _).mp he))
  simp only [structuredBad,hb,Bool.false_eq_true,↓reduceIte,arrFailureA,arrFailureK,structuredGood,shiftTwicePred,shiftAssignments,Function.comp_def]
  rfl

theorem arrBodyAAt (s : RuntimeSymbols) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (names ρ : Nat→Formula) (v a : NTerm) (Arg K : Formula) (W : WitnessData) :
    (arrFailureA s A C names ρ v Arg K W).at a=.ex (arrFailureK s A C names ρ v a Arg K W) := by
  simp only [arrFailureA,arrFailureK,Formula.at,Formula.subst,Formula.neg_subst,readSubst,structuredGoodNumSubst _ _ hc,callOK_subst,renameShiftSub]
  have h (T : Formula) : paramSubst (shiftPred (shiftPred T)) (subLift (argSub a))=shiftPred T := by
    rw [shiftPredUnder,shiftPredAt]
  rw [h,h]
  have hn (f : Nat→Formula) : (fun i=>paramSubst ((shiftPred ∘ (shiftPred ∘ f)) i) (subLift (argSub a)))=shiftPred ∘ f := by
    funext i; exact h _
  rw [localPred_param _ _ _ _ ha,hn names,hn ρ]
  rw [WitnessData.shiftFamilyUnder,shiftFamilyAt]
  have hv : (v.rename Nat.succ).subst (argSub a)=v := by rw [NTerm.rename_subst]; exact NTerm.subst_var v
  rw [hv]
  rfl

theorem arrBodyKAt (s : RuntimeSymbols) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (names ρ : Nat→Formula) (v a k : NTerm) (Arg K : Formula) (W : WitnessData) :
    (arrFailureK s A C names ρ v a Arg K W).at k=
      .conj (read Arg a) (.conj (read K k) (.conj (read (localPred s names ρ A) a)
        (.conj (structuredGood s C names ρ k W) (callOK s v a k).neg))) := by
  simp only [arrFailureK,Formula.at,Formula.subst,Formula.neg_subst,readSubst,structuredGoodNumSubst _ _ hc,callOK_subst,shiftPredAt,shiftFamilyAt]
  have h (f : Nat→Formula) : (fun i=>paramSubst ((shiftPred ∘ f) i) (argSub k))=f := by funext i; exact shiftPredAt _ _
  rw [localPred_param _ _ _ _ ha,h names,h ρ]
  have hv : ∀ v : NTerm,(v.rename Nat.succ).subst (argSub k)=v := by intro v; rw [NTerm.rename_subst]; exact NTerm.subst_var v
  simp only [hv]; rfl

#print axioms polyBodyAt
#print axioms arrBodyAAt
#print axioms arrBodyKAt
end ParameterFreeReaders.Buchholz.ID.Candidates

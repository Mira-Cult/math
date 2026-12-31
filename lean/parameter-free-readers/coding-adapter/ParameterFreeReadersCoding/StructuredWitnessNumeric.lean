import ParameterFreeReadersCoding.StructuredWitnessSubstitution
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates

theorem paramSubstComp (C : Formula) (σ τ : Nat→NTerm) :
    paramSubst (paramSubst C σ) τ=paramSubst C (fun n=>(σ n).subst τ) := by
  unfold paramSubst
  rw [Formula.subst_comp,←subLiftComp]

theorem readSubst (C : Formula) (v : NTerm) (σ : Nat→NTerm) :
    (read C v).subst σ=read (paramSubst C σ) (v.subst σ) := by
  unfold read
  rw [inst_subst,inst_param]
  congr 1
  funext i
  exact (NTerm.subst_var (σ i)).symm

theorem shiftPredUnder (C : Formula) (σ : Nat→NTerm) :
    paramSubst (shiftPred C) (subLift σ)=shiftPred (paramSubst C σ) := by
  unfold shiftPred
  rw [paramSubstComp,paramSubstComp]
  congr 1

theorem WitnessData.substComp (W : WitnessData) (σ τ : Nat→NTerm) :
    (W.subst σ).subst τ=W.subst (fun n=>(σ n).subst τ) := by
  induction W generalizing σ τ with
  | dummy=>rfl
  | arr a k W ih | poly a k W ih=>
    simp only [WitnessData.subst,paramSubstComp,ih,←subLiftComp]

theorem WitnessData.shiftFamilyUnder (W : WitnessData) (σ : Nat→NTerm) :
    (W.shiftFamily).subst (subLift (subLift σ))=(W.subst (subLift σ)).shiftFamily := by
  unfold WitnessData.shiftFamily
  rw [WitnessData.substComp,WitnessData.substComp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>
    change (NTerm.var (i+1+1)).subst (subLift (subLift σ))=((σ i).rename Nat.succ).subst (subLift shiftNum)
    rw [renameShiftSub]
    change ((σ i).rename Nat.succ).rename Nat.succ=((σ i).subst (NTerm.var ∘ Nat.succ)).rename Nat.succ
    rw [←NTerm.rename_as_subst (σ i) Nat.succ]

theorem shiftAssignmentsUnder (ρ : Nat→Formula) (σ : Nat→NTerm) (n : Nat) :
    (fun i=>paramSubst (shiftAssignments ρ n i) (liftN n σ))=
      shiftAssignments (fun i=>paramSubst (ρ i) σ) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    simp only [shiftAssignments,liftN,Function.comp_def]
    funext i
    rw [shiftPredUnder]
    exact congrArg shiftPred (congrFun ih i)

theorem shiftTwiceUnder (C : Formula) (σ : Nat→NTerm) :
    paramSubst (shiftTwicePred C) (liftN 2 σ)=shiftTwicePred (paramSubst C σ) := by
  simp only [shiftTwicePred,liftN,shiftPredUnder]

theorem extendAssignmentSubst (U : Formula) (ρ : Nat→Formula) (σ : Nat→NTerm) :
    (fun i=>paramSubst (extendAssignment U ρ i) σ)=extendAssignment (paramSubst U σ) (fun i=>paramSubst (ρ i) σ) := by
  funext i; cases i <;> rfl

/-- Exact ambient-number substitution throughout the structured bad
witness formula, preserving all nested family index binders. -/
theorem structuredBadNumSubst (s : RuntimeSymbols) (a : NamedTy) (ha : a.general)
    (names ρ : Nat→Formula) (v : NTerm) (W : WitnessData) (σ : Nat→NTerm) :
    (structuredBad s a names ρ v W).subst σ =
      structuredBad s a (fun i=>paramSubst (names i) σ) (fun i=>paramSubst (ρ i) σ) (v.subst σ) (W.subst σ) := by
  induction a generalizing names ρ v W σ with
  | nat | var | named=>
    simp only [structuredBad,Formula.neg_subst,readSubst]
    rfl
  | arr A C ia ic=>
    simp only [NamedTy.general] at ha
    by_cases h : (NamedTy.arr A C).localType
    · rw [structuredBadLocal _ _ h,structuredBadLocal _ _ h,Formula.neg_subst,readSubst,localPred_param _ _ _ _ h]
    · have hb : localBool (.arr A C)=false := by
        cases he:localBool (.arr A C) with
        | false=>rfl
        | true=>exact False.elim (h ((localBoolExact _).mp he))
      cases W with
      | dummy=>simp [structuredBad,hb,WitnessData.subst,Formula.subst]
      | poly U K W=>simp [structuredBad,hb,WitnessData.subst,Formula.subst]
      | arr a k W=>
        simp only [structuredBad,hb,Bool.false_eq_true,↓reduceIte,Formula.subst,WitnessData.subst,List.map_cons,List.map_nil,readSubst,Formula.neg_subst,retOK_subst,callOK_subst,renameShiftSub]
        rw [show paramSubst (shiftTwicePred a) (subLift (subLift σ))=shiftTwicePred (paramSubst a σ) from shiftTwiceUnder a σ]
        rw [show paramSubst (shiftTwicePred k) (subLift (subLift σ))=shiftTwicePred (paramSubst k σ) from shiftTwiceUnder k σ]
        rw [localPred_param _ _ _ _ ha.1]
        rw [show (fun i=>paramSubst (shiftAssignments names 2 i) (subLift (subLift σ)))=_ from shiftAssignmentsUnder names σ 2]
        rw [show (fun i=>paramSubst (shiftAssignments ρ 2 i) (subLift (subLift σ)))=_ from shiftAssignmentsUnder ρ σ 2]
        rw [ic ha.2]
        rw [show (fun i=>paramSubst (shiftAssignments names 3 i) (subLift (subLift (subLift σ))))=_ from shiftAssignmentsUnder names σ 3]
        rw [show (fun i=>paramSubst (shiftAssignments ρ 3 i) (subLift (subLift (subLift σ))))=_ from shiftAssignmentsUnder ρ σ 3]
        rw [WitnessData.shiftFamilyUnder,WitnessData.shiftFamilyUnder]
        rfl
  | all C ic=>
    simp only [NamedTy.general] at ha
    cases W with
    | dummy | arr _ _ _=>simp [structuredBad,WitnessData.subst,Formula.subst]
    | poly U K W=>
      simp only [structuredBad,WitnessData.subst,Formula.subst,List.map_cons,List.map_nil,readSubst,Formula.neg_subst,retOK_subst,openOK_subst,renameShiftSub]
      rw [shiftPredUnder]
      rw [ic ha,extendAssignmentSubst]
      rw [show paramSubst (shiftTwicePred U) (subLift (subLift σ))=_ from shiftTwiceUnder U σ]
      rw [show (fun i=>paramSubst (shiftAssignments names 2 i) (subLift (subLift σ)))=_ from shiftAssignmentsUnder names σ 2]
      rw [show (fun i=>paramSubst (shiftAssignments ρ 2 i) (subLift (subLift σ)))=_ from shiftAssignmentsUnder ρ σ 2]
      rw [WitnessData.shiftFamilyUnder]
      rfl

/-- Ambient numeric transport of the entire witnessed-good formula.
The family index is protected by one additional lift. -/
theorem structuredGoodNumSubst (s : RuntimeSymbols) (a : NamedTy) (ha : a.general)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) (σ : Nat→NTerm) :
    (structuredGood s a names ρ k W).subst σ =
      structuredGood s a (fun i=>paramSubst (names i) σ) (fun i=>paramSubst (ρ i) σ) (k.subst σ) (W.subst (subLift σ)) := by
  simp only [structuredGood,Formula.subst,retOK_subst,renameShiftSub]
  rw [structuredBadNumSubst s a ha]
  have h (f : Nat→Formula) : (fun i=>paramSubst ((shiftPred ∘ f) i) (subLift σ)) =
    shiftPred ∘ (fun i=>paramSubst (f i) σ) := by
    funext i; exact shiftPredUnder _ _
  rw [h names,h ρ]
  rfl

#print axioms structuredBadNumSubst
#print axioms structuredGoodNumSubst
end ParameterFreeReaders.Buchholz.ID.Candidates

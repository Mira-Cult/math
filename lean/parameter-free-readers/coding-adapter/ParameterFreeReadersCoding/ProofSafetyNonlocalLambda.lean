import ParameterFreeReadersCoding.ProofSafetyLambdaBody
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 1024
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge Aperture.KB
variable {B : Bank}
private theorem envRosterNegShift (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ))) (e.rename Nat.succ) NTerm.var).map Formula.neg=
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>(x.rename Nat.succ).neg) := by
  rw [←envRosterShift s Γ hΓ names ρ e,List.map_map]
  rfl
attribute [local simp] envRosterNegShift localReadShift structuredGoodRename envRosterShift PRSource.graphRename PRSource.graphBody retOK_rename evalRenameSafety
attribute [local simp] NamedTy.general
private theorem callOKRenameSafety (s : RuntimeSymbols) (v a k : NTerm) :
    (callOK s v a k).rename Nat.succ=callOK s (v.rename Nat.succ) (a.rename Nat.succ) (k.rename Nat.succ) := by
  rw [Formula.rename_as_subst,callOK_subst]
  rfl
private theorem envRosterNegShiftTwice (s : RuntimeSymbols) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (names ρ : Nat→Formula) (e : NTerm) :
    (envRoster (Γ.map (localPred s (shiftPred ∘ (shiftPred ∘ names)) (shiftPred ∘ (shiftPred ∘ ρ)))) ((e.rename Nat.succ).rename Nat.succ) NTerm.var).map Formula.neg=
      (envRoster (Γ.map (localPred s names ρ)) e NTerm.var).map (fun x=>((x.rename Nat.succ).rename Nat.succ).neg) := by
  rw [←envRosterShift s Γ hΓ (shiftPred ∘ names) (shiftPred ∘ ρ) (e.rename Nat.succ),←envRosterShift s Γ hΓ names ρ e,List.map_map,List.map_map]
  rfl
theorem lamBadElimWith_safe {Adm : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy) (hΓ : ∀ a∈Γ,a.localType)
    (A C : NamedTy) (ha : A.localType) (hc : C.general) (hn : ¬(NamedTy.arr A C).localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith Adm B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C)
    (names : Nat→Formula) (hnames : Adm.holds names) (ρ : Nat→Formula) (e v : NTerm) (W : WitnessData) (Q : Formula)
    (allow : Nat→Bool) (hs : ∀ N hn R e k W,(sub N hn R e k W).leastAllowed allow=true) :
    (lamBadElimWith history p i t Γ hΓ A C ha hc hn hB hi sub names hnames ρ e v W Q).leastAllowed allow=true := by
  have hb : localBool (.arr A C)=false := by
    cases h:localBool (.arr A C) with
    | false=>rfl
    | true=>exact False.elim (hn ((localBoolExact _).mp h))
  cases W <;> simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [lamBadElimWith, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]
  all_goals repeat' first
    | assumption
    | strip_proof_cast
    | apply_proof_safety
    | apply_support_assumption
    | (intro)
    | singleton_roster_eq
    | subst_proof_index
    | constructor
    | split
    | (simp only [List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at *; subst_vars)
    | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def, StandardProof.leastAllowed, *]
  all_goals first
    | exact envRosterNegShift (codedRuntimeSymbols i) Γ hΓ names ρ e
    | exact envRosterNegShiftTwice (codedRuntimeSymbols i) Γ hΓ names ρ e
    | (rw [structuredArr _ _ _ hn])
    | (simp only [structuredBad,hb,Bool.false_eq_true,↓reduceIte])
    | rfl
attribute [simp] lamBadElimWith_safe
theorem SourceWith.lamNonlocal_safe {B : Bank} {M : NameAdmission} (history : PR 2) (p : PR 3) (i t : Nat) (Γ : List NamedTy)
    (hΓ : ∀ a∈Γ,a.localType) (A C : NamedTy) (ha : A.localType) (hc : C.general) (hnL : ¬(NamedTy.arr A C).localType)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length)
    (sub : SourceWith M B (runtimeTruth history p) (codedRuntimeSymbols i) (A::Γ) t C)
    (allow : Nat→Bool) (hs : ∀ N hn R e k W,(sub N hn R e k W).leastAllowed allow=true)
    (names : Nat→Formula) (hn : M.holds names) (ρ : Nat→Formula) (e k : NTerm) (W : WitnessData) :
    (SourceWith.lamNonlocal history p i t Γ hΓ A C ha hc hnL hB hi sub names hn ρ e k W).leastAllowed allow=true := by
  simp (disch := (first | assumption | rfl | simp [Formula.neg_neg, Formula.neg_subst, Formula.neg_rename, List.map_map, Function.comp_def])) [SourceWith.lamNonlocal, ND.mergeDisj, ND.implicationApply, ND.universalApply, StandardProof.leastAllowed, id, *]
  all_goals repeat' first
    | assumption
    | strip_proof_cast
    | apply_proof_safety
    | apply_support_assumption
    | (intro)
    | singleton_roster_eq
    | subst_proof_index
    | constructor
    | split
    | (simp only [List.mem_singleton,List.mem_cons,List.not_mem_nil,or_false] at *; subst_vars)
    | simp [Formula.neg_neg,Formula.neg_subst,Formula.neg_rename,List.map_map,Function.comp_def,StandardProof.leastAllowed, *]
  all_goals first
    | exact congrArg Formula.neg (structuredGoodRename (codedRuntimeSymbols i) (.arr A C) ⟨ha,hc⟩ names ρ k W).symm
    | exact envRosterNegShift (codedRuntimeSymbols i) Γ hΓ names ρ e
attribute [simp] SourceWith.lamNonlocal_safe
#print axioms lamBadBodyWith_safe
#print axioms lamBadElimWith_safe
#print axioms SourceWith.lamNonlocal_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

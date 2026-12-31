import ParameterFreeReadersCoding.ProofSafetyPositiveWitness
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 150000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
variable {B : Bank}
attribute [local simp] instRename compRename PRSource.graphRename PRSource.graphBody retOK_rename evalRenameSafety structuredGoodRename localReadGood compShiftPred singletonShift localReadShift shiftLocal shiftExtend specWitness
theorem structuredBadRenameSafety (s : RuntimeSymbols) (a : NamedTy) (ha : a.general) (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    (structuredBad s a names ρ k W).rename Nat.succ=
      structuredBad s a (shiftPred ∘ names) (shiftPred ∘ ρ) (k.rename Nat.succ) (W.subst shiftNum) := by
  rw [Formula.rename_as_subst,structuredBadNumSubst _ _ ha,NTerm.rename_as_subst]
  rfl
private theorem renameDisjSafety (P Q : Formula) (f : Nat→Nat) :
    (P.disj Q).rename f=(P.rename f).disj (Q.rename f) := rfl
private theorem renameConjSafety (P Q : Formula) (f : Nat→Nat) :
    (P.conj Q).rename f=(P.rename f).conj (Q.rename f) := rfl
private theorem paramShiftSafety (P : Formula) : paramSubst P shiftNum=shiftPred P := rfl
private theorem substShiftSafety (P : Formula) : P.subst (fun i=>NTerm.var i.succ)=P.rename Nat.succ := by rw [Formula.rename_as_subst];rfl
private theorem compRenamedVarSafety (s : RuntimeSymbols) (C : Formula) (t e : NTerm) :
    comp s C t e (fun i=>(NTerm.var i).rename Nat.succ)=comp s (shiftPred C) t e NTerm.var :=
  compShiftPred s C t e
private theorem compShiftVarSafety (s : RuntimeSymbols) (C : Formula) (t e : NTerm) :
    comp s C t e (fun i=>NTerm.var i.succ)=comp s (shiftPred C) t e NTerm.var := compShiftPred s C t e
private theorem paramShiftLambdaSafety (P : Formula) : paramSubst P (fun i=>NTerm.var i.succ)=shiftPred P := rfl
private theorem numericSubstVarSafety (i : Nat) : (NTerm.var i).subst (fun j=>NTerm.var j.succ)=NTerm.var i.succ := rfl
theorem argWitnessCore_safe (history : PR 2) (p : PR 3) (i x : Nat) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hn : ¬(NamedTy.arr A C).localType) (names ρ : Nat→Formula) (e k q : NTerm) (W : WitnessData)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (allow : Nat→Bool) :
    (argWitnessCore history p i x A C ha hc hn names ρ e k q W hB hi).leastAllowed allow=true := by
  unfold argWitnessCore
  apply structuredGoodIntro_safe
  simp only
  repeat' first
    | strip_proof_cast
    | apply_proof_safety
    | apply_support_assumption
    | simp only [id,StandardProof.leastAllowed,Bool.and_eq_true]
    | singleton_roster_eq
    | subst_proof_index
    | (intro)
    | split
    | apply And.intro
    | simp only [List.map_cons,List.map_nil,List.map_map,Formula.neg_rename,structuredGoodRename _ _ hc,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,Function.comp_def]
  all_goals repeat' apply And.intro
  all_goals (try simp only [substShiftSafety,renameDisjSafety,renameConjSafety,structuredBadRenameSafety _ _ (show (NamedTy.arr A C).general from ⟨ha,hc⟩),compRenamedVarSafety,compShiftVarSafety,compShiftPred,paramShiftSafety,paramShiftLambdaSafety,numericSubstVarSafety,localReadGood _ _ ha,Formula.neg_neg,shiftLocal _ _ _ _ ha,singletonShift,appWitness,retOK_rename,WitnessData.subst,renameVarSafety,renameNumSafety,Function.comp_def]) <;> rfl
attribute [simp] argWitnessCore_safe
#print axioms argWitnessCore_safe
end ParameterFreeReaders.Buchholz.ID.Candidates

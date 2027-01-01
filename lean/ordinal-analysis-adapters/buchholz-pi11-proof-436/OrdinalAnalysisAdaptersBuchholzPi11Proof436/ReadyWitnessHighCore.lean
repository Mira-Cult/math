import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyGraphTransport
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyDeriveDischarge
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
set_option warning.simp.otherHead false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
@[local simp] theorem shiftExtendExpandedReady (U : Formula) (ρ : Nat→Formula) :
    (fun i=>shiftPred (extendAssignment U ρ i))=extendAssignment (shiftPred U) (fun i=>shiftPred (ρ i)) := shiftExtend U ρ
@[local simp] theorem renameVarHighReady (f : Nat→Nat) (a : Nat) : (NTerm.var a).rename f=.var (f a) := rfl
@[local simp] theorem renameNumHighReady (f : Nat→Nat) (a : Nat) : (NTerm.num a).rename f=.num a := rfl
attribute [local simp] Formula.rename graphOK_shift graphBadBodyAt structuredGoodAt structuredPoly polyBodyAt structuredArr arrBodyAAt arrBodyKAt readSingleton memberBodyAt familyBodyAt sliceBodyAt familyMemberRename familyInRename sliceInRename instFamily readSliceFamily instRename compRename PRSource.graphRename retOK_rename structuredGoodRename specializationGood localReadGood compShiftPred singletonShift localReadShift inst2_rename shiftLocal shiftExtend specWitness PRSource.graphBody
variable {B : Bank} {truth : Nat→List Nat→Bool}
theorem structuredGoodElim_ready (s : RuntimeSymbols) (a : NamedTy) (ha : a.general) (names ρ : Nat→Formula)
    (v k : NTerm) (W : WitnessData) (Γ : Sequent)
    (g : ND.Derives B truth Γ (structuredGood s a names ρ k W))
    (history : PR 2) (op : PR 3) (hg : PRAReady history op g) :
    PRAReady history op (structuredGoodElim s a ha names ρ v k W Γ g) := by
  unfold structuredGoodElim
  simp only
  strip_ready_cast
  · rw [structuredGoodAt _ _ ha]
  · apply ND.allElim_ready
    exact hg
derive_ready structuredGoodIntro
theorem polyWitnessIntro_ready (s : RuntimeSymbols) (C : NamedTy) (ha : C.general) (names ρ : Nat→Formula) (v k : NTerm)
    (U K : Formula) (W : WitnessData) (Γ : Sequent)
    (hk : ND.Derives B truth Γ (read K k))
    (hg : ND.Derives B truth Γ (structuredGood s C names (extendAssignment U ρ) k W))
    (hbad : ND.Derives B truth Γ (openOK s v k).neg)
    (history : PR 2) (op : PR 3) (rK : PRAReady history op hk) (rG : PRAReady history op hg)
    (rB : PRAReady history op hbad) :
    PRAReady history op (polyWitnessIntro s C ha names ρ v k U K W Γ hk hg hbad) := by
  unfold polyWitnessIntro
  all_goals (repeat' first
    | assumption | strip_ready_id | strip_ready_cast | apply_proof_ready | rfl
    | simp [structuredPoly,polyBodyAt _ _ ha])

theorem arrWitnessIntro_ready (s : RuntimeSymbols) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hn : ¬(NamedTy.arr A C).localType) (names ρ : Nat→Formula) (v a k : NTerm)
    (Arg K : Formula) (W : WitnessData) (Γ : Sequent)
    (hArg : ND.Derives B truth Γ (read Arg a)) (hK : ND.Derives B truth Γ (read K k))
    (hA : ND.Derives B truth Γ (read (localPred s names ρ A) a))
    (hG : ND.Derives B truth Γ (structuredGood s C names ρ k W))
    (hBad : ND.Derives B truth Γ (callOK s v a k).neg)
    (history : PR 2) (op : PR 3) (rArg : PRAReady history op hArg) (rK : PRAReady history op hK)
    (rA : PRAReady history op hA) (rG : PRAReady history op hG) (rBad : PRAReady history op hBad) :
    PRAReady history op (arrWitnessIntro s A C ha hc hn names ρ v a k Arg K W Γ hArg hK hA hG hBad) := by
  unfold arrWitnessIntro
  all_goals (repeat' first
    | assumption | strip_ready_id | strip_ready_cast | apply_proof_ready | rfl
    | simp [structuredArr _ _ _ hn,arrBodyAAt _ _ _ ha hc,arrBodyKAt _ _ _ ha hc])

theorem singletonWitness_ready (history : PR 2) (p : PR 3) (k : NTerm) (Γ : Sequent) :
    PRAReady history p (singletonWitness (B:=B) history p k Γ) := by
  unfold singletonWitness
  all_goals (repeat' first | strip_ready_id | strip_ready_cast | apply_proof_ready | rfl | simp [readSingleton])
  apply clauseProofOfModel
  · simp [Formula.arithmeticLiteral]
  · intro M _ _ ν
    exact ⟨_,List.mem_cons_self,(eqAtomModel history p k k ν).mpr rfl⟩

derive_ready em
derive_ready familyIntro
derive_ready sliceIntro
derive_ready sliceElim
@[local simp] theorem instantiatedGoodRenameReady (s : RuntimeSymbols) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    (structuredGood s (C.instantiate D) names ρ k W).rename Nat.succ=
      structuredGood s (C.instantiate D) (shiftPred ∘ names) (shiftPred ∘ ρ) (k.rename Nat.succ) W.shiftFamily :=
  structuredGoodRename s _ (instantiatedGeneral C D hc hd) names ρ k W
derive_ready_discharge Closure.openingGoodCore
theorem structuredBadRenameReadyFinal (s : RuntimeSymbols) (a : NamedTy) (ha : a.general) (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) :
    (structuredBad s a names ρ k W).rename Nat.succ=
      structuredBad s a (shiftPred ∘ names) (shiftPred ∘ ρ) (k.rename Nat.succ) (W.subst shiftNum) := by
  rw [Formula.rename_as_subst,structuredBadNumSubst _ _ ha,NTerm.rename_as_subst]
  rfl
private theorem renameDisjReadyFinal (P Q : Formula) (f : Nat→Nat) :
    (P.disj Q).rename f=(P.rename f).disj (Q.rename f) := rfl
private theorem renameConjReadyFinal (P Q : Formula) (f : Nat→Nat) :
    (P.conj Q).rename f=(P.rename f).conj (Q.rename f) := rfl
private theorem paramShiftReadyFinal (P : Formula) : paramSubst P shiftNum=shiftPred P := rfl
private theorem substShiftReadyFinal (P : Formula) : P.subst (fun i=>NTerm.var i.succ)=P.rename Nat.succ := by rw [Formula.rename_as_subst];rfl
private theorem compRenamedVarReadyFinal (s : RuntimeSymbols) (C : Formula) (t e : NTerm) :
    comp s C t e (fun i=>(NTerm.var i).rename Nat.succ)=comp s (shiftPred C) t e NTerm.var :=
  compShiftPred s C t e
private theorem compShiftVarReadyFinal (s : RuntimeSymbols) (C : Formula) (t e : NTerm) :
    comp s C t e (fun i=>NTerm.var i.succ)=comp s (shiftPred C) t e NTerm.var := compShiftPred s C t e
private theorem paramShiftLambdaReadyFinal (P : Formula) : paramSubst P (fun i=>NTerm.var i.succ)=shiftPred P := rfl
private theorem numericSubstVarReadyFinal (i : Nat) : (NTerm.var i).subst (fun j=>NTerm.var j.succ)=NTerm.var i.succ := rfl
theorem Closure.argWitnessCore_ready (history : PR 2) (p : PR 3) (i x : Nat) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hn : ¬(NamedTy.arr A C).localType) (names ρ : Nat→Formula) (e k q : NTerm) (W : WitnessData)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (hReady : ClosureReady history p i hB) :
    PRAReady history p (Closure.argWitnessCore history p i x A C ha hc hn names ρ e k q W hB hi) := by
  unfold Closure.argWitnessCore
  apply structuredGoodIntro_ready
  simp only
  all_goals (repeat' first
    | assumption
    | strip_ready_id
    | strip_ready_cast
    | apply_proof_ready
    | apply_ready_assumption
    | singleton_roster_eq
    | subst_proof_index
    | intro_ready_aux
    | split
    | apply And.intro
    | simp only [List.map_cons,List.map_nil,List.map_map,Formula.neg_rename,structuredGoodRename _ _ hc,compRename,PRSource.graphRename,PRSource.graphBody,retOK_rename,Function.comp_def])
  all_goals repeat' apply And.intro
  all_goals (try simp only [substShiftReadyFinal,renameDisjReadyFinal,renameConjReadyFinal,structuredBadRenameReadyFinal _ _ (show (NamedTy.arr A C).general from ⟨ha,hc⟩),compRenamedVarReadyFinal,compShiftVarReadyFinal,compShiftPred,paramShiftReadyFinal,paramShiftLambdaReadyFinal,numericSubstVarReadyFinal,localReadGood _ _ ha,Formula.neg_neg,shiftLocal _ _ _ _ ha,singletonShift,appWitness,retOK_rename,WitnessData.subst,renameVarHighReady,renameNumHighReady,Function.comp_def]) <;> rfl

#print axioms Closure.openingGoodCore_ready
#print axioms Closure.argWitnessCore_ready
end ParameterFreeReaders.Buchholz.ID.Candidates

import ParameterFreeReadersCoding.SpecWitnessRule
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp orLeft orRight orElim weaken existsElim andLeft andRight negIntro)
variable {B : Bank}

theorem localReadGood (s : RuntimeSymbols) (a : NamedTy) (ha : a.localType) (names ρ : Nat→Formula) (k : NTerm) :
    (inst (good s (localPred s names ρ a)) k NTerm.var).neg =
      .ex (.conj (read (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ) a) (.var 0))
        (retOK s (.var 0) (k.rename Nat.succ)).neg) := by
  rw [instGood]
  simp only [ND.imp,Formula.neg,Formula.neg_neg]
  rw [←shiftLocal _ _ _ _ ha]
  unfold read shiftPred
  rw [inst_param]
  rfl

theorem compShiftPred (s : RuntimeSymbols) (C : Formula) (t e : NTerm) :
    comp s C t e (shiftAssignment NTerm.var)=comp s (shiftPred C) t e NTerm.var := by
  unfold comp
  unfold shiftPred
  rw [←good_param]
  rw [inst_param]
  rfl

theorem singletonShift (k : NTerm) : shiftPred (singletonPred k)=singletonPred (k.rename Nat.succ) := by
  unfold shiftPred paramSubst singletonPred
  simp only [Formula.subst,List.map_cons,List.map_nil,renameShiftSub]
  rfl

theorem localReadShift (s : RuntimeSymbols) (A : NamedTy) (ha : A.localType) (names ρ : Nat→Formula) (a : NTerm) :
    (read (localPred s names ρ A) a).rename Nat.succ =
      read (localPred s (shiftPred ∘ names) (shiftPred ∘ ρ) A) (a.rename Nat.succ) := by
  rw [Formula.rename_as_subst,readSubst]
  rw [←shiftLocal _ _ _ _ ha]
  rfl

def appWitness (s : RuntimeSymbols) (A : NamedTy) (names ρ : Nat→Formula) (k : NTerm) (W : WitnessData) : WitnessData :=
  .arr (shiftPred (localPred s names ρ A)) (singletonPred (k.rename Nat.succ)) W.shiftFamily

/-- Nonlocal application: the argument witness field contains all local
candidate values. No selection of a set of counterexamples is needed. -/
def argWitnessCore (history : PR 2) (p : PR 3) (i x : Nat) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hn : ¬(NamedTy.arr A C).localType) (names ρ : Nat→Formula) (e k q : NTerm) (W : WitnessData)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) (localPred (codedRuntimeSymbols i) names ρ A) (.num x) e NTerm.var,
       structuredGood (codedRuntimeSymbols i) C names ρ k W,graphAtom argFramePR [.num x,e,k] q]
      (structuredGood (codedRuntimeSymbols i) (.arr A C) names ρ q (appWitness (codedRuntimeSymbols i) A names ρ k W)) := by
  let s := codedRuntimeSymbols i
  apply structuredGoodIntro
  simp only [List.map_cons,List.map_nil,compRename,structuredGoodRename _ _ hc,graphRename]
  let names' := shiftPred ∘ names
  let ρ' := shiftPred ∘ ρ
  let e' := e.rename Nat.succ
  let k' := k.rename Nat.succ
  let q' := q.rename Nat.succ
  let W' := W.shiftFamily
  let X := comp s (localPred s names' ρ' A) (.num x) e' NTerm.var
  change Derives B (runtimeTruth history p)
    [comp s (localPred s names ρ A) (.num x) e' (shiftAssignment NTerm.var),_,
      graphAtom argFramePR [.num x,e',k'] q'] _
  rw [compShiftPred,shiftLocal _ _ _ _ ha]
  let H := structuredGood s C names' ρ' k' W'
  let G := graphAtom argFramePR [.num x,e',k'] q'
  let Γ : Sequent := [X,H,G]
  let Bad := structuredBad s (.arr A C) names' ρ' (.var 0)
      (.arr (shiftPred (localPred s names ρ A)) (singletonPred k') W')
  change Derives B (runtimeTruth history p) Γ (.disj Bad (retOK s (.var 0) q'))
  apply withGraph (runtimeParity history p) fnFramePR [.var 0,k'] rfl
  simp only [Γ,List.map_cons,List.map_nil,graphBody]
  change Derives B (runtimeTruth history p) [_,X.rename Nat.succ,H.rename Nat.succ,G.rename Nat.succ]
    ((Bad.rename Nat.succ).disj ((retOK s (.var 0) q').rename Nat.succ))
  unfold X H G Bad
  rw [compRename]
  let e'' := e'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let q'' := q'.rename Nat.succ
  change Derives B (runtimeTruth history p)
    [graphAtom fnFramePR [.var 1,k''] (.var 0),
     comp s (localPred s names' ρ' A) (.num x) e'' (shiftAssignment NTerm.var),_,_] _
  rw [compShiftPred,shiftLocal _ _ _ _ ha,structuredGoodRename _ _ hc,graphRename]
  rw [Formula.rename_as_subst,structuredBadNumSubst _ (.arr A C) ⟨ha,hc⟩]
  rw [retOK_rename]
  simp only [WitnessData.subst]
  let N := shiftPred ∘ names'
  let U := shiftPred ∘ ρ'
  let V := W'.shiftFamily
  let A' := localPred s N U A
  let J := graphAtom fnFramePR [.var 1,k''] (.var 0)
  let XX := comp s A' (.num x) e'' NTerm.var
  let HH := structuredGood s C N U k'' V
  let GG := graphAtom argFramePR [.num x,e'',k''] q''
  let Δ : Sequent := [J,XX,HH,GG]
  change Derives B (runtimeTruth history p) Δ
    (.disj (structuredBad s (.arr A C) N U (.var 1)
      (.arr (shiftPred (shiftPred (localPred s names ρ A))) (shiftPred (singletonPred k')) V))
      (retOK s (.var 1) q''))
  rw [singletonShift,shiftLocal _ _ _ _ ha,shiftLocal _ _ _ _ ha]
  change Derives B (runtimeTruth history p) Δ
    (.disj (structuredBad s (.arr A C) N U (.var 1) (.arr A' (singletonPred k'') V)) (retOK s (.var 1) q''))
  let Good := inst (good s A') (.var 0) NTerm.var
  apply orElim (em Δ Good)
  · have hg : Derives B (runtimeTruth history p) (Good::Δ) Good := hyp List.mem_cons_self
    have hX : Derives B (runtimeTruth history p) (Good::Δ) XX := hyp (by simp [Δ])
    have hEval := compElim s A' (.num x) e'' (.var 0) NTerm.var _ hX hg
    apply orRight
    apply useBack [GG,J] (appArgBack history p i x hB hi (.var 1) e'' k'' q'' (.var 0)) hEval
    intro g hg'
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hg'
    by_cases heq : g=GG
    · subst g; exact hyp (by simp [Δ])
    · have h:=hg'.resolve_left heq; subst g; exact hyp (by simp [Δ])
  · unfold Good A'
    rw [localReadGood _ _ ha]
    apply existsElim (hyp List.mem_cons_self)
    let NN := shiftPred ∘ N
    let UU := shiftPred ∘ U
    let kk := k''.rename Nat.succ
    let qq := q''.rename Nat.succ
    let VV := V.shiftFamily
    let AA := localPred s NN UU A
    let Fail := Formula.conj (read AA (.var 0)) (retOK s (.var 0) (.var 1)).neg
    let Δ' : Sequent := Fail::(Formula.ex Fail::Δ).map (Formula.rename Nat.succ)
    change Derives B (runtimeTruth history p) Δ'
      ((Formula.disj (structuredBad s (.arr A C) N U (.var 1)
        (.arr (localPred s N U A) (singletonPred k'') V)) (retOK s (.var 1) q'')).rename Nat.succ)
    simp only [Formula.rename,retOK_rename]
    rw [Formula.rename_as_subst,structuredBadNumSubst _ (.arr A C) ⟨ha,hc⟩]
    simp only [WitnessData.subst]
    change Derives B (runtimeTruth history p) Δ'
      (.disj (structuredBad s (.arr A C) NN UU (.var 2)
        (.arr (shiftPred (localPred s N U A)) (shiftPred (singletonPred k'')) VV)) (retOK s (.var 2) qq))
    rw [shiftLocal _ _ _ _ ha,singletonShift]
    change Derives B (runtimeTruth history p) Δ'
      (.disj (structuredBad s (.arr A C) NN UU (.var 2) (.arr AA (singletonPred kk) VV)) (retOK s (.var 2) qq))
    have hF : Derives B (runtimeTruth history p) Δ' Fail := hyp List.mem_cons_self
    have hA : Derives B (runtimeTruth history p) Δ' (read AA (.var 0)) := andLeft hF
    have hRet : Derives B (runtimeTruth history p) Δ' (retOK s (.var 0) (.var 1)).neg := andRight hF
    have hJ : Derives B (runtimeTruth history p) Δ' (J.rename Nat.succ) :=
      hyp (by apply List.mem_cons_of_mem; apply List.mem_map.mpr; exact ⟨J,by simp [Δ],rfl⟩)
    unfold J at hJ
    rw [graphRename] at hJ
    have hJ' : Derives B (runtimeTruth history p) Δ' (graphAtom fnFramePR [.var 2,kk] (.var 1)) := hJ
    have hH : Derives B (runtimeTruth history p) Δ' (HH.rename Nat.succ) :=
      hyp (by apply List.mem_cons_of_mem; apply List.mem_map.mpr; exact ⟨HH,by simp [Δ],rfl⟩)
    unfold HH at hH
    rw [structuredGoodRename _ _ hc] at hH
    have hH' : Derives B (runtimeTruth history p) Δ' (structuredGood s C NN UU kk VV) := hH
    have hCall : Derives B (runtimeTruth history p) Δ' (callOK s (.var 2) (.var 0) kk).neg := by
      apply negIntro (q:=retOK s (.var 0) (.var 1))
      · apply useBack [graphAtom fnFramePR [.var 2,kk] (.var 1)]
          (appFnBack history p i hB hi (.var 2) (.var 0) kk (.var 1)) (hyp List.mem_cons_self)
        intro a ha'
        have he:=List.mem_singleton.mp ha'; subst a
        exact weaken (fun _ hm=>List.mem_cons_of_mem _ hm) hJ'
      · exact weaken (fun _ hm=>List.mem_cons_of_mem _ hm) hRet
    exact orLeft (arrWitnessIntro s A C ha hc hn NN UU (.var 2) (.var 0) kk AA (singletonPred kk) VV Δ'
      hA (singletonWitness history p kk _) hA hH' hCall)
#print axioms argWitnessCore
end ParameterFreeReaders.Buchholz.ID.Candidates

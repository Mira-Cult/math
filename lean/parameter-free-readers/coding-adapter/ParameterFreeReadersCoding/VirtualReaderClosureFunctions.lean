import ParameterFreeReadersCoding.VirtualReaderClosureCore
import ParameterFreeReadersCoding.AppCandidateRule
import ParameterFreeReadersCoding.SpecWitnessRule
import ParameterFreeReadersCoding.AppWitnessRule
import ParameterFreeReadersCoding.LambdaSourceTransitions
import ParameterFreeReadersCoding.LambdaCandidateRule
import ParameterFreeReadersCoding.VariableCandidateRule
import ParameterFreeReadersCoding.NumeralCandidateRule
import ParameterFreeReadersCoding.PrimitiveSourceTransitions
import ParameterFreeReadersCoding.PrimitiveCandidateRule
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.Closure
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates

section
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank} {truth : Nat→List Nat→Bool}
def fnFrameGoodCore (history : PR 2) (p : PR 3) (i : Nat) (A C : Formula) (v k b : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [inst (arrow (codedRuntimeSymbols i) A C) v ρ,inst (good (codedRuntimeSymbols i) C) k ρ,graphAtom fnFramePR [v,k] b]
      (inst (good (codedRuntimeSymbols i) A) b ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s A b ρ
  simp only [List.map_cons,List.map_nil,instRename,graphRename]
  let Γ : Sequent := [inst A (.var 0) (shiftAssignment ρ),
    inst (arrow s A C) (v.rename Nat.succ) (shiftAssignment ρ),
    inst (good s C) (k.rename Nat.succ) (shiftAssignment ρ),
    graphAtom fnFramePR [v.rename Nat.succ,k.rename Nat.succ] (b.rename Nat.succ)]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) (b.rename Nat.succ))
  have hfn : Derives B (runtimeTruth history p) Γ (inst (arrow s A C) (v.rename Nat.succ) (shiftAssignment ρ)) := hyp (by simp [Γ])
  have ha : Derives B (runtimeTruth history p) Γ (inst A (.var 0) (shiftAssignment ρ)) := hyp (by simp [Γ])
  have hk : Derives B (runtimeTruth history p) Γ (inst (good s C) (k.rename Nat.succ) (shiftAssignment ρ)) := hyp (by simp [Γ])
  let hc := arrowElim s A C (v.rename Nat.succ) (.var 0) (k.rename Nat.succ) (shiftAssignment ρ) Γ hfn ha hk
  apply useBack [graphAtom fnFramePR [v.rename Nat.succ,k.rename Nat.succ] (b.rename Nat.succ)]
    (appFnBack history p i hB hi (v.rename Nat.succ) (.var 0) (k.rename Nat.succ) (b.rename Nat.succ)) hc
  intro g hg
  rcases List.mem_singleton.mp hg with rfl
  exact hyp (by simp [Γ])
def fnFrameGood (history : PR 2) (p : PR 3) (i : Nat) (A C : Formula) (v k b : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (hv : Derives B (runtimeTruth history p) Γ (inst (arrow (codedRuntimeSymbols i) A C) v ρ))
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) C) k ρ))
    (hb : Derives B (runtimeTruth history p) Γ (graphAtom fnFramePR [v,k] b)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) A) b ρ) := by
  apply useSequent _ (fnFrameGoodCore history p i A C v k b ρ hB hi)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  by_cases he : g=inst (arrow (codedRuntimeSymbols i) A C) v ρ
  · subst g; exact hv
  · have h := hg.resolve_left he
    by_cases he' : g=inst (good (codedRuntimeSymbols i) C) k ρ
    · subst g; exact hk
    · have e:=h.resolve_left he'
      subst g; exact hb
def argFrameGoodCore (history : PR 2) (p : PR 3) (i x : Nat) (A C : Formula) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) A (.num x) e ρ,inst (good (codedRuntimeSymbols i) C) k ρ,
       graphAtom argFramePR [.num x,e,k] q]
      (inst (good (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A C)) q ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s (arrow s A C) q ρ
  simp only [List.map_cons,List.map_nil,instRename,compRename,graphRename]
  let Γ : Sequent := [inst (arrow s A C) (.var 0) (shiftAssignment ρ),
    comp s A (.num x) (e.rename Nat.succ) (shiftAssignment ρ),
    inst (good s C) (k.rename Nat.succ) (shiftAssignment ρ),
    graphAtom argFramePR [.num x,e.rename Nat.succ,k.rename Nat.succ] (q.rename Nat.succ)]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) (q.rename Nat.succ))
  apply withGraph (runtimeParity history p) fnFramePR [.var 0,k.rename Nat.succ] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphRename,graphBody,retOK_rename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let k' := (k.rename Nat.succ).rename Nat.succ
  let q' := (q.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let Gf := graphAtom fnFramePR [.var 1,k'] (.var 0)
  let Ga := graphAtom argFramePR [.num x,e',k'] q'
  let Γ' : Sequent := [Gf,inst (arrow s A C) (.var 1) ρ',comp s A (.num x) e' ρ',inst (good s C) k' ρ',Ga]
  change Derives B (runtimeTruth history p) Γ' (retOK s (.var 1) q')
  have hv : Derives B (runtimeTruth history p) Γ' (inst (arrow s A C) (.var 1) ρ') := hyp (by simp [Γ'])
  have hx : Derives B (runtimeTruth history p) Γ' (comp s A (.num x) e' ρ') := hyp (by simp [Γ'])
  have hk : Derives B (runtimeTruth history p) Γ' (inst (good s C) k' ρ') := hyp (by simp [Γ'])
  have hb : Derives B (runtimeTruth history p) Γ' Gf := hyp (by simp [Γ'])
  have hq : Derives B (runtimeTruth history p) Γ' Ga := hyp (by simp [Γ'])
  have hg := fnFrameGood history p i A C (.var 1) k' (.var 0) ρ' hB hi Γ' hv hk hb
  have hEval := compElim s A (.num x) e' (.var 0) ρ' Γ' hx hg
  apply useBack [Ga,Gf] (appArgBack history p i x hB hi (.var 1) e' k' q' (.var 0)) hEval
  intro g hg'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg'
  by_cases heq : g=Ga
  · subst g; exact hq
  · have heq' := hg'.resolve_left heq
    subst g; exact hb
def argFrameGood (history : PR 2) (p : PR 3) (i x : Nat) (A C : Formula) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (hx : Derives B (runtimeTruth history p) Γ (comp (codedRuntimeSymbols i) A (.num x) e ρ))
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) C) k ρ))
    (hq : Derives B (runtimeTruth history p) Γ (graphAtom argFramePR [.num x,e,k] q)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A C)) q ρ) := by
  apply useSequent _ (argFrameGoodCore history p i x A C e k q ρ hB hi)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  by_cases he : g=comp (codedRuntimeSymbols i) A (.num x) e ρ
  · subst g; exact hx
  · have h:=hg.resolve_left he
    by_cases he' : g=inst (good (codedRuntimeSymbols i) C) k ρ
    · subst g; exact hk
    · have heq:=h.resolve_left he'
      subst g; exact hq
def appFundamentalCore (history : PR 2) (p : PR 3) (i f x : Nat) (A C : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A C) (.num f) e ρ,
       comp (codedRuntimeSymbols i) A (.num x) e ρ]
      (comp (codedRuntimeSymbols i) C (.num (pack [3,f,x])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s C (.num (pack [3,f,x])) e ρ
  simp only [List.map_cons,List.map_nil,compRename]
  let Γ : Sequent := [inst (good s C) (.var 0) (shiftAssignment ρ),
    comp s (arrow s A C) (.num f) (e.rename Nat.succ) (shiftAssignment ρ),
    comp s A (.num x) (e.rename Nat.succ) (shiftAssignment ρ)]
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [3,f,x])) (e.rename Nat.succ) (.var 0))
  apply withGraph (runtimeParity history p) argFramePR [.num x,e.rename Nat.succ,.var 0] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphBody,evalOK_rename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let G := graphAtom argFramePR [.num x,e',.var 1] (.var 0)
  let Γ' : Sequent := [G,inst (good s C) (.var 1) ρ',
    comp s (arrow s A C) (.num f) e' ρ',comp s A (.num x) e' ρ']
  change Derives B (runtimeTruth history p) Γ' (evalOK s (.num (pack [3,f,x])) e' (.var 1))
  have hq : Derives B (runtimeTruth history p) Γ' G := hyp (by simp [Γ'])
  have hk : Derives B (runtimeTruth history p) Γ' (inst (good s C) (.var 1) ρ') := hyp (by simp [Γ'])
  have hf : Derives B (runtimeTruth history p) Γ' (comp s (arrow s A C) (.num f) e' ρ') := hyp (by simp [Γ'])
  have hx : Derives B (runtimeTruth history p) Γ' (comp s A (.num x) e' ρ') := hyp (by simp [Γ'])
  have hg := argFrameGood history p i x A C e' (.var 1) (.var 0) ρ' hB hi Γ' hx hk hq
  have hEval := compElim s (arrow s A C) (.num f) e' (.var 0) ρ' Γ' hf hg
  apply useBack [G] (appEvalBack history p i f x hB hi e' (.var 1) (.var 0)) hEval
  intro a ha
  have e:=List.mem_singleton.mp ha
  subst a; exact hq
end


section
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn orLeft orRight orElim weaken)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (mergeDisj)
variable {B : Bank} {truth : Nat→List Nat→Bool}
def openingGoodCore (history : PR 2) (p : PR 3) (i : Nat) (C D : NamedTy) (hc : C.general) (hd : D.localType)
    (names ρ : Nat→Formula) (k q : NTerm) (W : WitnessData)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [structuredGood (codedRuntimeSymbols i) (C.instantiate D) names ρ k W,graphAtom openFramePR [k] q]
      (structuredGood (codedRuntimeSymbols i) (.all C) names ρ q (specWitness (codedRuntimeSymbols i) D names ρ k W)) := by
  let s := codedRuntimeSymbols i
  apply structuredGoodIntro
  simp only [List.map_cons,List.map_nil,structuredGoodRename _ _ (instantiatedGeneral C D hc hd),graphRename]
  let names' := shiftPred ∘ names
  let ρ' := shiftPred ∘ ρ
  let k' := k.rename Nat.succ
  let q' := q.rename Nat.succ
  let U := shiftPred (localPred s names ρ D)
  let W' := W.shiftFamily
  let G := graphAtom openFramePR [k'] q'
  let H := structuredGood s (C.instantiate D) names' ρ' k' W'
  let Γ : Sequent := [H,G]
  let Bad := structuredBad s (.all C) names' ρ' (.var 0) (.poly U (singletonPred k') W')
  let R := retOK s (.var 0) q'
  let O := openOK s (.var 0) k'
  change Derives B (runtimeTruth history p) Γ (.disj Bad R)
  apply orElim (em Γ O)
  · have hO : Derives B (runtimeTruth history p) (O::Γ) O := hyp List.mem_cons_self
    have hg : Derives B (runtimeTruth history p) (O::Γ) G := hyp (by simp [Γ])
    have hr := useBack [G] (openReturnBack history p i hB hi (.var 0) k' q') hO
      (by intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact hg)
    exact orRight hr
  · have hO : Derives B (runtimeTruth history p) (O.neg::Γ) O.neg := hyp List.mem_cons_self
    have hH : Derives B (runtimeTruth history p) (O.neg::Γ) H := hyp (by simp [Γ])
    have hW : Derives B (runtimeTruth history p) (O.neg::Γ) (structuredGood s C names' (extendAssignment U ρ') k' W') := by
      unfold H at hH
      rw [specializationGood _ _ _ hc hd] at hH
      rw [←shiftLocal s names ρ D hd] at hH
      exact hH
    have hBad := polyWitnessIntro s C hc names' ρ' (.var 0) k' U (singletonPred k') W' (O.neg::Γ)
      (singletonWitness history p k' _) hW hO
    exact orLeft hBad
end


section
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp orLeft orRight orElim weaken existsElim andLeft andRight negIntro)
variable {B : Bank}
def argWitnessCore (history : PR 2) (p : PR 3) (i x : Nat) (A C : NamedTy) (ha : A.localType) (hc : C.general)
    (hn : ¬(NamedTy.arr A C).localType) (names ρ : Nat→Formula) (e k q : NTerm) (W : WitnessData)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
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
end


section
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB Aperture.Code
open PRSource (graphAtom graphSymbol)
variable {B : Bank}
def lamEvalBack (history : PR 2) (p : PR 3) (i t : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) v k).neg,evalOK (codedRuntimeSymbols i) (.num (pack [2,t])) e k,
       (graphAtom lamValuePR [.num t,e] v).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 7 [v,k]).neg::graphOK i 11 [.num (pack [2,t]),e,k]::[graphGuard lamValuePR [.num t,e] v].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 7 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (lamValueGuardExact history p t e v env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [2,t],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [v.eval env,k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,lamEvalRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  rw [hv]
  split at h2 <;> omega
def lamCallBack (history : PR 2) (p : PR 3) (i t : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e v a k e' : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num t) e' k).neg,callOK (codedRuntimeSymbols i) v a k,
       (graphAtom lamValuePR [.num t,e] v).neg,(graphAtom envConsPR [a,e] e').neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num t,e',k]).neg::graphOK i 9 [v,a,k]::
      [graphGuard lamValuePR [.num t,e] v,graphGuard envConsPR [a,e] e'].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 9 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (lamValueGuardExact history p t e v env).mp (hg _ List.mem_cons_self)
  have he := (envConsGuardExact history p a e e' env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change runtimeTruth history p 9 [v.eval env,a.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [t,e'.eval env,k.eval env,d]=true
  rw [truthCall,hv] at h1
  rw [truthStep,h1,lamCallRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [he]
  split at h2 <;> omega
end


section
open Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives imp impElim allElim hyp weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}
def lambdaValueCore (history : PR 2) (p : PR 3) (i t : Nat) (A C : Formula) (e v : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [bodyHyp (codedRuntimeSymbols i) A C t e ρ,graphAtom lamValuePR [.num t,e] v]
      (inst (arrow (codedRuntimeSymbols i) A C) v ρ) := by
  let s := codedRuntimeSymbols i
  let Γ : Sequent := [bodyHyp s A C t e ρ,graphAtom lamValuePR [.num t,e] v]
  have shape : Derives B (runtimeTruth history p) Γ (.arith 3 [v] true) := by
    apply useSequent [graphAtom lamValuePR [.num t,e] v] (lamShapeClause history p t e v)
    intro a ha
    have e := List.mem_singleton.mp ha
    subst a; exact hyp (by simp [Γ])
  change Derives B (runtimeTruth history p) Γ (inst (arrow s A C) v ρ)
  apply arrowIntro s A C v ρ Γ shape
  simp only [Γ,List.map_cons,List.map_nil,instRename,bodyHypRename,graphRename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let v' := (v.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let Γ' : Sequent := [inst (good s C) (.var 0) ρ',inst A (.var 1) ρ',
    bodyHyp s A C t e' ρ',graphAtom lamValuePR [.num t,e'] v']
  change Derives B (runtimeTruth history p) Γ' (callOK s v' (.var 1) (.var 0))
  apply withGraph (runtimeParity history p) envConsPR [.var 1,e'] rfl
  simp only [Γ',List.map_cons,List.map_nil,instRename,bodyHypRename,graphRename,graphBody]
  let e'' := e'.rename Nat.succ
  let v'' := v'.rename Nat.succ
  let ρ'' := shiftAssignment ρ'
  let G := graphAtom envConsPR [.var 2,e''] (.var 0)
  let L := graphAtom lamValuePR [.num t,e''] v''
  let Δ : Sequent := [G,inst (good s C) (.var 1) ρ'',inst A (.var 2) ρ'',bodyHyp s A C t e'' ρ'',L]
  have hcallRename : (callOK s v' (.var 1) (.var 0)).rename Nat.succ=callOK s v'' (.var 2) (.var 1) := by
    rw [Formula.rename_as_subst,callOK_subst,←NTerm.rename_as_subst v' Nat.succ]; rfl
  rw [hcallRename]
  change Derives B (runtimeTruth history p) Δ (callOK s v'' (.var 2) (.var 1))
  have hBdy : Derives B (runtimeTruth history p) Δ (bodyHyp s A C t e'' ρ'') := hyp (by simp [Δ])
  have ha : Derives B (runtimeTruth history p) Δ (inst A (.var 2) ρ'') := hyp (by simp [Δ])
  have hk : Derives B (runtimeTruth history p) Δ (inst (good s C) (.var 1) ρ'') := hyp (by simp [Δ])
  have he : Derives B (runtimeTruth history p) Δ G := hyp (by simp [Δ])
  have hv : Derives B (runtimeTruth history p) Δ L := hyp (by simp [Δ])
  have hComp := bodyHypElim s A C t (.var 2) e'' (.var 0) ρ'' Δ hBdy ha he
  have hEval := compElim s C (.num t) (.var 0) (.var 1) ρ'' Δ hComp hk
  apply useBack [L,G] (lamCallBack history p i t hB hi e'' v'' (.var 2) (.var 1) (.var 0)) hEval
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  by_cases h : g=L
  · subst g; exact hv
  · have e:=hg.resolve_left h; subst g; exact he
def lambdaFundamentalCore (history : PR 2) (p : PR 3) (i t : Nat) (A C : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [bodyHyp (codedRuntimeSymbols i) A C t e ρ]
      (comp (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A C) (.num (pack [2,t])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s (arrow s A C) (.num (pack [2,t])) e ρ
  simp only [List.map_cons,List.map_nil,bodyHypRename]
  let Γ : Sequent := [inst (good s (arrow s A C)) (.var 0) (shiftAssignment ρ),
    bodyHyp s A C t (e.rename Nat.succ) (shiftAssignment ρ)]
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [2,t])) (e.rename Nat.succ) (.var 0))
  apply withGraph (runtimeParity history p) lamValuePR [.num t,e.rename Nat.succ] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,bodyHypRename,graphBody,evalOK_rename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let G := graphAtom lamValuePR [.num t,e'] (.var 0)
  let D := bodyHyp s A C t e' ρ'
  let H := inst (good s (arrow s A C)) (.var 1) ρ'
  let Δ : Sequent := [G,H,D]
  change Derives B (runtimeTruth history p) Δ (evalOK s (.num (pack [2,t])) e' (.var 1))
  have hg : Derives B (runtimeTruth history p) Δ G := hyp (by simp [Δ])
  have hh : Derives B (runtimeTruth history p) Δ H := hyp (by simp [Δ])
  have hd : Derives B (runtimeTruth history p) Δ D := hyp (by simp [Δ])
  have hv : Derives B (runtimeTruth history p) Δ (inst (arrow s A C) (.var 0) ρ') := by
    apply useSequent [D,G] (lambdaValueCore history p i t A C e' (.var 0) ρ' hB hi)
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    by_cases h : a=D
    · subst a; exact hd
    · have e:=ha.resolve_left h; subst a; exact hg
  have hRet := goodElim s (arrow s A C) (.var 1) (.var 0) ρ' Δ hh hv
  apply useBack [G] (lamEvalBack history p i t hB hi e' (.var 1) (.var 0)) hRet
  intro a ha
  have e:=List.mem_singleton.mp ha
  subst a; exact hg
end


section
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives imp impElim allElim allIntro impIntro hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool}
def varBack (history : PR 2) (p : PR 3) (i j : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) v k).neg,evalOK (codedRuntimeSymbols i) (.num (pack [0,j])) e k,
        (graphAtom (lookupPR j) [e] v).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 7 [v,k]).neg::graphOK i 11 [.num (pack [0,j]),e,k]::[graphGuard (lookupPR j) [e] v].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 7 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (lookupGuardExact history p j e v env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [0,j],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [v.eval env,k.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1] at h2
  apply (truthRet _ _ _ _ _).mpr
  rw [hv]
  exact varEvalRawNonzero p j _ _ _ _ h2
def variableFundamentalCore (history : PR 2) (p : PR 3) (i j : Nat) (C : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [entry j C e ρ]
      (comp (codedRuntimeSymbols i) C (.num (pack [0,j])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s C (.num (pack [0,j])) e ρ
  simp only [List.map_cons,List.map_nil,entryRename]
  let Γ : Sequent := [inst (good s C) (.var 0) (shiftAssignment ρ),entry j C (e.rename Nat.succ) (shiftAssignment ρ)]
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [0,j])) (e.rename Nat.succ) (.var 0))
  apply withGraph (runtimeParity history p) (lookupPR j) [e.rename Nat.succ] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,entryRename,graphBody,evalOK_rename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let G := graphAtom (lookupPR j) [e'] (.var 0)
  let Δ : Sequent := [G,inst (good s C) (.var 1) ρ',entry j C e' ρ']
  change Derives B (runtimeTruth history p) Δ (evalOK s (.num (pack [0,j])) e' (.var 1))
  have hg : Derives B (runtimeTruth history p) Δ G := hyp (by simp [Δ])
  have hk : Derives B (runtimeTruth history p) Δ (inst (good s C) (.var 1) ρ') := hyp (by simp [Δ])
  have he : Derives B (runtimeTruth history p) Δ (entry j C e' ρ') := hyp (by simp [Δ])
  have hv := entryElim j C e' (.var 0) ρ' Δ he hg
  have hr := goodElim s C (.var 1) (.var 0) ρ' Δ hk hv
  apply useBack [G] (varBack history p i j hB hi e' (.var 1) (.var 0)) hr
  intro a ha; have heq:=List.mem_singleton.mp ha; subst a; exact hg
end


section
open ParameterFreeReaders Aperture.Bridge Aperture.KB
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn weaken)
variable {B : Bank}
def numeralFundamental (history : PR 2) (p : PR 3) (i n : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num (pack [1,n])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s (numeralPred s) (.num (pack [1,n])) e ρ []
  let Γ : Sequent := [inst (good s (numeralPred s)) (.var 0) (shiftAssignment ρ)]
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [1,n])) (e.rename Nat.succ) (.var 0))
  have hk : Derives B (runtimeTruth history p) Γ (inst (good s (numeralPred s)) (.var 0) (shiftAssignment ρ)) := hyp List.mem_cons_self
  have hv : Derives B (runtimeTruth history p) Γ (inst (numeralPred s) (.num (pack [0,n])) (shiftAssignment ρ)) := by
    rw [numeralPredAt]
    apply theoremIn
    apply StandardProof.arithmetic
    intro env
    change runtimeTruth history p 1 [pack [0,n]]=true
    rw [truthNumeral]; simp [unpack_pack]
  have hr := goodElim s (numeralPred s) (.var 0) (.num (pack [0,n])) (shiftAssignment ρ) Γ hk hv
  exact useBack [] (numeralBack history p i n hB hi (e.rename Nat.succ) (.var 0)) hr (fun a h=>False.elim (List.not_mem_nil h))
def drawCompFundamental (history : PR 2) (p : PR 3) (i : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num (pack [6])) e ρ) := by
  apply compIntro
  rw [goodNumeralAt]
  have d:=drawFundamental (B:=B) history p i hB hi (e.rename Nat.succ) (.var 0)
  exact .weaken (by simp [Sequent.Sub,NTerm.rename]) d
end


section
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol)
variable {B : Bank}
def primEvalBack (history : PR 2) (p : PR 3) (i c t u : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num t) e q).neg,
       evalOK (codedRuntimeSymbols i) (.num (pack [8,c,t,u])) e k,
       (graphAtom primLFramePR [.num c,.num u,e,k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num t,e,q]).neg::graphOK i 11 [.num (pack [8,c,t,u]),e,k]::
      [graphGuard primLFramePR [.num c,.num u,e,k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 11 _ _ _ hB hi
  intro env x d l hg h1 h2
  have hq := (primLGuardExact history p c u e k q env).mp (hg _ List.mem_cons_self)
  change runtimeTruth history p 11 [pack [8,c,t,u],e.eval env,k.eval env,x]=true at h1
  change runtimeTruth history p 11 [t,e.eval env,q.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,primEvalRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hq]
  split at h2 <;> omega
def primLeftBack (history : PR 2) (p : PR 3) (i c u : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (v e k q b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num u) e b).neg,retOK (codedRuntimeSymbols i) v q,
       (graphAtom primLFramePR [.num c,.num u,e,k] q).neg,(graphAtom primRFramePR [.num c,v,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num u,e,b]).neg::graphOK i 7 [v,q]::
      [graphGuard primLFramePR [.num c,.num u,e,k] q,graphGuard primRFramePR [.num c,v,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 11 _ _ _ hB hi
  intro env x d l hg h1 h2
  have hq := (primLGuardExact history p c u e k q env).mp (hg _ List.mem_cons_self)
  have hb := (primRGuardExact history p c v k b env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change runtimeTruth history p 7 [v.eval env,q.eval env,x]=true at h1
  change runtimeTruth history p 11 [u,e.eval env,b.eval env,d]=true
  rw [truthRet,hq] at h1
  rw [truthStep,h1,primLeftRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hb]
  split at h2 <;> omega
def primRightBack (history : PR 2) (p : PR 3) (i c : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (v w k b z : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) z k).neg,retOK (codedRuntimeSymbols i) w b,
       (graphAtom primRFramePR [.num c,v,k] b).neg,(graphAtom (primValuePR p) [.num c,v,w] z).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 7 [z,k]).neg::graphOK i 7 [w,b]::
      [graphGuard primRFramePR [.num c,v,k] b,graphGuard (primValuePR p) [.num c,v,w] z].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 7 _ _ _ hB hi
  intro env x d l hg h1 h2
  have hb := (primRGuardExact history p c v k b env).mp (hg _ List.mem_cons_self)
  have hz := (primValueGuardExact history p c v w z env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change runtimeTruth history p 7 [w.eval env,b.eval env,x]=true at h1
  change runtimeTruth history p 7 [z.eval env,k.eval env,d]=true
  rw [truthRet,hb] at h1
  rw [truthStep,h1,primRightRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  rw [hz]
  split at h2 <;> omega
end


section
open Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp)
variable {B : Bank}
def primRightGoodCore (history : PR 2) (p : PR 3) (i c : Nat) (v k b : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ,
       graphAtom primRFramePR [.num c,v,k] b]
      (inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) b ρ) := by
  let s := codedRuntimeSymbols i
  let N := numeralPred s
  apply goodIntro s N b ρ
  simp only [List.map_cons,List.map_nil,instRename,graphRename]
  let Γ : Sequent := [inst N (.var 0) (shiftAssignment ρ),inst (good s N) (k.rename Nat.succ) (shiftAssignment ρ),
    graphAtom primRFramePR [.num c,v.rename Nat.succ,k.rename Nat.succ] (b.rename Nat.succ)]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) (b.rename Nat.succ))
  apply withGraph (runtimeParity history p) (primValuePR p) [.num c,v.rename Nat.succ,.var 0] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,graphRename,graphBody,retOK_rename]
  let v' := (v.rename Nat.succ).rename Nat.succ
  let k' := (k.rename Nat.succ).rename Nat.succ
  let b' := (b.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let G := graphAtom (primValuePR p) [.num c,v',.var 1] (.var 0)
  let H := graphAtom primRFramePR [.num c,v',k'] b'
  let Δ : Sequent := [G,inst N (.var 1) ρ',inst (good s N) k' ρ',H]
  change Derives B (runtimeTruth history p) Δ (retOK s (.var 1) b')
  have hG : Derives B (runtimeTruth history p) Δ G := hyp (by simp [Δ])
  have hH : Derives B (runtimeTruth history p) Δ H := hyp (by simp [Δ])
  have hk : Derives B (runtimeTruth history p) Δ (inst (good s N) k' ρ') := hyp (by simp [Δ])
  have hN : Derives B (runtimeTruth history p) Δ (inst N (.var 0) ρ') := by
    change Derives B (runtimeTruth history p) Δ (inst (numeralPred (codedRuntimeSymbols i)) (.var 0) ρ')
    rw [numeralPredAt]
    apply useSequent [G] (primValueShape history p c v' (.var 1) (.var 0))
    intro a ha; have he:=List.mem_singleton.mp ha; subst a; exact hG
  have hr := goodElim s N k' (.var 0) ρ' Δ hk hN
  apply useBack [H,G] (primRightBack history p i c hB hi v' (.var 1) k' b' (.var 0)) hr
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=H
  · subst a; exact hH
  · have h:=ha.resolve_left he; subst a; exact hG
def primRightGood (history : PR 2) (p : PR 3) (i c : Nat) (v k b : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ))
    (hb : Derives B (runtimeTruth history p) Γ (graphAtom primRFramePR [.num c,v,k] b)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) b ρ) := by
  apply useSequent _ (primRightGoodCore history p i c v k b ρ hB hi)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ
  · subst a; exact hk
  · have h:=ha.resolve_left he; subst a; exact hb
def primLeftGoodCore (history : PR 2) (p : PR 3) (i c u : Nat) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num u) e ρ,
       inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ,
       graphAtom primLFramePR [.num c,.num u,e,k] q]
      (inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) q ρ) := by
  let s := codedRuntimeSymbols i
  let N := numeralPred s
  apply goodIntro s N q ρ
  simp only [List.map_cons,List.map_nil,instRename,compRename,graphRename]
  let Γ : Sequent := [inst N (.var 0) (shiftAssignment ρ),
    comp s N (.num u) (e.rename Nat.succ) (shiftAssignment ρ),
    inst (good s N) (k.rename Nat.succ) (shiftAssignment ρ),
    graphAtom primLFramePR [.num c,.num u,e.rename Nat.succ,k.rename Nat.succ] (q.rename Nat.succ)]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) (q.rename Nat.succ))
  apply withGraph (runtimeParity history p) primRFramePR [.num c,.var 0,k.rename Nat.succ] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphRename,graphBody,retOK_rename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let k' := (k.rename Nat.succ).rename Nat.succ
  let q' := (q.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let Gr := graphAtom primRFramePR [.num c,.var 1,k'] (.var 0)
  let Gl := graphAtom primLFramePR [.num c,.num u,e',k'] q'
  let Δ : Sequent := [Gr,inst N (.var 1) ρ',comp s N (.num u) e' ρ',inst (good s N) k' ρ',Gl]
  change Derives B (runtimeTruth history p) Δ (retOK s (.var 1) q')
  have hr : Derives B (runtimeTruth history p) Δ Gr := hyp (by simp [Δ])
  have hl : Derives B (runtimeTruth history p) Δ Gl := hyp (by simp [Δ])
  have hu : Derives B (runtimeTruth history p) Δ (comp s N (.num u) e' ρ') := hyp (by simp [Δ])
  have hk : Derives B (runtimeTruth history p) Δ (inst (good s N) k' ρ') := hyp (by simp [Δ])
  have hg := primRightGood history p i c (.var 1) k' (.var 0) ρ' hB hi Δ hk hr
  have hEval := compElim s N (.num u) e' (.var 0) ρ' Δ hu hg
  apply useBack [Gl,Gr] (primLeftBack history p i c u hB hi (.var 1) e' k' q' (.var 0)) hEval
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=Gl
  · subst a; exact hl
  · have h:=ha.resolve_left he; subst a; exact hr
def primLeftGood (history : PR 2) (p : PR 3) (i c u : Nat) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (hu : Derives B (runtimeTruth history p) Γ (comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num u) e ρ))
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ))
    (hq : Derives B (runtimeTruth history p) Γ (graphAtom primLFramePR [.num c,.num u,e,k] q)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) q ρ) := by
  apply useSequent _ (primLeftGoodCore history p i c u e k q ρ hB hi)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num u) e ρ
  · subst a; exact hu
  · have h:=ha.resolve_left he
    by_cases he' : a=inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ
    · subst a; exact hk
    · have heq:=h.resolve_left he'; subst a; exact hq
def primFundamentalCore (history : PR 2) (p : PR 3) (i c t u : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num t) e ρ,
       comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num u) e ρ]
      (comp (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i)) (.num (pack [8,c,t,u])) e ρ) := by
  let s := codedRuntimeSymbols i
  let N := numeralPred s
  apply compIntro s N (.num (pack [8,c,t,u])) e ρ
  simp only [List.map_cons,List.map_nil,compRename]
  let Γ : Sequent := [inst (good s N) (.var 0) (shiftAssignment ρ),
    comp s N (.num t) (e.rename Nat.succ) (shiftAssignment ρ),comp s N (.num u) (e.rename Nat.succ) (shiftAssignment ρ)]
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [8,c,t,u])) (e.rename Nat.succ) (.var 0))
  apply withGraph (runtimeParity history p) primLFramePR [.num c,.num u,e.rename Nat.succ,.var 0] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphBody,evalOK_rename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let G := graphAtom primLFramePR [.num c,.num u,e',.var 1] (.var 0)
  let Δ : Sequent := [G,inst (good s N) (.var 1) ρ',comp s N (.num t) e' ρ',comp s N (.num u) e' ρ']
  change Derives B (runtimeTruth history p) Δ (evalOK s (.num (pack [8,c,t,u])) e' (.var 1))
  have hq : Derives B (runtimeTruth history p) Δ G := hyp (by simp [Δ])
  have hk : Derives B (runtimeTruth history p) Δ (inst (good s N) (.var 1) ρ') := hyp (by simp [Δ])
  have ht : Derives B (runtimeTruth history p) Δ (comp s N (.num t) e' ρ') := hyp (by simp [Δ])
  have hu : Derives B (runtimeTruth history p) Δ (comp s N (.num u) e' ρ') := hyp (by simp [Δ])
  have hg := primLeftGood history p i c u e' (.var 1) (.var 0) ρ' hB hi Δ hu hk hq
  have hEval := compElim s N (.num t) e' (.var 0) ρ' Δ ht hg
  apply useBack [G] (primEvalBack history p i c t u hB hi e' (.var 1) (.var 0)) hEval
  intro a ha; have e:=List.mem_singleton.mp ha; subst a; exact hq
end

end ParameterFreeReaders.Buchholz.ID.Candidates.Closure

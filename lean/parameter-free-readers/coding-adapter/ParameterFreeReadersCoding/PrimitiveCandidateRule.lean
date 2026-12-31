import ParameterFreeReadersCoding.PrimitiveSourceTransitions
import ParameterFreeReadersCoding.NumeralCandidateRule
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp)
variable {B : Bank}

/-- Actual primitive right-frame goodness. The dispatched numeral is
bound through its literal PR graph and is syntactically a numeral. -/
def primRightGoodCore (history : PR 2) (p : PR 3) (i c : Nat) (v k b : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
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
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ))
    (hb : Derives B (runtimeTruth history p) Γ (graphAtom primRFramePR [.num c,v,k] b)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) b ρ) := by
  apply useSequent _ (primRightGoodCore history p i c v k b ρ hB hi)
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=inst (good (codedRuntimeSymbols i) (numeralPred (codedRuntimeSymbols i))) k ρ
  · subst a; exact hk
  · have h:=ha.resolve_left he; subst a; exact hb

/-- Actual primitive left-frame goodness, using the right subterm's
source computation proof under its PR-constructed continuation. -/
def primLeftGoodCore (history : PR 2) (p : PR 3) (i c u : Nat) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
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
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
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

/-- Full binary primitive-operation fundamental lemma, for the
literal supplied PR dispatcher and arbitrary source contexts. -/
def primFundamentalCore (history : PR 2) (p : PR 3) (i c t u : Nat) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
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

#print axioms primRightGood
#print axioms primLeftGood
#print axioms primFundamentalCore
end ParameterFreeReaders.Buchholz.ID.Candidates

import ParameterFreeReadersCoding.LambdaSourceTransitions
import ParameterFreeReadersCoding.AppCandidateRule
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives imp impElim allElim hyp weaken)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def envHyp (s : RuntimeSymbols) (C : Formula) (t : Nat) (a e : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (imp (graphAtom envConsPR [a.rename Nat.succ,e.rename Nat.succ] (.var 0))
    (comp s C (.num t) (.var 0) (shiftAssignment ρ)))

def bodyHyp (s : RuntimeSymbols) (A C : Formula) (t : Nat) (e : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (imp (inst A (.var 0) (shiftAssignment ρ))
    (envHyp s C t (.var 0) (e.rename Nat.succ) (shiftAssignment ρ)))

theorem envHypSubst (s : RuntimeSymbols) (C : Formula) (t : Nat) (a e : NTerm) (ρ σ : Nat→NTerm) :
    (envHyp s C t a e ρ).subst σ=envHyp s C t (a.subst σ) (e.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [envHyp,imp,Formula.subst,Formula.neg_subst,graphAtom,List.map_cons,List.map_nil,compSubst,shiftAssignment,renameShiftSub]
  rfl

theorem bodyHypSubst (s : RuntimeSymbols) (A C : Formula) (t : Nat) (e : NTerm) (ρ σ : Nat→NTerm) :
    (bodyHyp s A C t e ρ).subst σ=bodyHyp s A C t (e.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [bodyHyp,imp,Formula.subst,Formula.neg_subst,inst_subst,envHypSubst,shiftAssignment,renameShiftSub]
  rfl

theorem bodyHypRename (s : RuntimeSymbols) (A C : Formula) (t : Nat) (e : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (bodyHyp s A C t e ρ).rename r=bodyHyp s A C t (e.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,bodyHypSubst,NTerm.rename_as_subst]
  rfl

theorem bodyHypAt (s : RuntimeSymbols) (A C : Formula) (t : Nat) (a e : NTerm) (ρ : Nat→NTerm) :
    (imp (inst A (.var 0) (shiftAssignment ρ))
      (envHyp s C t (.var 0) (e.rename Nat.succ) (shiftAssignment ρ))).at a =
    imp (inst A a ρ) (envHyp s C t a e ρ) := by
  simp only [imp,Formula.at,Formula.subst,Formula.neg_subst,inst_subst,envHypSubst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub a)=t := by
    intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]; rfl

theorem envHypAt (s : RuntimeSymbols) (C : Formula) (t : Nat) (a e e' : NTerm) (ρ : Nat→NTerm) :
    (imp (graphAtom envConsPR [a.rename Nat.succ,e.rename Nat.succ] (.var 0))
      (comp s C (.num t) (.var 0) (shiftAssignment ρ))).at e' =
      imp (graphAtom envConsPR [a,e] e') (comp s C (.num t) e' ρ) := by
  simp only [imp,Formula.at,Formula.subst,Formula.neg_subst,graphAtom,List.map_cons,List.map_nil,compSubst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub e')=t := by
    intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]; rfl

def bodyHypElim (s : RuntimeSymbols) (A C : Formula) (t : Nat) (a e e' : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (h : Derives B truth Γ (bodyHyp s A C t e ρ))
    (ha : Derives B truth Γ (inst A a ρ)) (he : Derives B truth Γ (graphAtom envConsPR [a,e] e')) :
    Derives B truth Γ (comp s C (.num t) e' ρ) := by
  have h₁:=allElim a h
  rw [bodyHypAt] at h₁
  have h₂:=allElim e' (impElim h₁ ha)
  rw [envHypAt] at h₂
  exact impElim h₂ he

/-- Closure value realizes the local arrow, from the actual body
computation hypothesis for all valid cons-environment arguments. -/
def lambdaValueCore (history : PR 2) (p : PR 3) (i t : Nat) (A C : Formula) (e v : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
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

/-- Whole local lambda introduction rule in the actual source calculus. -/
def lambdaFundamentalCore (history : PR 2) (p : PR 3) (i t : Nat) (A C : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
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

#print axioms lambdaValueCore
#print axioms lambdaFundamentalCore
end ParameterFreeReaders.Buchholz.ID.Candidates

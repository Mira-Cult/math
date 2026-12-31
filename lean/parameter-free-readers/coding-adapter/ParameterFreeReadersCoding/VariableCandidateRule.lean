import ParameterFreeReadersCoding.LambdaCandidateRule
import ParameterFreeReadersCoding.PRGraphEquations
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol graphRename graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives imp impElim allElim allIntro impIntro hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def lookupPR (j : Nat) : PR 1 := field j (.proj 0)

theorem lookupGuardExact (history : PR 2) (p : PR 3) (j : Nat) (e v : NTerm) (ρ : Nat→Nat) :
    (graphGuard (lookupPR j) [e] v).holds (runtimeTruth history p) ρ ↔
      v.eval ρ=((unpack (e.eval ρ))[j]?).getD 0 := by
  unfold graphGuard Guard.holds
  change runtimeTruth history p (graphSymbol (lookupPR j)) [v.eval ρ,e.eval ρ]=true ↔ _
  rw [runtimeParity history p (lookupPR j) _ _ rfl]
  rw [lookupPR,fieldEval]; rfl

def varBack (history : PR 2) (p : PR 3) (i j : Nat)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (e k v : NTerm) :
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

/-- An environment entry supplies the candidate at its actual PR
lookup. The formula has only numerical quantifiers. -/
def entry (j : Nat) (C : Formula) (e : NTerm) (ρ : Nat→NTerm) : Formula :=
  .all (imp (graphAtom (lookupPR j) [e.rename Nat.succ] (.var 0))
    (inst C (.var 0) (shiftAssignment ρ)))

theorem entrySubst (j : Nat) (C : Formula) (e : NTerm) (ρ σ : Nat→NTerm) :
    (entry j C e ρ).subst σ=entry j C (e.subst σ) (fun i=>(ρ i).subst σ) := by
  simp only [entry,imp,Formula.subst,Formula.neg_subst,graphAtom,List.map_cons,List.map_nil,inst_subst,shiftAssignment,renameShiftSub]
  rfl

theorem entryRename (j : Nat) (C : Formula) (e : NTerm) (ρ : Nat→NTerm) (r : Nat→Nat) :
    (entry j C e ρ).rename r=entry j C (e.rename r) (fun i=>(ρ i).rename r) := by
  rw [Formula.rename_as_subst,entrySubst,NTerm.rename_as_subst]; rfl

theorem entryAt (j : Nat) (C : Formula) (e v : NTerm) (ρ : Nat→NTerm) :
    (imp (graphAtom (lookupPR j) [e.rename Nat.succ] (.var 0))
      (inst C (.var 0) (shiftAssignment ρ))).at v=
      imp (graphAtom (lookupPR j) [e] v) (inst C v ρ) := by
  simp only [imp,Formula.at,Formula.subst,Formula.neg_subst,graphAtom,List.map_cons,List.map_nil,inst_subst,shiftAssignment]
  have h : ∀ t : NTerm,(t.rename Nat.succ).subst (argSub v)=t := by
    intro t; rw [NTerm.rename_subst]; exact NTerm.subst_var t
  simp only [h]; rfl

def entryElim (j : Nat) (C : Formula) (e v : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (entry j C e ρ)) (g : Derives B truth Γ (graphAtom (lookupPR j) [e] v)) :
    Derives B truth Γ (inst C v ρ) := by
  have h:=allElim v d
  rw [entryAt] at h
  exact impElim h g

def entryIntro (j : Nat) (C : Formula) (e : NTerm) (ρ : Nat→NTerm) (Γ : Sequent)
    (d : Derives B truth (graphAtom (lookupPR j) [e.rename Nat.succ] (.var 0)::Γ.map (Formula.rename Nat.succ))
      (inst C (.var 0) (shiftAssignment ρ))) : Derives B truth Γ (entry j C e ρ) :=
  allIntro (impIntro d)

/-- Full arbitrary-stack local variable fundamental rule, including
actual output binding from the raw environment's lookup graph. -/
def variableFundamentalCore (history : PR 2) (p : PR 3) (i j : Nat) (C : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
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

#print axioms variableFundamentalCore
end ParameterFreeReaders.Buchholz.ID.Candidates

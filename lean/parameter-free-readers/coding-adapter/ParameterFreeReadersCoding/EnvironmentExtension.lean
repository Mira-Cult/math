import ParameterFreeReadersCoding.VariableCandidateRule
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol graphRename)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp)
variable {B : Bank}

theorem unpackEnvCons (a e : Nat) : unpack (Aperture.Batch.encode a e+1)=a::unpack e := by
  have h : Aperture.Batch.encode a e+1=pack (a::unpack e) := by
    simp [pack,pack_unpack]
  rw [h,unpack_pack]

/-- Graph facts for the exact environment-cons operation. They are
ordinary finite arithmetic clauses, not semantic function evaluation
inside a source derivation. -/
def consLookupZeroClause (history : PR 2) (p : PR 3) (a e e' v : NTerm) :
    StandardProof B (runtimeTruth history p) [.arith eqSymbol [a,v] true,
      (graphAtom (lookupPR 0) [e'] v).neg,(graphAtom envConsPR [a,e] e').neg] := by
  apply StandardProof.arithmeticClause
  · intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl|rfl <;> trivial
  · intro env
    cases hc : runtimeTruth history p (graphSymbol envConsPR) [e'.eval env,a.eval env,e.eval env]
    · exact ⟨graphSymbol envConsPR,[e',a,e],false,by simp [graphAtom,Formula.neg],hc⟩
    · cases hl : runtimeTruth history p (graphSymbol (lookupPR 0)) [v.eval env,e'.eval env]
      · exact ⟨graphSymbol (lookupPR 0),[v,e'],false,by simp [graphAtom,Formula.neg],hl⟩
      · have he := (envConsGuardExact history p a e e' env).mp hc
        have hv := (lookupGuardExact history p 0 e' v env).mp hl
        rw [he,unpackEnvCons] at hv
        exact ⟨eqSymbol,[a,v],true,by simp,(truthEq _ _ _ _).mpr hv.symm⟩

def consLookupSuccClause (history : PR 2) (p : PR 3) (j : Nat) (a e e' v : NTerm) :
    StandardProof B (runtimeTruth history p) [graphAtom (lookupPR j) [e] v,
      (graphAtom (lookupPR (j+1)) [e'] v).neg,(graphAtom envConsPR [a,e] e').neg] := by
  apply StandardProof.arithmeticClause
  · intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq; rcases hq with rfl|rfl|rfl <;> trivial
  · intro env
    cases hc : runtimeTruth history p (graphSymbol envConsPR) [e'.eval env,a.eval env,e.eval env]
    · exact ⟨graphSymbol envConsPR,[e',a,e],false,by simp [graphAtom,Formula.neg],hc⟩
    · cases hl : runtimeTruth history p (graphSymbol (lookupPR (j+1))) [v.eval env,e'.eval env]
      · exact ⟨graphSymbol (lookupPR (j+1)),[v,e'],false,by simp [graphAtom,Formula.neg],hl⟩
      · have he := (envConsGuardExact history p a e e' env).mp hc
        have hv := (lookupGuardExact history p (j+1) e' v env).mp hl
        rw [he,unpackEnvCons] at hv
        exact ⟨graphSymbol (lookupPR j),[v,e],true,by simp [graphAtom],(lookupGuardExact history p j e v env).mpr hv⟩

theorem instShiftAt (C : Formula) (t : NTerm) (ρ : Nat→NTerm) :
    (inst C (.var 0) (shiftAssignment ρ)).at t=inst C t ρ := by
  rw [Formula.at,inst_subst]
  have h : ∀ v : NTerm,(v.rename Nat.succ).subst (argSub t)=v := by
    intro v; rw [NTerm.rename_subst]; exact NTerm.subst_var v
  simp only [shiftAssignment,h]; rfl

/-- Literal candidate transport along actual numeric equality, using
full ordinary source equality (including all row occurrences). -/
def candidateEquality (history : PR 2) (p : PR 3) (C : Formula) (a b : NTerm) (ρ : Nat→NTerm) :
    StandardProof B (runtimeTruth history p) [(inst C a ρ).neg,inst C b ρ,.arith eqSymbol [a,b] false] := by
  have d:=StandardProof.equalityTransport (B:=B) eqSymbol (truthEq history p) (inst C (.var 0) (shiftAssignment ρ)) a b
  rw [instShiftAt,instShiftAt] at d
  exact d

/-- The new head of a cons environment has the supplied argument
candidate; all internal graph outputs must be equal to that argument. -/
def entryConsZeroCore (history : PR 2) (p : PR 3) (C : Formula) (a e e' : NTerm) (ρ : Nat→NTerm) :
    Derives B (runtimeTruth history p) [inst C a ρ,graphAtom envConsPR [a,e] e'] (entry 0 C e' ρ) := by
  apply entryIntro
  simp only [List.map_cons,List.map_nil,instRename,graphRename]
  let a' := a.rename Nat.succ
  let e₀ := e.rename Nat.succ
  let e₁ := e'.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom (lookupPR 0) [e₁] (.var 0)
  let H := graphAtom envConsPR [a',e₀] e₁
  let Γ : Sequent := [G,inst C a' ρ',H]
  change Derives B (runtimeTruth history p) Γ (inst C (.var 0) ρ')
  have hG : Derives B (runtimeTruth history p) Γ G := hyp (by simp [Γ])
  have hH : Derives B (runtimeTruth history p) Γ H := hyp (by simp [Γ])
  have hA : Derives B (runtimeTruth history p) Γ (inst C a' ρ') := hyp (by simp [Γ])
  have hEq : Derives B (runtimeTruth history p) Γ (.arith eqSymbol [a',.var 0] true) := by
    apply useSequent [G,H] (consLookupZeroClause history p a' e₀ e₁ (.var 0))
    intro b hb
    by_cases he : b=G
    · subst b; exact hG
    · have e : b=H := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hb; exact hb.resolve_left he
      subst b; exact hH
  apply useBack [.arith eqSymbol [a',.var 0] true] (candidateEquality history p C a' (.var 0) ρ') hA
  intro g hg; have he := List.mem_singleton.mp hg; subst g; exact hEq

/-- Every earlier entry survives shifting by one cons position. -/
def entryConsSuccCore (history : PR 2) (p : PR 3) (j : Nat) (C : Formula) (a e e' : NTerm) (ρ : Nat→NTerm) :
    Derives B (runtimeTruth history p) [entry j C e ρ,graphAtom envConsPR [a,e] e'] (entry (j+1) C e' ρ) := by
  apply entryIntro
  simp only [List.map_cons,List.map_nil,entryRename,graphRename]
  let a' := a.rename Nat.succ
  let e₀ := e.rename Nat.succ
  let e₁ := e'.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom (lookupPR (j+1)) [e₁] (.var 0)
  let H := graphAtom envConsPR [a',e₀] e₁
  let Γ : Sequent := [G,entry j C e₀ ρ',H]
  change Derives B (runtimeTruth history p) Γ (inst C (.var 0) ρ')
  have hG : Derives B (runtimeTruth history p) Γ G := hyp (by simp [Γ])
  have hH : Derives B (runtimeTruth history p) Γ H := hyp (by simp [Γ])
  have hE : Derives B (runtimeTruth history p) Γ (entry j C e₀ ρ') := hyp (by simp [Γ])
  have hLookup : Derives B (runtimeTruth history p) Γ (graphAtom (lookupPR j) [e₀] (.var 0)) := by
    apply useSequent [G,H] (consLookupSuccClause history p j a' e₀ e₁ (.var 0))
    intro b hb
    by_cases he : b=G
    · subst b; exact hG
    · have e : b=H := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hb; exact hb.resolve_left he
      subst b; exact hH
  exact entryElim j C e₀ (.var 0) ρ' Γ hE hLookup

#print axioms entryConsZeroCore
#print axioms entryConsSuccCore
end ParameterFreeReaders.Buchholz.ID.Candidates

import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleCellCorrectR
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
variable {B:Bank}
abbrev ClauseCorrectR (B:Bank)(history:PR 2)(op:PR 3)(Q H:Formula)(root:NTerm)(ρ:Nat→NTerm)(c:OracleClause):=
  ∀ σ τ, ReadyProof.D B history op (H.subst σ::correctRoster ltSymbol eqSymbol Q (root.subst σ) (c.cells.subst τ) (fun i=>(ρ i).subst σ))
    (c.result.subst τ)

noncomputable def checkClauseElimR (history:PR 2)(op:PR 3)(c:OracleClause)(u n:NTerm)(σ:Nat→NTerm)(Γ:Sequent)
    (d:ReadyProof.D B history op Γ (c.check ltSymbol u n))
    (h:∀ f∈lookupRoster u (c.cells.subst σ)++boundRoster ltSymbol n (c.cells.subst σ),ReadyProof.D B history op Γ f):
    ReadyProof.D B history op Γ (c.result.subst σ):=by
  have e:=closeNElimR c.arity (c.matrix ltSymbol u n) σ Γ d
  rw [OracleClause.checkAt] at e
  exact impChainElimR _ _ Γ e h

noncomputable def checkClauseIntroR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op))
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (Q H : Formula) (root u n : NTerm) (ρ : Nat→NTerm) (c : OracleClause)
    (d : ClauseCorrectR B history op Q H root ρ c) :
    ReadyProof.D B history op [H,oraclePrefixRecord ltSymbol Q root u n ρ] (c.check ltSymbol u n) := by
  unfold OracleClause.check
  apply closeNIntroR
  unfold OracleClause.matrix
  apply impChainIntroR
  rw [closeContextEq]
  simp only [List.map_cons,List.map_nil,oraclePrefixRecordRename]
  let a:=c.arity
  let σ : Nat→NTerm:=NTerm.var ∘ fun i=>a+i
  let root':=root.rename (fun i=>a+i)
  let u':=u.rename (fun i=>a+i)
  let n':=n.rename (fun i=>a+i)
  let H':=H.rename (fun i=>a+i)
  let ρ':=fun i=>(ρ i).rename (fun i=>a+i)
  let P:=oraclePrefixRecord ltSymbol Q root' u' n' ρ'
  let Δ:=lookupRoster u' c.cells++boundRoster ltSymbol n' c.cells++[H',P]
  change ReadyProof.D B history op Δ c.result
  have hp : ReadyProof.D B history op Δ P := ReadyProof.hyp (by simp [Δ])
  have hH : ReadyProof.D B history op Δ H' := ReadyProof.hyp (by simp [Δ])
  have dd:=d σ NTerm.var
  rw [cellTermsIdentity,Formula.subst_var] at dd
  change ReadyProof.D B history op (H.subst σ::correctRoster ltSymbol eqSymbol Q (root.subst σ) c.cells (fun i=>(ρ i).subst σ)) c.result at dd
  have eH : H.subst σ=H' := (Formula.rename_as_subst _ _).symm
  have er : root.subst σ=root' := (NTerm.rename_as_subst _ _).symm
  have eρ : (fun i=>(ρ i).subst σ)=ρ' := by funext i; exact (NTerm.rename_as_subst _ _).symm
  rw [eH,er,eρ] at dd
  apply ReadyProof.useSequent (H'::correctRoster ltSymbol eqSymbol Q root' c.cells ρ') dd
  intro f hf
  simp only [List.mem_cons] at hf
  by_cases he:f=H'
  · subst f; exact hH
  · have h:=hf.resolve_left he
    let pair:=Classical.choose (List.mem_map.mp h)
    have hpair:=Classical.choose_spec (List.mem_map.mp h)
    let k:=pair.1
    let z:=pair.2
    have hk : ReadyProof.D B history op Δ (.arith ltSymbol [k,n'] true) := by
      apply ReadyProof.hyp
      have e : (.arith ltSymbol [k,n'] true : Formula)∈boundRoster ltSymbol n' c.cells:=List.mem_map.mpr ⟨pair,hpair.1,rfl⟩
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr e)))
    have hz : ReadyProof.D B history op Δ (graphAtom pathLookupPR [u',k] z) := by
      apply ReadyProof.hyp
      have e : graphAtom pathLookupPR [u',k] z∈lookupRoster u' c.cells:=List.mem_map.mpr ⟨pair,hpair.1,rfl⟩
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl e)))
    have d':=prefixCellCorrectR history op parity Q hLt hEq root' u' n' k z ρ' Δ hp hk hz
    exact cast (congrArg (ReadyProof.D B history op Δ) hpair.2) d'


#print axioms checkClauseElimR
#print axioms checkClauseIntroR
end ParameterFreeReaders.Buchholz.ID.ND

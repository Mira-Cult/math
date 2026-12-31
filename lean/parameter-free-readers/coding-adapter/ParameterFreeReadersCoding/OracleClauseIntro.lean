import ParameterFreeReadersCoding.OracleClauseCorrect
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom)
open Candidates (useSequent)
open Candidates.ND (Derives hyp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Formula-specific clause soundness relative to an arbitrary
arithmetic entry assignment Q and supplied condition H. All numeric
ambient parameters and all local clause variables remain arbitrary. -/
def ClauseCorrect (B : Bank) (truth : Nat→List Nat→Bool) (lt eq : Nat)
    (Q H : Formula) (root : NTerm) (ρ : Nat→NTerm) (c : OracleClause) : Type :=
  ∀ σ τ, Derives B truth (H.subst σ::correctRoster lt eq Q (root.subst σ) (c.cells.subst τ) (fun i=>(ρ i).subst σ))
    (c.result.subst τ)

theorem cellTermsIdentity (xs : CellTerms) : xs.subst NTerm.var=xs := by
  unfold CellTerms.subst
  calc
    _=xs.map id := by
      apply List.map_congr_left
      intro x _
      rcases x with ⟨k,z⟩
      simp only [NTerm.subst_var,id_eq]
    _=_:=List.map_id _

/-- Actual source derivation of an entire universally closed finite
clause from arithmetic correctness of the current table prefix. -/
noncomputable def checkClauseIntro (parity : PRSource.GraphParity truth) (lt eq : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (Q H : Formula) (root u n : NTerm) (ρ : Nat→NTerm) (c : OracleClause)
    (d : ClauseCorrect B truth lt eq Q H root ρ c) :
    Derives B truth [H,oraclePrefixRecord lt Q root u n ρ] (c.check lt u n) := by
  unfold OracleClause.check
  apply closeNIntro
  unfold OracleClause.matrix
  apply impChainIntro
  rw [closeContextEq]
  simp only [List.map_cons,List.map_nil,oraclePrefixRecordRename]
  let a:=c.arity
  let σ : Nat→NTerm:=NTerm.var ∘ fun i=>a+i
  let root':=root.rename (fun i=>a+i)
  let u':=u.rename (fun i=>a+i)
  let n':=n.rename (fun i=>a+i)
  let H':=H.rename (fun i=>a+i)
  let ρ':=fun i=>(ρ i).rename (fun i=>a+i)
  let P:=oraclePrefixRecord lt Q root' u' n' ρ'
  let Δ:=lookupRoster u' c.cells++boundRoster lt n' c.cells++[H',P]
  change Derives B truth Δ c.result
  have hp : Derives B truth Δ P := hyp (by simp [Δ])
  have hH : Derives B truth Δ H' := hyp (by simp [Δ])
  have dd:=d σ NTerm.var
  rw [cellTermsIdentity,Formula.subst_var] at dd
  change Derives B truth (H.subst σ::correctRoster lt eq Q (root.subst σ) c.cells (fun i=>(ρ i).subst σ)) c.result at dd
  have eH : H.subst σ=H' := (Formula.rename_as_subst _ _).symm
  have er : root.subst σ=root' := (NTerm.rename_as_subst _ _).symm
  have eρ : (fun i=>(ρ i).subst σ)=ρ' := by funext i; exact (NTerm.rename_as_subst _ _).symm
  rw [eH,er,eρ] at dd
  apply useSequent (H'::correctRoster lt eq Q root' c.cells ρ') dd
  intro f hf
  simp only [List.mem_cons] at hf
  by_cases he:f=H'
  · subst f; exact hH
  · have h:=hf.resolve_left he
    let pair:=Classical.choose (List.mem_map.mp h)
    have hpair:=Classical.choose_spec (List.mem_map.mp h)
    let k:=pair.1
    let z:=pair.2
    have hk : Derives B truth Δ (.arith lt [k,n'] true) := by
      apply hyp
      have e : (.arith lt [k,n'] true : Formula)∈boundRoster lt n' c.cells:=List.mem_map.mpr ⟨pair,hpair.1,rfl⟩
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr e)))
    have hz : Derives B truth Δ (graphAtom pathLookupPR [u',k] z) := by
      apply hyp
      have e : graphAtom pathLookupPR [u',k] z∈lookupRoster u' c.cells:=List.mem_map.mpr ⟨pair,hpair.1,rfl⟩
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl e)))
    have d':=prefixCellCorrect parity lt eq Q hLt hEq root' u' n' k z ρ' Δ hp hk hz
    exact cast (congrArg (Derives B truth Δ) hpair.2) d'

#print axioms checkClauseIntro
end ParameterFreeReaders.Buchholz.ID.ND

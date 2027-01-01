import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleGrowR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProofStandard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
variable {B:Bank}

def excludeRelationBadR (history:PR 2)(op:PR 3)(i:Nat)(R Bad:Formula)(t:NTerm)
    (hB:B.operator i=relationOperator i R)(hR:R.lower i)(hi:i<B.operators.length)
    (d:ReadyProof.S B history op [relationPersistent R Bad]):
    ReadyProof.S B history op [.row i t false,(Bad.at t).neg] := by
  rw [←relationFailure i R Bad hB hR] at d
  apply ReadyProof.cutS _ (B.closureFailure i Bad.neg)
  · apply ReadyProof.weakenS _ (ReadyProof.leastS i Bad.neg t hi)
    rw [Formula.at,Formula.neg_subst,←Formula.at]
    simp [Sequent.Sub]
  · exact ReadyProof.weakenS (by simp [Sequent.Sub]) d

def oraclePrefixPersistentR (history : PR 2) (op : PR 3) (parity : PRSource.GraphParity (runtimeTruth history op))
    (Good Q H : Formula) (hGood : ∀ n∈Good.free,n=0)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (entryTotal : ∀ k ρ, ReadyProof.S B history op [oracleEntryTotal Q k ρ])
    (root : NTerm) (ρ : Nat→NTerm)
    (goodProof : ∀ σ u, ReadyProof.D B history op [H.subst σ, oraclePrefix ltSymbol Q (root.subst σ) u (fun i=>(ρ i).subst σ)]
      (Good.at u)) :
    ReadyProof.S B history op [relationPersistent (oracleTableRel Good) (oracleBadTemplate ltSymbol Q H root ρ)] := by
  let Bad:=oracleBadTemplate ltSymbol Q H root ρ
  let R:=oracleTableRel Good
  unfold relationPersistent
  apply ReadyProof.allS
  -- The one-premise sequent below is literally the required
  -- implication, reordered by structural weakening and disjunction.
  apply ReadyProof.mergeDisjS
  apply ReadyProof.weakenS (Γ:=[.ex (.conj R Bad.shiftParams),Bad.neg]) (by intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false,List.map_nil] at hz ⊢; exact hz.symm)
  change ReadyProof.D B history op [Bad] (.ex (.conj R Bad.shiftParams))
  let Γ:=[Bad]
  let root₁:=root.rename Nat.succ
  let ρ₁:=shiftAssignment ρ
  let H₁:=H.rename Nat.succ
  let P₁:=oraclePrefix ltSymbol Q root₁ (.var 0) ρ₁
  have hB : ReadyProof.D B history op Γ (Formula.conj H₁ P₁) := ReadyProof.hyp List.mem_cons_self
  have hChild : ReadyProof.D B history op Γ (oraclePrefixChild ltSymbol Q root₁ (.var 0) ρ₁) := by
    apply ReadyProof.useSequent [P₁] (oraclePrefixGrowR history op parity Q hLt hEq entryTotal root₁ (.var 0) ρ₁)
    intro z hz; have e:=List.mem_singleton.mp hz; subst z; exact ReadyProof.andRight hB
  apply ReadyProof.existsElim hChild
  let root₂:=root₁.rename Nat.succ
  let ρ₂:=shiftAssignment ρ₁
  let H₂:=H₁.rename Nat.succ
  let a : NTerm:=.var 0
  let u : NTerm:=.var 1
  let E:=appendRel u a
  let P₂:=oraclePrefix ltSymbol Q root₂ a ρ₂
  let Δ:=Formula.conj E P₂::Γ.map (Formula.rename Nat.succ)
  change ReadyProof.D B history op Δ ((Formula.ex (.conj R Bad.shiftParams)).rename Nat.succ)
  have hEP : ReadyProof.D B history op Δ (.conj E P₂) := ReadyProof.hyp List.mem_cons_self
  have hH : ReadyProof.D B history op Δ H₂ := by
    have e : Bad.rename Nat.succ=.conj H₂ (oraclePrefix ltSymbol Q root₂ u ρ₂) := by
      unfold Bad oracleBadTemplate
      rw [Formula.rename,oraclePrefixRename]; rfl
    apply ReadyProof.andLeft (q:=oraclePrefix ltSymbol Q root₂ u ρ₂)
    rw [←e]
    exact ReadyProof.hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨Bad,List.mem_cons_self,rfl⟩))
  have hG : ReadyProof.D B history op Δ (Good.at a) := by
    have d := goodProof (NTerm.var ∘ fun i=>i+2) a
    have eH : H.subst (NTerm.var ∘ fun i=>i+2)=H₂ := by
      unfold H₂ H₁; rw [Formula.rename_comp,Formula.rename_as_subst]; rfl
    have er : root.subst (NTerm.var ∘ fun i=>i+2)=root₂ := by
      unfold root₂ root₁; rw [NTerm.rename_comp,NTerm.rename_as_subst]; rfl
    have eρ : (fun i=>(ρ i).subst (NTerm.var ∘ fun i=>i+2))=ρ₂ := by
      funext i; unfold ρ₂ ρ₁ shiftAssignment
      rw [NTerm.rename_comp,NTerm.rename_as_subst]; rfl
    rw [eH,er,eρ] at d
    apply ReadyProof.useSequent [H₂,P₂] d
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases e:z=H₂
    · subst z; exact hH
    · have h:=hz.resolve_left e; subst z; exact ReadyProof.andRight hEP
  apply ReadyProof.existsIntro a
  -- The renamed body at a is exactly the relative edge from u to a,
  -- with the bad template's ambient parameters shifted twice.
  have eR : (R.rename (renLift Nat.succ)).at a=relAt R a u := by
    unfold Formula.at relAt
    rw [Formula.rename_as_subst,Formula.subst_comp]
    apply Formula.subst_congr
    intro n hn
    have h:=oracleTableRelScope Good hGood n hn
    have he:n=0 ∨ n=1:=by omega
    rcases he with rfl|rfl <;> rfl
  have eB : ((Bad.shiftParams).rename (renLift Nat.succ)).at a=
      .conj H₂ P₂ := by
    rw [Formula.shiftParams,Formula.rename_comp,Formula.at,Formula.rename_as_subst,Formula.subst_comp]
    have f : (fun n=>(NTerm.var ((renLift Nat.succ ∘ renLift Nat.succ) n)).subst (argSub a))=
        (fun | 0=>a | j+1=>.var (j+2)) := by
      funext n; cases n <;> rfl
    change Bad.subst (fun n=>(NTerm.var ((renLift Nat.succ ∘ renLift Nat.succ) n)).subst (argSub a))=_
    rw [f]
    unfold Bad oracleBadTemplate
    simp only [Formula.subst,oraclePrefixSubst]
    rw [Formula.rename_as_subst,Formula.subst_comp]
    change Formula.conj _ _=_
    congr 1 <;> try rfl
    · unfold H₂ H₁
      rw [Formula.rename_comp,Formula.rename_as_subst]
      congr 1
    · unfold P₂ root₂ root₁ ρ₂ ρ₁ shiftAssignment
      rw [NTerm.rename_subst,NTerm.rename_comp,NTerm.rename_as_subst]
      congr 1
      funext i
      rw [NTerm.rename_subst,NTerm.rename_comp,NTerm.rename_as_subst]
      rfl
  change ReadyProof.D B history op Δ (.conj ((R.rename (renLift Nat.succ)).at a)
    ((Bad.shiftParams).rename (renLift Nat.succ) |>.at a))
  rw [eR,eB,oracleTableRelAt _ hGood]
  exact ReadyProof.andIntro (ReadyProof.andIntro (ReadyProof.andLeft hEP) hG) (ReadyProof.andIntro hH (ReadyProof.andRight hEP))


#print axioms excludeRelationBadR
#print axioms oraclePrefixPersistentR
end ParameterFreeReaders.Buchholz.ID.ND

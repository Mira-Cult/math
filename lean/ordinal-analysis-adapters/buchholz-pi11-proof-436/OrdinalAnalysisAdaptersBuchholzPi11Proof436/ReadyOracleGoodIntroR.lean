import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleClauseCheckR
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyProofStandard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open ReadyProof
open ParameterFreeReaders.PackedWords (lengthPR)
variable {B:Bank}
noncomputable def allChecksIntroR (history:PR 2)(op:PR 3) (cs : List OracleClause) (u n : NTerm) (Γ : Sequent)
    (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (d : ∀ c∈cs,ReadyProof.D B history op Γ (c.check ltSymbol u n)) : ReadyProof.D B history op Γ (allChecks ltSymbol eqSymbol cs u n) := by
  induction cs with
  | nil=>exact ReadyProof.theoremIn (ReadyProof.arithmetic eqSymbol [.num 0,.num 0] true (fun _=>(hEq _ _).mpr rfl) (eqReflAtomicPRA history op (.num 0)))
  | cons c cs ih=>exact ReadyProof.andIntro (d c List.mem_cons_self) (ih (fun a ha=>d a (List.mem_cons_of_mem _ ha)))

noncomputable def allChecksElimR (history:PR 2)(op:PR 3) (cs : List OracleClause) (u n : NTerm) (Γ : Sequent)
    (d : ReadyProof.D B history op Γ (allChecks ltSymbol eqSymbol cs u n)) (c : OracleClause) (hc : c∈cs) :
    ReadyProof.D B history op Γ (c.check ltSymbol u n) := by
  classical
  induction cs with
  | nil=>exact False.elim (List.not_mem_nil hc)
  | cons a cs ih=>
    by_cases he:c=a
    · subst c; exact ReadyProof.andLeft d
    · exact ih (ReadyProof.andRight d) ((List.mem_cons.mp hc).resolve_left he)

noncomputable def oracleGoodClauseElimR (history:PR 2)(op:PR 3) (cs : List OracleClause) (u n : NTerm) (Γ : Sequent)
    (d : ReadyProof.D B history op Γ ((oracleGood ltSymbol eqSymbol cs).at u))
    (len : ReadyProof.D B history op Γ (graphAtom lengthPR [u] n)) (c : OracleClause) (hc : c∈cs) :
    ReadyProof.D B history op Γ (c.check ltSymbol u n) := by
  rw [oracleGoodAt] at d
  have dd:=ReadyProof.allElim n d
  rw [oracleGoodBodyAt] at dd
  exact allChecksElimR history op cs u n Γ (ReadyProof.impElim dd len) c hc

def clauseCorrectSubstR (history:PR 2)(op:PR 3) (Q H : Formula) (root : NTerm) (ρ : Nat→NTerm)
    (c : OracleClause) (d : ClauseCorrectR B history op Q H root ρ c) (σ : Nat→NTerm) :
    ClauseCorrectR B history op Q (H.subst σ) (root.subst σ) (fun i=>(ρ i).subst σ) c := by
  intro τ η
  rw [Formula.subst_comp,NTerm.subst_comp]
  change ReadyProof.D B history op (H.subst (fun i=>(σ i).subst τ)::correctRoster ltSymbol eqSymbol Q
    (root.subst (fun i=>(σ i).subst τ)) (c.cells.subst η) (fun i=>((ρ i).subst σ).subst τ)) _
  have e : (fun i=>((ρ i).subst σ).subst τ)=(fun i=>(ρ i).subst (fun j=>(σ j).subst τ)) := by
    funext i; exact NTerm.subst_comp _ _ _
  rw [e]
  exact d _ _

def allChecksTransportR (history:PR 2)(op:PR 3) (cs : List OracleClause) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (u n m : NTerm) : ReadyProof.S B history op [allChecks ltSymbol eqSymbol cs u m,(allChecks ltSymbol eqSymbol cs u n).neg,.arith eqSymbol [n,m] false] := by
  let F:=allChecks ltSymbol eqSymbol cs (u.rename Nat.succ) (.var 0)
  have d:=wrapS (StandardProof.equalityTransport (B:=B) (truth:=runtimeTruth history op) eqSymbol hEq F n m) (PRAReady.equalityTransport hEq F n m)
  have e (v : NTerm) : F.at v=allChecks ltSymbol eqSymbol cs u v := by
    unfold F Formula.at
    rw [allChecksSubst,shiftCancel]; rfl
  rw [e,e] at d
  exact ReadyProof.weakenS (by simp [Sequent.Sub]) d

/-- Generic actual source proof that a correct arithmetic prefix
satisfies the finite conjunction of fixed local table clauses. -/
noncomputable def oracleGoodFromPrefixR (history:PR 2)(op:PR 3)(parity:PRSource.GraphParity (runtimeTruth history op)) (cs : List OracleClause)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (Q H : Formula) (root u : NTerm) (ρ : Nat→NTerm)
    (d : ∀ c∈cs,ClauseCorrectR B history op Q H root ρ c) :
    ReadyProof.D B history op [H,oraclePrefix ltSymbol Q root u ρ] ((oracleGood ltSymbol eqSymbol cs).at u) := by
  rw [oracleGoodAt]
  apply ReadyProof.allIntro
  apply ReadyProof.impIntro
  let root₁:=root.rename Nat.succ
  let u₁:=u.rename Nat.succ
  let H₁:=H.rename Nat.succ
  let ρ₁:=shiftAssignment ρ
  let n : NTerm:=.var 0
  let N:=graphAtom lengthPR [u₁] n
  let P₁:=oraclePrefix ltSymbol Q root₁ u₁ ρ₁
  let Γ:=[N,H₁,P₁]
  simp only [List.map_cons,List.map_nil,oraclePrefixRename]
  change ReadyProof.D B history op Γ (allChecks ltSymbol eqSymbol cs u₁ n)
  apply ReadyProof.existsElim (ReadyProof.hyp (by simp [Γ]) : ReadyProof.D B history op Γ P₁)
  let root₂:=root₁.rename Nat.succ
  let u₂:=u₁.rename Nat.succ
  let H₂:=H₁.rename Nat.succ
  let ρ₂:=shiftAssignment ρ₁
  let n₂:=n.rename Nat.succ
  let m : NTerm:=.var 0
  let P₂:=oraclePrefixRecord ltSymbol Q root₂ u₂ m ρ₂
  let N₂:=graphAtom lengthPR [u₂] n₂
  let Δ:=[P₂,N₂,H₂,oraclePrefix ltSymbol Q root₂ u₂ ρ₂]
  unfold Γ N P₁
  rw [show (allChecks ltSymbol eqSymbol cs u₁ n).rename Nat.succ=allChecks ltSymbol eqSymbol cs u₂ n₂ by
    rw [Formula.rename_as_subst,allChecksSubst]; rfl]
  simp only [List.map_cons,List.map_nil,graphRename,oraclePrefixRename]
  change ReadyProof.D B history op Δ (allChecks ltSymbol eqSymbol cs u₂ n₂)
  have hP : ReadyProof.D B history op Δ P₂ := ReadyProof.hyp List.mem_cons_self
  let M:=graphAtom lengthPR [u₂] m
  have hM : ReadyProof.D B history op Δ M := ReadyProof.andLeft (ReadyProof.andRight hP)
  let E:=Formula.arith eqSymbol [m,n₂] true
  have he : ReadyProof.D B history op Δ E := by
    apply ReadyProof.useSequent [M,N₂] (wrapS (graphFunctional parity eqSymbol hEq lengthPR [u₂] rfl m n₂) (PRAReady.graphFunctional parity hEq lengthPR [u₂] rfl m n₂))
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases h:q=M
    · subst q; exact hM
    · have e:=hq.resolve_left h; subst q; exact ReadyProof.hyp (by simp [Δ])
  have hAll : ReadyProof.D B history op Δ (allChecks ltSymbol eqSymbol cs u₂ m) := by
    apply allChecksIntroR history op cs u₂ m Δ hEq
    intro c hc
    let σ : Nat→NTerm:=NTerm.var ∘ fun n=>n+2
    have d' := clauseCorrectSubstR history op Q H root ρ c (d c hc) σ
    have eH : H.subst σ=H₂ := by
      unfold σ H₂ H₁; rw [Formula.rename_comp,Formula.rename_as_subst]; rfl
    have er : root.subst σ=root₂ := by
      unfold σ root₂ root₁; rw [NTerm.rename_comp,NTerm.rename_as_subst]; rfl
    have eρ : (fun i=>(ρ i).subst σ)=ρ₂ := by
      funext i; unfold σ ρ₂ ρ₁ shiftAssignment
      rw [NTerm.rename_comp,NTerm.rename_as_subst]; rfl
    rw [eH,er,eρ] at d'
    apply ReadyProof.useSequent [H₂,P₂] (checkClauseIntroR history op parity hLt hEq Q H₂ root₂ u₂ m ρ₂ c d')
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases e:z=H₂
    · subst z; exact ReadyProof.hyp (by simp [Δ])
    · have h:=hz.resolve_left e; subst z; exact hP
  let All:=allChecks ltSymbol eqSymbol cs u₂ m
  apply ReadyProof.useSequent [All,E] (allChecksTransportR history op cs hEq u₂ m n₂)
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases e:z=All
  · subst z; exact hAll
  · have h:=hz.resolve_left e; subst z; exact he


#print axioms oracleGoodClauseElimR
#print axioms oracleGoodFromPrefixR
end ParameterFreeReaders.Buchholz.ID.ND

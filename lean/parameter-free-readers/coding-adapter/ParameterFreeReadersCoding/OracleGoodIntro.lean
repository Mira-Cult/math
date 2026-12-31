import ParameterFreeReadersCoding.OracleGoodTable
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename graphFunctional)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent shiftAssignment)
open Candidates.ND (Derives hyp andLeft andRight allIntro impIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def clauseCorrectSubst (lt eq : Nat) (Q H : Formula) (root : NTerm) (ρ : Nat→NTerm)
    (c : OracleClause) (d : ClauseCorrect B truth lt eq Q H root ρ c) (σ : Nat→NTerm) :
    ClauseCorrect B truth lt eq Q (H.subst σ) (root.subst σ) (fun i=>(ρ i).subst σ) c := by
  intro τ η
  rw [Formula.subst_comp,NTerm.subst_comp]
  change Derives B truth (H.subst (fun i=>(σ i).subst τ)::correctRoster lt eq Q
    (root.subst (fun i=>(σ i).subst τ)) (c.cells.subst η) (fun i=>((ρ i).subst σ).subst τ)) _
  have e : (fun i=>((ρ i).subst σ).subst τ)=(fun i=>(ρ i).subst (fun j=>(σ j).subst τ)) := by
    funext i; exact NTerm.subst_comp _ _ _
  rw [e]
  exact d _ _

def allChecksTransport (lt eq : Nat) (cs : List OracleClause) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (u n m : NTerm) : StandardProof B truth [allChecks lt eq cs u m,(allChecks lt eq cs u n).neg,.arith eq [n,m] false] := by
  let F:=allChecks lt eq cs (u.rename Nat.succ) (.var 0)
  have d:=StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq F n m
  have e (v : NTerm) : F.at v=allChecks lt eq cs u v := by
    unfold F Formula.at
    rw [allChecksSubst,shiftCancel]; rfl
  rw [e,e] at d
  exact .weaken (by simp [Sequent.Sub]) d

/-- Generic actual source proof that a correct arithmetic prefix
satisfies the finite conjunction of fixed local table clauses. -/
noncomputable def oracleGoodFromPrefix (parity : PRSource.GraphParity truth) (lt eq : Nat) (cs : List OracleClause)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (Q H : Formula) (root u : NTerm) (ρ : Nat→NTerm)
    (d : ∀ c∈cs,ClauseCorrect B truth lt eq Q H root ρ c) :
    Derives B truth [H,oraclePrefix lt Q root u ρ] ((oracleGood lt eq cs).at u) := by
  rw [oracleGoodAt]
  apply allIntro
  apply impIntro
  let root₁:=root.rename Nat.succ
  let u₁:=u.rename Nat.succ
  let H₁:=H.rename Nat.succ
  let ρ₁:=shiftAssignment ρ
  let n : NTerm:=.var 0
  let N:=graphAtom lengthPR [u₁] n
  let P₁:=oraclePrefix lt Q root₁ u₁ ρ₁
  let Γ:=[N,H₁,P₁]
  simp only [List.map_cons,List.map_nil,oraclePrefixRename]
  change Derives B truth Γ (allChecks lt eq cs u₁ n)
  apply existsElim (hyp (by simp [Γ]) : Derives B truth Γ P₁)
  let root₂:=root₁.rename Nat.succ
  let u₂:=u₁.rename Nat.succ
  let H₂:=H₁.rename Nat.succ
  let ρ₂:=shiftAssignment ρ₁
  let n₂:=n.rename Nat.succ
  let m : NTerm:=.var 0
  let P₂:=oraclePrefixRecord lt Q root₂ u₂ m ρ₂
  let N₂:=graphAtom lengthPR [u₂] n₂
  let Δ:=[P₂,N₂,H₂,oraclePrefix lt Q root₂ u₂ ρ₂]
  unfold Γ N P₁
  rw [show (allChecks lt eq cs u₁ n).rename Nat.succ=allChecks lt eq cs u₂ n₂ by
    rw [Formula.rename_as_subst,allChecksSubst]; rfl]
  simp only [List.map_cons,List.map_nil,graphRename,oraclePrefixRename]
  change Derives B truth Δ (allChecks lt eq cs u₂ n₂)
  have hP : Derives B truth Δ P₂ := hyp List.mem_cons_self
  let M:=graphAtom lengthPR [u₂] m
  have hM : Derives B truth Δ M := andLeft (andRight hP)
  let E:=Formula.arith eq [m,n₂] true
  have he : Derives B truth Δ E := by
    apply useSequent [M,N₂] (graphFunctional parity eq hEq lengthPR [u₂] rfl m n₂)
    intro q hq; simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    by_cases h:q=M
    · subst q; exact hM
    · have e:=hq.resolve_left h; subst q; exact hyp (by simp [Δ])
  have hAll : Derives B truth Δ (allChecks lt eq cs u₂ m) := by
    apply allChecksIntro _ _ _ _ _ _ hEq
    intro c hc
    let σ : Nat→NTerm:=NTerm.var ∘ fun n=>n+2
    have d' := clauseCorrectSubst lt eq Q H root ρ c (d c hc) σ
    have eH : H.subst σ=H₂ := by
      unfold σ H₂ H₁; rw [Formula.rename_comp,Formula.rename_as_subst]; rfl
    have er : root.subst σ=root₂ := by
      unfold σ root₂ root₁; rw [NTerm.rename_comp,NTerm.rename_as_subst]; rfl
    have eρ : (fun i=>(ρ i).subst σ)=ρ₂ := by
      funext i; unfold σ ρ₂ ρ₁ shiftAssignment
      rw [NTerm.rename_comp,NTerm.rename_as_subst]; rfl
    rw [eH,er,eρ] at d'
    apply useSequent [H₂,P₂] (checkClauseIntro parity lt eq hLt hEq Q H₂ root₂ u₂ m ρ₂ c d')
    intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    by_cases e:z=H₂
    · subst z; exact hyp (by simp [Δ])
    · have h:=hz.resolve_left e; subst z; exact hP
  let All:=allChecks lt eq cs u₂ m
  apply useSequent [All,E] (allChecksTransport lt eq cs hEq u₂ m n₂)
  intro z hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
  by_cases e:z=All
  · subst z; exact hAll
  · have h:=hz.resolve_left e; subst z; exact he

#print axioms oracleGoodFromPrefix
end ParameterFreeReaders.Buchholz.ID.ND

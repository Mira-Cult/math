import ParameterFreeReadersCoding.OracleNodeCorrect
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity)
open Candidates (Guard graphGuard useSequent)
open Candidates.ND (Derives hyp impIntro imp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def singletonInputTransport (_parity : GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (a b e : NTerm) :
    StandardProof B truth [graphAtom pathSingletonPR [b] e,(graphAtom pathSingletonPR [a] e).neg,
      .arith eq [a,b] false] := by
  apply guardedArithmetic [graphGuard pathSingletonPR [a] e,⟨eq,[a,b],true⟩] (graphGuard pathSingletonPR [b] e)
  intro env h
  have he := (hEq _ _).mp (h ⟨eq,[a,b],true⟩ (by simp))
  have hg := h (graphGuard pathSingletonPR [a] e) List.mem_cons_self
  change truth (PRSource.graphSymbol pathSingletonPR) [e.eval env,a.eval env]=true at hg
  change truth (PRSource.graphSymbol pathSingletonPR) [e.eval env,b.eval env]=true
  rw [←he]; exact hg

/-- The root condition is the exact finite source truth derivation
after binding the singleton numerical environment. -/
def RootTruth (B : Bank) (truth : Nat→List Nat→Bool) (oracle : Nat)
    (W F H : Formula) (root : NTerm) (ρ : Nat→NTerm) : Type :=
  ∀ σ e, Derives B truth [H.subst σ,graphAtom pathSingletonPR [root.subst σ] e]
    (envEvalOracle F oracle (W.subst (subLift (fun i=>(ρ i).subst σ))) e)

noncomputable def oracleRootCorrect (parity : GraphParity truth) (lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F H : Formula) (root : NTerm) (ρ : Nat→NTerm)
    (hT : RootTruth B truth oracle W F H root ρ) :
    ClauseCorrect B truth lt eq (analyticEntryTemplate eq oracle W F) H root ρ (rootClause lt) := by
  intro σ τ
  let Q:=analyticEntryTemplate eq oracle W F
  let root':=root.subst σ
  let ρ':=fun i=>(ρ i).subst σ
  let V:=W.subst (subLift ρ')
  let a:=τ 0; let e:=τ 1; let k:=τ 2; let z:=τ 3
  let Z:=entryCorrect lt eq Q root' (.num 0) a ρ'
  let C:=entryCorrect lt eq Q root' k z ρ'
  let G:=graphAtom pathSingletonPR [a] e
  let K:=keyGraph 1 e k
  change Derives B truth [H.subst σ,Z,C] (imp G (imp K (active lt z)))
  apply impIntro; apply impIntro
  let Γ:=[K,G,H.subst σ,Z,C]
  change Derives B truth Γ (active lt z)
  have he : Derives B truth Γ (.arith eq [a,root'] true) :=
    useSequent [Z] (entryHeaderRead lt eq Q hLt hEq root' a ρ') (fun q h=>by
      have he:=List.mem_singleton.mp h; subst q; exact hyp (by simp [Γ]))
  have hg : Derives B truth Γ (graphAtom pathSingletonPR [root'] e) :=
    useTwo (singletonInputTransport parity eq hEq a root' e) (hyp (by simp [Γ,G])) he
  have ht : Derives B truth Γ (envEvalOracle F oracle V e) :=
    useTwo (hT σ e) (hyp (by simp [Γ])) hg
  have hs : Derives B truth Γ (taskSpec eq oracle V F e z):=taskCellSpec parity lt eq oracle hLt hEq W F F root' k z e 1 ρ' (oracleTaskSelf 1 F)
    (Γ:=Γ) (hyp (by simp [Γ,C,Q])) (hyp List.mem_cons_self)
  exact taskActivity lt eq oracle V F e z hLt hEq hs ht

noncomputable def analyticClauseCorrect (parity : GraphParity truth) (lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F H : Formula) (root : NTerm) (ρ : Nat→NTerm)
    (hT : RootTruth B truth oracle W F H root ρ) (c : OracleClause) (hc : c∈analyticClauses lt eq oracle F) :
    ClauseCorrect B truth lt eq (analyticEntryTemplate eq oracle W F) H root ρ c := by
  by_cases he:c=rootClause lt
  · subst c; exact oracleRootCorrect parity lt eq oracle hLt hEq W F H root ρ hT
  · have hm : c∈(oracleTasks 1 F).flatMap (fun (t,C)=>oracleNodeClauses lt eq oracle t C) :=
      (List.mem_cons.mp hc).resolve_left he
    let p:=Classical.choose (List.mem_flatMap.mp hm)
    have hp:=Classical.choose_spec (List.mem_flatMap.mp hm)
    exact oracleNodeCorrect parity lt eq oracle hLt hEq W F p.2 H root ρ p.1 hp.1 c hp.2

#print axioms analyticClauseCorrect
end ParameterFreeReaders.Buchholz.ID.ND

import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleNodeCorrect
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open Candidates.ND (imp)
variable {B : Bank} {history : PR 2} {op : PR 3}
abbrev ReadyRootTruth (B : Bank) (history : PR 2) (op : PR 3) (oracle : Nat)
    (W F H : Formula) (root : NTerm) (ρ : Nat→NTerm) : Type :=
  ∀ σ e, ReadyProof.D B history op [H.subst σ,graphAtom pathSingletonPR [root.subst σ] e]
    (envEvalOracle F oracle (W.subst (subLift (fun i=>(ρ i).subst σ))) e)

noncomputable def oracleRootCorrectR (parity : GraphParity (runtimeTruth history op)) (oracle : Nat)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (W F H : Formula) (root : NTerm) (ρ : Nat→NTerm)
    (hT : ReadyRootTruth B history op oracle W F H root ρ) :
    ReadyClauseCorrect B history op (analyticEntryTemplate eqSymbol oracle W F) H root ρ (rootClause ltSymbol) := by
  intro σ τ
  let Q:=analyticEntryTemplate eqSymbol oracle W F
  let root':=root.subst σ
  let ρ':=fun i=>(ρ i).subst σ
  let V:=W.subst (subLift ρ')
  let a:=τ 0; let e:=τ 1; let k:=τ 2; let z:=τ 3
  let Z:=entryCorrect ltSymbol eqSymbol Q root' (.num 0) a ρ'
  let C:=entryCorrect ltSymbol eqSymbol Q root' k z ρ'
  let G:=graphAtom pathSingletonPR [a] e
  let K:=keyGraph 1 e k
  change ReadyProof.D B history op [H.subst σ,Z,C] (imp G (imp K (active ltSymbol z)))
  apply ReadyProof.impIntro; apply ReadyProof.impIntro
  let Γ:=[K,G,H.subst σ,Z,C]
  change ReadyProof.D B history op Γ (active ltSymbol z)
  have he : ReadyProof.D B history op Γ (.arith eqSymbol [a,root'] true) :=
    ReadyProof.useSequent [Z] ⟨entryHeaderRead ltSymbol eqSymbol Q hLt hEq root' a ρ',by apply entryHeaderRead_ready⟩ (fun q h=>by
      have he:=List.mem_singleton.mp h; subst q; exact ReadyProof.hyp (by simp [Γ]))
  have hg : ReadyProof.D B history op Γ (graphAtom pathSingletonPR [root'] e) :=
    useTwoR ⟨singletonInputTransport parity eqSymbol hEq a root' e,by apply PRAReady.singletonInputTransport⟩ (ReadyProof.hyp (by simp [Γ,G])) he
  have ht : ReadyProof.D B history op Γ (envEvalOracle F oracle V e) :=
    useTwoR (hT σ e) (ReadyProof.hyp (by simp [Γ])) hg
  have hs : ReadyProof.D B history op Γ (taskSpec eqSymbol oracle V F e z):=taskCellSpecR parity hLt hEq oracle W F F root' k z e 1 ρ' (oracleTaskSelf 1 F)
    (Γ:=Γ) (ReadyProof.hyp (by simp [Γ,C,Q])) (ReadyProof.hyp List.mem_cons_self)
  exact taskActivityR oracle V F e z hLt hEq hs ht

noncomputable def analyticClauseCorrectR (parity : GraphParity (runtimeTruth history op)) (oracle : Nat)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (W F H : Formula) (root : NTerm) (ρ : Nat→NTerm)
    (hT : ReadyRootTruth B history op oracle W F H root ρ) (c : OracleClause) (hc : c∈analyticClauses ltSymbol eqSymbol oracle F) :
    ReadyClauseCorrect B history op (analyticEntryTemplate eqSymbol oracle W F) H root ρ c := by
  by_cases he:c=rootClause ltSymbol
  · subst c; exact oracleRootCorrectR parity oracle hLt hEq W F H root ρ hT
  · have hm : c∈(oracleTasks 1 F).flatMap (fun (t,C)=>oracleNodeClauses ltSymbol eqSymbol oracle t C) :=
      (List.mem_cons.mp hc).resolve_left he
    let p:=Classical.choose (List.mem_flatMap.mp hm)
    have hp:=Classical.choose_spec (List.mem_flatMap.mp hm)
    exact oracleNodeCorrectR parity oracle hLt hEq W F p.2 H root ρ p.1 hp.1 c hp.2


#print axioms analyticClauseCorrectR
end ParameterFreeReaders.Buchholz.ID.ND

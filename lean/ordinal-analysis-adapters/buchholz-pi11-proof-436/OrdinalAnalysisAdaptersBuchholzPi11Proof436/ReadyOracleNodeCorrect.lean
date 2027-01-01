import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyTaskBuilders
import OrdinalAnalysisAdaptersBuchholzPi11Proof436.ReadyOracleTaskExSelected
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Candidates Aperture.Bridge PRSource
open Candidates.ND (imp)
variable {B : Bank} {history : PR 2} {op : PR 3}
abbrev ReadyClauseCorrect (B : Bank) (history : PR 2) (op : PR 3)
    (Q H : Formula) (root : NTerm) (ρ : Nat→NTerm) (c : OracleClause) : Type :=
  ∀ σ τ, ReadyProof.D B history op (H.subst σ::correctRoster ltSymbol eqSymbol Q (root.subst σ) (c.cells.subst τ) (fun i=>(ρ i).subst σ))
    (c.result.subst τ)
noncomputable def oracleNodeCorrectR (parity : GraphParity (runtimeTruth history op)) (oracle : Nat)
    (hLt : ∀ x y,runtimeTruth history op ltSymbol [x,y]=true ↔ x<y) (hEq : ∀ x y,runtimeTruth history op eqSymbol [x,y]=true ↔ x=y)
    (W F C H : Formula) (root : NTerm) (ρ : Nat→NTerm) (tag : Nat)
    (ht : (tag,C)∈oracleTasks 1 F) (c : OracleClause) (hc : c∈oracleNodeClauses ltSymbol eqSymbol oracle tag C) :
    ReadyClauseCorrect B history op (analyticEntryTemplate eqSymbol oracle W F) H root ρ c := by
  intro σ τ
  let root':=root.subst σ
  let ρ':=fun i=>(ρ i).subst σ
  let V:=W.subst (subLift ρ')
  let Q:=analyticEntryTemplate eqSymbol oracle W F
  let E (k z : NTerm):=entryCorrect ltSymbol eqSymbol Q root' k z ρ'
  let e:=τ 0; let k:=τ 1; let x:=τ 2
  let l:=τ 3; let y:=τ 4; let m:=τ 5; let z:=τ 6
  have task {Γ : Sequent} (t : Nat) (A : Formula) (ha : (t,A)∈oracleTasks 1 F)
      (e k z : NTerm) (hE : E k z∈Γ) (hG : keyGraph t e k∈Γ) :
      ReadyProof.D B history op Γ (taskSpec eqSymbol oracle V A e z) :=
    taskCellSpecR parity hLt hEq oracle W F A root' k z e t ρ' ha (ReadyProof.hyp hE) (ReadyProof.hyp hG)
  have bit {Γ : Sequent} (e k z : NTerm) (hE : E k z∈Γ) (hG : keyGraph 0 e k∈Γ) :
      ReadyProof.D B history op Γ (bitSpec eqSymbol V e z) :=
    bitCellSpecR parity hLt hEq oracle W F root' k z e ρ' (ReadyProof.hyp hE) (ReadyProof.hyp hG)
  cases C with
  | conj A D=>
    have hL:=oracleTaskLeft 1 F A D tag true ht
    have hR:=oracleTaskRight 1 F A D tag true ht
    let P:=keyGraph tag e k
    let L:=keyGraph (tag+1) e l
    let R:=keyGraph (tag+1+oracleNodeCount A) e l
    let X:=active ltSymbol x
    let Y:=active ltSymbol y
    let C₀:OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4)],
      imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 0) (.var 3)) (imp (active ltSymbol (.var 2)) (active ltSymbol (.var 4))))⟩
    let C₁:OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4)],
      imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1+oracleNodeCount A) (.var 0) (.var 3)) (imp (active ltSymbol (.var 2)) (active ltSymbol (.var 4))))⟩
    have hh : c=C₀ ∨ c=C₁ := by simpa [oracleNodeClauses,C₀,C₁] using hc
    by_cases he:c=C₀
    · subst c
      change ReadyProof.D B history op [H.subst σ,E k x,E l y] (imp P (imp L (imp X Y)))
      apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro
      exact taskConjLeftR oracle V A D e x y hLt hEq
        (task tag (.conj A D) ht e k x (by simp [P,L,X]) (by simp [P,L,X])) (ReadyProof.hyp List.mem_cons_self)
        (task (tag+1) A hL e l y (by simp [P,L,X]) (by simp [P,L,X]))
    · have he':c=C₁ :=hh.resolve_left he
      subst c
      change ReadyProof.D B history op [H.subst σ,E k x,E l y] (imp P (imp R (imp X Y)))
      apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro
      exact taskConjRightR oracle V A D e x y hLt hEq
        (task tag (.conj A D) ht e k x (by simp [P,R,X]) (by simp [P,R,X])) (ReadyProof.hyp List.mem_cons_self)
        (task (tag+1+oracleNodeCount A) D hR e l y (by simp [P,R,X]) (by simp [P,R,X]))
  | disj A D=>
    have he:=List.mem_singleton.mp hc
    subst c
    have hL:=oracleTaskLeft 1 F A D tag false ht
    have hR:=oracleTaskRight 1 F A D tag false ht
    change ReadyProof.D B history op [H.subst σ,E k x,E l y,E m z]
      (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e l) (imp (keyGraph (tag+1+oracleNodeCount A) e m)
        (imp (active ltSymbol x) (.disj (.conj (.arith eqSymbol [x,.num 1] true) (active ltSymbol y)) (.conj (.arith eqSymbol [x,.num 2] true) (active ltSymbol z)))))))
    apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro
    apply ReadyProof.useSequent [taskSpec eqSymbol oracle V (.disj A D) e x,active ltSymbol x,taskSpec eqSymbol oracle V A e y,taskSpec eqSymbol oracle V D e z]
      ⟨taskDisjBranches ltSymbol eqSymbol oracle V A D e x y z hLt hEq, by apply taskDisjBranches_ready⟩
    intro q h
    by_cases he:q=taskSpec eqSymbol oracle V (.disj A D) e x
    · subst q; exact task tag (.disj A D) ht e k x (by simp) (by simp)
    by_cases he':q=active ltSymbol x
    · subst q; exact ReadyProof.hyp List.mem_cons_self
    by_cases he'':q=taskSpec eqSymbol oracle V A e y
    · subst q; exact task (tag+1) A hL e l y (by simp) (by simp)
    have hq:q=taskSpec eqSymbol oracle V D e z := by simpa [he,he',he''] using h
    subst q; exact task (tag+1+oracleNodeCount A) D hR e m z (by simp) (by simp)
  | all A=>
    have he:=List.mem_singleton.mp hc
    subst c
    have hA:=oracleTaskQuant 1 F A tag true ht
    change ReadyProof.D B history op [H.subst σ,E k x,E m z]
      (imp (keyGraph tag e k) (imp (keyGraph (tag+1) y m) (imp (graphAtom envConsPR [l,e] y)
        (imp (active ltSymbol x) (active ltSymbol z)))))
    apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro
    exact taskAllChildR oracle V A e l y x z hLt hEq
      (task tag (.all A) ht e k x (by simp) (by simp)) (ReadyProof.hyp List.mem_cons_self) (ReadyProof.hyp (by simp))
      (task (tag+1) A hA y m z (by simp) (by simp))
  | ex A=>
    have he:=List.mem_singleton.mp hc
    subst c
    have hA:=oracleTaskQuant 1 F A tag false ht
    change ReadyProof.D B history op [H.subst σ,E k x,E m z]
      (imp (keyGraph tag e k) (imp (keyGraph (tag+1) y m) (imp (graphAtom envConsPR [l,e] y)
        (imp (.arith eqSymbol [x,l.succ] true) (active ltSymbol z)))))
    apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro
    let Γ:=[.arith eqSymbol [x,l.succ] true,graphAtom envConsPR [l,e] y,keyGraph (tag+1) y m,keyGraph tag e k,H.subst σ,E k x,E m z]
    change ReadyProof.D B history op Γ (active ltSymbol z)
    have hEqX : ReadyProof.D B history op Γ (.arith eqSymbol [x,l.succ] true):=ReadyProof.hyp List.mem_cons_self
    have hAct : ReadyProof.D B history op Γ (active ltSymbol x) :=
      ReadyProof.useSequent [.arith eqSymbol [x,l.succ] true] ⟨activeFromEqNum ltSymbol eqSymbol hLt hEq x l,by apply PRAReady.activeFromEqNum⟩ (fun q h=>by
        have he:=List.mem_singleton.mp h; subst q; exact hEqX)
    have hS:=task tag (.ex A) ht e k x (Γ:=Γ) (by simp [Γ]) (by simp [Γ])
    have hActive:=useTwoR ⟨taskActiveRead ltSymbol eqSymbol oracle V (.ex A) e x hLt hEq,by apply taskActiveRead_ready⟩ hS hAct
    have hG : ReadyProof.D B history op Γ (graphAtom envConsPR [l,e] y):=ReadyProof.hyp (by simp [Γ])
    have hChild := ReadyProof.useSequent [taskActiveSpec eqSymbol oracle V (.ex A) e x,.arith eqSymbol [x,l.succ] true,graphAtom envConsPR [l,e] y]
      (taskExSelectedR parity oracle V A x l e y hEq) (fun q h=>by
        by_cases he:q=taskActiveSpec eqSymbol oracle V (.ex A) e x
        · subst q; exact hActive
        by_cases he':q=.arith eqSymbol [x,l.succ] true
        · subst q; exact hEqX
        have he'':q=graphAtom envConsPR [l,e] y := by simpa [he,he'] using h
        subst q; exact hG)
    exact taskActivityR oracle V A y z hLt hEq (task (tag+1) A hA y m z (by simp [Γ]) (by simp [Γ])) hChild
  | arith s args b=>
    have he:=List.mem_singleton.mp hc
    subst c
    simp only [imp,Formula.subst,Formula.neg_subst,envEvalSubst]
    change ReadyProof.D B history op [H.subst σ,E k x] (imp (keyGraph tag e k) (imp (active ltSymbol x) (envEval (.arith s args b) e)))
    apply ReadyProof.impIntro; apply ReadyProof.impIntro
    rw [←envArithNoReplace s args b e oracle V]
    exact taskTruthR oracle V (.arith s args b) e x hLt hEq
      (task tag (.arith s args b) ht e k x (by simp) (by simp)) (ReadyProof.hyp List.mem_cons_self)
  | row i t b=>
    by_cases he:i=oracle
    · subst i
      simp only [oracleNodeClauses,ite_true,List.mem_singleton] at hc
      subst c
      cases b <;>
        change ReadyProof.D B history op [H.subst σ,E k x,E y m]
          (imp (keyGraph tag e k) (imp (graphAtom (envTermPR t) [e] l) (imp (keyGraph 0 l y)
            (imp (active ltSymbol x) _))))
      all_goals
        apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro; apply ReadyProof.impIntro
        apply taskOracleLiteralR parity oracle V t e l x m _ hLt hEq
          (task tag (.row oracle t _) ht e k x (by simp) (by simp)) (ReadyProof.hyp List.mem_cons_self)
          (ReadyProof.hyp (by simp)) (bit l y m (by simp) (by simp))
    · simp only [oracleNodeClauses,ite_eq_right he,List.mem_singleton] at hc
      subst c
      simp only [imp,Formula.subst,Formula.neg_subst,envEvalSubst]
      change ReadyProof.D B history op [H.subst σ,E k x] (imp (keyGraph tag e k) (imp (active ltSymbol x) (envEval (.row i t b) e)))
      apply ReadyProof.impIntro; apply ReadyProof.impIntro
      rw [←envRowNoReplace i oracle he V t e b]
      exact taskTruthR oracle V (.row i t b) e x hLt hEq
        (task tag (.row i t b) ht e k x (by simp) (by simp)) (ReadyProof.hyp List.mem_cons_self)


#print axioms oracleNodeCorrectR
end ParameterFreeReaders.Buchholz.ID.ND

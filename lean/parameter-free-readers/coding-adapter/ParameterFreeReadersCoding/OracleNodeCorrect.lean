import ParameterFreeReadersCoding.OracleCellSpec
import ParameterFreeReadersCoding.OracleTaskExistential
import ParameterFreeReadersCoding.OracleLiteralNoReplace
import ParameterFreeReadersCoding.OracleTaskSubtree
set_option autoImplicit false
set_option maxRecDepth 1024
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom GraphParity)
open Candidates (envConsPR useSequent)
open Candidates.ND (Derives hyp impIntro imp)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Every fixed subformula's local implication follows from the
decoded entry specifications for the parent and children. -/
noncomputable def oracleNodeCorrect (parity : GraphParity truth) (lt eq oracle : Nat)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (W F C H : Formula) (root : NTerm) (ρ : Nat→NTerm) (tag : Nat)
    (ht : (tag,C)∈oracleTasks 1 F) (c : OracleClause) (hc : c∈oracleNodeClauses lt eq oracle tag C) :
    ClauseCorrect B truth lt eq (analyticEntryTemplate eq oracle W F) H root ρ c := by
  intro σ τ
  let root':=root.subst σ
  let ρ':=fun i=>(ρ i).subst σ
  let V:=W.subst (subLift ρ')
  let Q:=analyticEntryTemplate eq oracle W F
  let E (k z : NTerm):=entryCorrect lt eq Q root' k z ρ'
  let e:=τ 0; let k:=τ 1; let x:=τ 2
  let l:=τ 3; let y:=τ 4; let m:=τ 5; let z:=τ 6
  have task {Γ : Sequent} (t : Nat) (A : Formula) (ha : (t,A)∈oracleTasks 1 F)
      (e k z : NTerm) (hE : E k z∈Γ) (hG : keyGraph t e k∈Γ) :
      Derives B truth Γ (taskSpec eq oracle V A e z) :=
    taskCellSpec parity lt eq oracle hLt hEq W F A root' k z e t ρ' ha (hyp hE) (hyp hG)
  have bit {Γ : Sequent} (e k z : NTerm) (hE : E k z∈Γ) (hG : keyGraph 0 e k∈Γ) :
      Derives B truth Γ (bitSpec eq V e z) :=
    bitCellSpec parity lt eq oracle hLt hEq W F root' k z e ρ' (hyp hE) (hyp hG)
  cases C with
  | conj A D=>
    have hL:=oracleTaskLeft 1 F A D tag true ht
    have hR:=oracleTaskRight 1 F A D tag true ht
    let P:=keyGraph tag e k
    let L:=keyGraph (tag+1) e l
    let R:=keyGraph (tag+1+oracleNodeCount A) e l
    let X:=active lt x
    let Y:=active lt y
    let C₀:OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4)],
      imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1) (.var 0) (.var 3)) (imp (active lt (.var 2)) (active lt (.var 4))))⟩
    let C₁:OracleClause:=⟨[(.var 1,.var 2),(.var 3,.var 4)],
      imp (keyGraph tag (.var 0) (.var 1)) (imp (keyGraph (tag+1+oracleNodeCount A) (.var 0) (.var 3)) (imp (active lt (.var 2)) (active lt (.var 4))))⟩
    have hh : c=C₀ ∨ c=C₁ := by simpa [oracleNodeClauses,C₀,C₁] using hc
    by_cases he:c=C₀
    · subst c
      change Derives B truth [H.subst σ,E k x,E l y] (imp P (imp L (imp X Y)))
      apply impIntro; apply impIntro; apply impIntro
      exact taskConjLeft lt eq oracle V A D e x y hLt hEq
        (task tag (.conj A D) ht e k x (by simp [P,L,X]) (by simp [P,L,X])) (hyp List.mem_cons_self)
        (task (tag+1) A hL e l y (by simp [P,L,X]) (by simp [P,L,X]))
    · have he':c=C₁ :=hh.resolve_left he
      subst c
      change Derives B truth [H.subst σ,E k x,E l y] (imp P (imp R (imp X Y)))
      apply impIntro; apply impIntro; apply impIntro
      exact taskConjRight lt eq oracle V A D e x y hLt hEq
        (task tag (.conj A D) ht e k x (by simp [P,R,X]) (by simp [P,R,X])) (hyp List.mem_cons_self)
        (task (tag+1+oracleNodeCount A) D hR e l y (by simp [P,R,X]) (by simp [P,R,X]))
  | disj A D=>
    have he:=List.mem_singleton.mp hc
    subst c
    have hL:=oracleTaskLeft 1 F A D tag false ht
    have hR:=oracleTaskRight 1 F A D tag false ht
    change Derives B truth [H.subst σ,E k x,E l y,E m z]
      (imp (keyGraph tag e k) (imp (keyGraph (tag+1) e l) (imp (keyGraph (tag+1+oracleNodeCount A) e m)
        (imp (active lt x) (.disj (.conj (.arith eq [x,.num 1] true) (active lt y)) (.conj (.arith eq [x,.num 2] true) (active lt z)))))))
    apply impIntro; apply impIntro; apply impIntro; apply impIntro
    apply useSequent [taskSpec eq oracle V (.disj A D) e x,active lt x,taskSpec eq oracle V A e y,taskSpec eq oracle V D e z]
      (taskDisjBranches lt eq oracle V A D e x y z hLt hEq)
    intro q h
    by_cases he:q=taskSpec eq oracle V (.disj A D) e x
    · subst q; exact task tag (.disj A D) ht e k x (by simp) (by simp)
    by_cases he':q=active lt x
    · subst q; exact hyp List.mem_cons_self
    by_cases he'':q=taskSpec eq oracle V A e y
    · subst q; exact task (tag+1) A hL e l y (by simp) (by simp)
    have hq:q=taskSpec eq oracle V D e z := by simpa [he,he',he''] using h
    subst q; exact task (tag+1+oracleNodeCount A) D hR e m z (by simp) (by simp)
  | all A=>
    have he:=List.mem_singleton.mp hc
    subst c
    have hA:=oracleTaskQuant 1 F A tag true ht
    change Derives B truth [H.subst σ,E k x,E m z]
      (imp (keyGraph tag e k) (imp (keyGraph (tag+1) y m) (imp (graphAtom envConsPR [l,e] y)
        (imp (active lt x) (active lt z)))))
    apply impIntro; apply impIntro; apply impIntro; apply impIntro
    exact taskAllChild lt eq oracle V A e l y x z hLt hEq
      (task tag (.all A) ht e k x (by simp) (by simp)) (hyp List.mem_cons_self) (hyp (by simp))
      (task (tag+1) A hA y m z (by simp) (by simp))
  | ex A=>
    have he:=List.mem_singleton.mp hc
    subst c
    have hA:=oracleTaskQuant 1 F A tag false ht
    change Derives B truth [H.subst σ,E k x,E m z]
      (imp (keyGraph tag e k) (imp (keyGraph (tag+1) y m) (imp (graphAtom envConsPR [l,e] y)
        (imp (.arith eq [x,l.succ] true) (active lt z)))))
    apply impIntro; apply impIntro; apply impIntro; apply impIntro
    let Γ:=[.arith eq [x,l.succ] true,graphAtom envConsPR [l,e] y,keyGraph (tag+1) y m,keyGraph tag e k,H.subst σ,E k x,E m z]
    change Derives B truth Γ (active lt z)
    have hEqX : Derives B truth Γ (.arith eq [x,l.succ] true):=hyp List.mem_cons_self
    have hAct : Derives B truth Γ (active lt x) :=
      useSequent [.arith eq [x,l.succ] true] (activeFromEqNum lt eq hLt hEq x l) (fun q h=>by
        have he:=List.mem_singleton.mp h; subst q; exact hEqX)
    have hS:=task tag (.ex A) ht e k x (Γ:=Γ) (by simp [Γ]) (by simp [Γ])
    have hActive:=useTwo (taskActiveRead lt eq oracle V (.ex A) e x hLt hEq) hS hAct
    have hG : Derives B truth Γ (graphAtom envConsPR [l,e] y):=hyp (by simp [Γ])
    have hChild := useSequent [taskActiveSpec eq oracle V (.ex A) e x,.arith eq [x,l.succ] true,graphAtom envConsPR [l,e] y]
      (taskExSelected parity eq oracle V A x l e y hEq) (fun q h=>by
        by_cases he:q=taskActiveSpec eq oracle V (.ex A) e x
        · subst q; exact hActive
        by_cases he':q=.arith eq [x,l.succ] true
        · subst q; exact hEqX
        have he'':q=graphAtom envConsPR [l,e] y := by simpa [he,he'] using h
        subst q; exact hG)
    exact taskActivity lt eq oracle V A y z hLt hEq (task (tag+1) A hA y m z (by simp [Γ]) (by simp [Γ])) hChild
  | arith s args b=>
    have he:=List.mem_singleton.mp hc
    subst c
    simp only [imp,Formula.subst,Formula.neg_subst,envEvalSubst]
    change Derives B truth [H.subst σ,E k x] (imp (keyGraph tag e k) (imp (active lt x) (envEval (.arith s args b) e)))
    apply impIntro; apply impIntro
    rw [←envArithNoReplace s args b e oracle V]
    exact taskTruth lt eq oracle V (.arith s args b) e x hLt hEq
      (task tag (.arith s args b) ht e k x (by simp) (by simp)) (hyp List.mem_cons_self)
  | row i t b=>
    by_cases he:i=oracle
    · subst i
      simp only [oracleNodeClauses,ite_true,List.mem_singleton] at hc
      subst c
      cases b <;>
        change Derives B truth [H.subst σ,E k x,E y m]
          (imp (keyGraph tag e k) (imp (graphAtom (envTermPR t) [e] l) (imp (keyGraph 0 l y)
            (imp (active lt x) _))))
      all_goals
        apply impIntro; apply impIntro; apply impIntro; apply impIntro
        apply taskOracleLiteral parity lt eq oracle V t e l x m _ hLt hEq
          (task tag (.row oracle t _) ht e k x (by simp) (by simp)) (hyp List.mem_cons_self)
          (hyp (by simp)) (bit l y m (by simp) (by simp))
    · simp only [oracleNodeClauses,ite_eq_right he,List.mem_singleton] at hc
      subst c
      simp only [imp,Formula.subst,Formula.neg_subst,envEvalSubst]
      change Derives B truth [H.subst σ,E k x] (imp (keyGraph tag e k) (imp (active lt x) (envEval (.row i t b) e)))
      apply impIntro; apply impIntro
      rw [←envRowNoReplace i oracle he V t e b]
      exact taskTruth lt eq oracle V (.row i t b) e x hLt hEq
        (task tag (.row i t b) ht e k x (by simp) (by simp)) (hyp List.mem_cons_self)

#print axioms oracleNodeCorrect
end ParameterFreeReaders.Buchholz.ID.ND

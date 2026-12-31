import ParameterFreeReadersCoding.OracleClauseIntro
set_option autoImplicit false
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge
open PRSource (graphAtom graphRename graphFunctional)
open ParameterFreeReaders.PackedWords (lengthPR)
open Candidates (useSequent shiftAssignment)
open Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight allIntro allElim impIntro impElim imp weaken existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

def allChecks (lt eq : Nat) (cs : List OracleClause) (u n : NTerm) : Formula :=
  match cs with
  | []=>.arith eq [.num 0,.num 0] true
  | c::cs=>.conj (c.check lt u n) (allChecks lt eq cs u n)

def oracleGood (lt eq : Nat) (cs : List OracleClause) : Formula :=
  .all (imp (graphAtom lengthPR [.var 1] (.var 0)) (allChecks lt eq cs (.var 1) (.var 0)))

theorem allChecksSubst (lt eq : Nat) (cs : List OracleClause) (u n : NTerm) (σ : Nat→NTerm) :
    (allChecks lt eq cs u n).subst σ=allChecks lt eq cs (u.subst σ) (n.subst σ) := by
  induction cs with
  | nil=>rfl
  | cons c cs ih=>simp only [allChecks,Formula.subst,OracleClause.checkSubst,ih]

theorem oracleGoodAt (lt eq : Nat) (cs : List OracleClause) (u : NTerm) :
    (oracleGood lt eq cs).at u=.all (imp (graphAtom lengthPR [u.rename Nat.succ] (.var 0))
      (allChecks lt eq cs (u.rename Nat.succ) (.var 0))) := by
  simp only [oracleGood,Formula.at,Formula.subst,imp,Formula.neg_subst,graphSubst,List.map_cons,List.map_nil,allChecksSubst]
  rfl

theorem oracleGoodScope (lt eq : Nat) (cs : List OracleClause) :
    ∀ n∈(oracleGood lt eq cs).free,n=0 := by
  intro n hn
  have e : (oracleGood lt eq cs).subst (fun j=>if j<1 then .var j else .num 0)=oracleGood lt eq cs := by
    simp only [oracleGood,Formula.subst,imp,Formula.neg_subst,graphSubst,List.map_cons,List.map_nil,allChecksSubst]
    rfl
  have h := formulaBoundBySubst _ _ e n hn
  omega

theorem impChainLower (ps : Sequent) (F : Formula) (i : Nat) (h : ∀ p∈ps,p.lower i) (hF : F.lower i) :
    (impChain ps F).lower i := by
  induction ps with
  | nil=>exact hF
  | cons p ps ih=>exact ⟨(Formula.lower_neg _ _).mpr (h _ List.mem_cons_self),ih (fun q hq=>h _ (List.mem_cons_of_mem _ hq))⟩

theorem closeNLower (m : Nat) (F : Formula) (i : Nat) : (closeN m F).lower i ↔ F.lower i := by
  induction m with
  | zero=>rfl
  | succ m ih=>exact ih

theorem checkClauseLower (lt : Nat) (c : OracleClause) (u n : NTerm) (i : Nat)
    (h : c.result.lower i) : (c.check lt u n).lower i := by
  unfold OracleClause.check OracleClause.matrix
  rw [closeNLower]
  apply impChainLower _ _ _ _ h
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · obtain ⟨⟨k,z⟩,_,rfl⟩:=List.mem_map.mp hp; trivial
  · obtain ⟨⟨k,z⟩,_,rfl⟩:=List.mem_map.mp hp; trivial

theorem allChecksLower (lt eq : Nat) (cs : List OracleClause) (u n : NTerm) (i : Nat)
    (h : ∀ c∈cs,c.result.lower i) : (allChecks lt eq cs u n).lower i := by
  induction cs with
  | nil=>trivial
  | cons c cs ih=>
    exact ⟨checkClauseLower _ _ _ _ _ (h c List.mem_cons_self),ih (fun c hc=>h c (List.mem_cons_of_mem _ hc))⟩

theorem oracleGoodLower (lt eq : Nat) (cs : List OracleClause) (i : Nat)
    (h : ∀ c∈cs,c.result.lower i) : (oracleGood lt eq cs).lower i :=
  ⟨by trivial,allChecksLower _ _ _ _ _ _ h⟩

noncomputable def allChecksIntro (lt eq : Nat) (cs : List OracleClause) (u n : NTerm) (Γ : Sequent)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (d : ∀ c∈cs,Derives B truth Γ (c.check lt u n)) : Derives B truth Γ (allChecks lt eq cs u n) := by
  induction cs with
  | nil=>exact theoremIn (.arithmetic eq [.num 0,.num 0] true (fun _=>(hEq _ _).mpr rfl))
  | cons c cs ih=>exact andIntro (d c List.mem_cons_self) (ih (fun a ha=>d a (List.mem_cons_of_mem _ ha)))

noncomputable def allChecksElim (lt eq : Nat) (cs : List OracleClause) (u n : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ (allChecks lt eq cs u n)) (c : OracleClause) (hc : c∈cs) :
    Derives B truth Γ (c.check lt u n) := by
  classical
  induction cs with
  | nil=>exact False.elim (List.not_mem_nil hc)
  | cons a cs ih=>
    by_cases he:c=a
    · subst c; exact andLeft d
    · exact ih (andRight d) ((List.mem_cons.mp hc).resolve_left he)

theorem oracleGoodBodyAt (lt eq : Nat) (cs : List OracleClause) (u n : NTerm) :
    (imp (graphAtom lengthPR [u.rename Nat.succ] (.var 0))
      (allChecks lt eq cs (u.rename Nat.succ) (.var 0))).at n=
      imp (graphAtom lengthPR [u] n) (allChecks lt eq cs u n) := by
  simp only [Formula.at,Formula.subst,imp,Formula.neg_subst,graphSubst,List.map_cons,List.map_nil,
    allChecksSubst,shiftCancel]
  rfl

noncomputable def oracleGoodClauseElim (lt eq : Nat) (cs : List OracleClause) (u n : NTerm) (Γ : Sequent)
    (d : Derives B truth Γ ((oracleGood lt eq cs).at u))
    (len : Derives B truth Γ (graphAtom lengthPR [u] n)) (c : OracleClause) (hc : c∈cs) :
    Derives B truth Γ (c.check lt u n) := by
  rw [oracleGoodAt] at d
  have dd:=allElim n d
  rw [oracleGoodBodyAt] at dd
  exact allChecksElim lt eq cs u n Γ (impElim dd len) c hc

/-- The local table clauses transfer from finite prefix checks to the
canonical arithmetic cells, using the already verified simultaneous
late-stage readback. -/
noncomputable def oracleCanonicalClause (parity : PRSource.GraphParity truth) (i j lt eq : Nat)
    (cs : List OracleClause) (c : OracleClause) (hc : c∈cs)
    (hB : B.operator i=relationOperator i (oracleTableRel (oracleGood lt eq cs))) (hi : i<B.operators.length)
    (hN : B.operator j=accessibilityOperatorAt j lt) (hj : j<B.operators.length)
    (hLt : ∀ x y,truth lt [x,y]=true ↔ x<y) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (r : NTerm) (τ : Nat→NTerm) :
    Derives B truth (.row i r false::graphAtom lengthPR [r] (.num 1)::
      cellRoster i lt (oracleTableRel (oracleGood lt eq cs)) r (c.cells.subst τ)) (c.result.subst τ) := by
  let Good:=oracleGood lt eq cs
  apply canonicalClauseReadback parity i j lt eq Good (oracleGoodScope _ _ _) hB hi hN hj hLt hEq r
  intro σ u n
  have ec : (c.cells.subst τ).subst σ=c.cells.subst (fun i=>(τ i).subst σ) := by
    unfold CellTerms.subst
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    rcases x with ⟨k,z⟩
    simp only [Function.comp_def,NTerm.subst_comp]
  rw [ec,Formula.subst_comp]
  let S:=c.cells.subst (fun i=>(τ i).subst σ)
  let Γ:=clauseRoster lt Good u n S
  change Derives B truth Γ (c.result.subst (fun i=>(τ i).subst σ))
  have hG : Derives B truth Γ (Good.at u) := hyp (List.mem_append.mpr (Or.inl List.mem_cons_self))
  have hLen : Derives B truth Γ (graphAtom lengthPR [u] n) :=
    hyp (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ List.mem_cons_self)))
  apply checkClauseElim lt c u n _ Γ (oracleGoodClauseElim _ _ _ _ _ Γ hG hLen c hc)
  intro f hf
  apply hyp
  rcases List.mem_append.mp hf with h|h
  · exact List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))
  · exact List.mem_append.mpr (Or.inr h)

#print axioms oracleCanonicalClause
#print axioms oracleGoodLower
end ParameterFreeReaders.Buchholz.ID.ND

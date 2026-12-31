import ParameterFreeReadersCoding.EnvEvalEquivalence
import ParameterFreeReaders.BuchholzIDSourceRowReplace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody graphRename graphAt graphFunctional NTerm.shiftAt)
open Candidates (envConsPR useSequent)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken theoremIn andIntro andLeft andRight orLeft orRight orElim existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- The external oracle template's parameter indices, not its argument
slot, are lifted under the new numerical binder. -/
theorem replaceRenameEnv (F W : Formula) (j : Nat) :
    (F.replace j W).rename Nat.succ=(F.rename Nat.succ).replace j W.shiftParams := by
  have h : W.subst (subLift (NTerm.var ∘ Nat.succ))=W.shiftParams := by
    unfold Formula.shiftParams
    rw [Formula.rename_as_subst]
    congr 1
    funext i; cases i <;> rfl
  rw [Formula.rename_as_subst,Formula.replaceSubst,h,←Formula.rename_as_subst]

theorem replaceAtEnv (A F : Formula) (j : Nat) (t : NTerm) :
    (A.replace j F.shiftParams).at t=(A.at t).replace j F := Formula.replaceAtGeneral A F j t

theorem replaceNegEnv (A F : Formula) (j : Nat) : A.neg.replace j F=(A.replace j F).neg := Formula.replaceNeg A F j

private theorem substArgZero (v : NTerm) : (NTerm.var 0).subst (argSub v)=v := rfl

/-- Transport of the *external formula*, not just the original row
atom. The source equality proof works through arbitrary NNF structure
and the parameter template remains fixed. -/
def envLiteralTransportReplace (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (l : EnvLiteral) (b : Bool)
    (j : Nat) (W : Formula) (pre post : List NTerm) (v w : NTerm) {Γ : Sequent}
    (d : Derives B truth Γ ((l.form b (pre++[v]++post)).replace j W))
    (deq : Derives B truth Γ (.arith eq [v,w] true)) :
    Derives B truth Γ ((l.form b (pre++[w]++post)).replace j W) := by
  let A:=(l.form b (pre.map (NTerm.rename Nat.succ)++[.var 0]++post.map (NTerm.rename Nat.succ))).replace j W.shiftParams
  have hAt (z : NTerm) : A.at z=(l.form b (pre++[z]++post)).replace j W := by
    unfold A
    rw [replaceAtEnv,Formula.at,l.formSubst]
    congr 2
    simp only [List.map_append,List.map_map,List.map_cons,List.map_nil,Function.comp_def,NTerm.shiftAt,substArgZero]
    simp
  have tr:=StandardProof.equalityTransport (B:=B) eq hEq A v w
  rw [hAt,hAt] at tr
  apply useSequent [(l.form b (pre++[v]++post)).replace j W,.arith eq [v,w] true]
  · exact tr.weaken (by simp only [Sequent.Sub,List.map_cons,List.map_nil,Formula.neg,List.mem_cons,List.not_mem_nil,or_false]; grind)
  · intro a ha
    by_cases he : a=(l.form b (pre++[v]++post)).replace j W
    · subst a; exact d
    · have h:= (List.mem_cons.mp ha).resolve_left he
      have h':=List.mem_singleton.mp h
      subst a; exact deq

private def lookupAfterHead {xs : List Nat} {e : NTerm} {σ : Nat→NTerm} {P : Formula}
    (i : Nat) (hi : i∈xs) : Derives B truth (P::envRoster xs e σ) (lookup e σ i) :=
  hyp (List.mem_cons_of_mem _ (lookupMem _ _ _ _ hi))

private def lookupAfterBinder {xs : List Nat} {e : NTerm} {σ : Nat→NTerm} {P H : Formula}
    (i : Nat) (hi : i∈xs) :
    Derives B truth (H::(P::envRoster xs e σ).map (Formula.rename Nat.succ))
      (lookup (e.rename Nat.succ) (fun j=>(σ j).rename Nat.succ) i) :=
  hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨lookup e σ i,
    List.mem_cons_of_mem _ (lookupMem _ _ _ _ hi),lookupRename e σ i Nat.succ⟩))

/-- Literal source equivalence for a fixed finite list of numerical
arguments. Each existential value is the actual PR-evaluated term;
backward transport uses literal graph functionality and ordinary
derived equality transport even for row predicates. -/
noncomputable def envBindOracleTrue (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (l : EnvLiteral) (j : Nat) (W : Formula)
    (ts : List NTerm) (e : NTerm) (acc : List NTerm) (σ : Nat→NTerm) :
    LookupEquiv B truth (ts.flatMap NTerm.free) e σ ((l.form true (acc++ts.map (NTerm.subst σ))).replace j W)
      ((envBind l true ts e acc).replace j W) := by
  induction ts generalizing e acc σ W with
  | nil=>simpa [envBind] using LookupEquiv.refl (B:=B) (truth:=truth) [] e σ ((l.form true acc).replace j W)
  | cons t ts ih=>
    let v:=t.subst σ
    let P:=(l.form true (acc++(t::ts).map (NTerm.subst σ))).replace j W
    let Y:=(envBind l true (t::ts) e acc).replace j W
    let Γ:=P::envRoster ((t::ts).flatMap NTerm.free) e σ
    let Δ:=Y::envRoster ((t::ts).flatMap NTerm.free) e σ
    refine ⟨?_,?_⟩
    · have hv : Derives B truth Γ (graphAtom (envTermPR t) [e] v) :=
        envTermFrom parity t e σ (fun i hi=>lookupAfterHead i (List.mem_append.mpr (Or.inl hi)))
      have hp : Derives B truth Γ ((l.form true ((acc++[v])++ts.map (NTerm.subst σ))).replace j W) := by
        simpa only [P,v,List.map_cons,List.append_assoc,List.singleton_append] using (hyp (B:=B) (truth:=truth) (Γ:=Γ) List.mem_cons_self : Derives B truth Γ P)
      have hr : Derives B truth Γ ((envBind l true ts e (acc++[v])).replace j W) :=
        (ih W e (acc++[v]) σ).applyForward hp (fun i hi=>lookupAfterHead i (List.mem_append.mpr (Or.inr hi)))
      change Derives B truth Γ (.ex (.conj (graphBody (envTermPR t) [e]) ((envBind l true ts (e.rename Nat.succ) (acc.map (NTerm.rename Nat.succ)++[.var 0])).replace j W.shiftParams)))
      apply existsIntro v
      change Derives B truth Γ (.conj ((graphBody (envTermPR t) [e]).at v)
        (((envBind l true ts (e.rename Nat.succ) (acc.map (NTerm.rename Nat.succ)++[.var 0])).replace j W.shiftParams).at v))
      rw [graphAt,replaceAtEnv,envBindAt]
      exact andIntro hv hr
    · let e':=e.rename Nat.succ
      let σ' := fun i=>(σ i).rename Nat.succ
      let a':=acc.map (NTerm.rename Nat.succ)
      let H:=Formula.conj (graphBody (envTermPR t) [e]) ((envBind l true ts e' (a'++[.var 0])).replace j W.shiftParams)
      have hy : Derives B truth Δ (.ex H):=hyp (by change Formula.ex H∈Δ; exact List.mem_cons_self)
      apply existsElim hy
      let Ξ:=H::Δ.map (Formula.rename Nat.succ)
      change Derives B truth Ξ (P.rename Nat.succ)
      have hh : Derives B truth Ξ H:=hyp List.mem_cons_self
      have hg : Derives B truth Ξ (graphAtom (envTermPR t) [e'] (.var 0)):=andLeft hh
      have hr : Derives B truth Ξ ((envBind l true ts e' (a'++[.var 0])).replace j W.shiftParams):=andRight hh
      have hl (i : Nat) (hi : i∈(t::ts).flatMap NTerm.free) : Derives B truth Ξ (lookup e' σ' i) :=
        lookupAfterBinder i hi
      have hsrc : Derives B truth Ξ ((l.form true ((a'++[.var 0])++ts.map (NTerm.subst σ'))).replace j W.shiftParams) :=
        (ih W.shiftParams e' (a'++[.var 0]) σ').applyBackward hr (fun i hi=>hl i (List.mem_append.mpr (Or.inr hi)))
      let w:=t.subst σ'
      have hk : Derives B truth Ξ (graphAtom (envTermPR t) [e'] w) :=
        envTermFrom parity t e' σ' (fun i hi=>hl i (List.mem_append.mpr (Or.inl hi)))
      have heq : Derives B truth Ξ (.arith eq [.var 0,w] true) := by
        apply useSequent [graphAtom (envTermPR t) [e'] (.var 0),graphAtom (envTermPR t) [e'] w]
          (graphFunctional parity eq hEq (envTermPR t) [e'] rfl (.var 0) w)
        intro q hq
        by_cases h : q=graphAtom (envTermPR t) [e'] (.var 0)
        · subst q; exact hg
        · have he := List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left h)
          subst q; exact hk
      have out:=envLiteralTransportReplace eq hEq l true j W.shiftParams a' (ts.map (NTerm.subst σ')) (.var 0) w hsrc heq
      unfold P
      rw [replaceRenameEnv,l.formRename]
      simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def,NTerm.subst_rename]
      simpa only [List.append_assoc,List.singleton_append] using out

noncomputable def envBindOracleEquiv (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (l : EnvLiteral) (b : Bool) (j : Nat) (W : Formula)
    (ts : List NTerm) (e : NTerm) (acc : List NTerm) (σ : Nat→NTerm) :
    LookupEquiv B truth (ts.flatMap NTerm.free) e σ ((l.form b (acc++ts.map (NTerm.subst σ))).replace j W)
      ((envBind l b ts e acc).replace j W) := by
  cases b with
  | true=>exact envBindOracleTrue parity eq hEq l j W ts e acc σ
  | false=>simpa only [←replaceNegEnv,l.formNeg,envBindNeg,Bool.not_true] using (envBindOracleTrue (B:=B) parity eq hEq l j W ts e acc σ).neg

#print axioms envLiteralTransportReplace
#print axioms envBindOracleTrue
#print axioms envBindOracleEquiv
end ParameterFreeReaders.Buchholz.ID.ND

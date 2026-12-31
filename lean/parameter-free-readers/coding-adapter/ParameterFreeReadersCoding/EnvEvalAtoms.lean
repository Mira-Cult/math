import ParameterFreeReadersCoding.EnvEvalProofBase
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 400000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody graphRename graphAt graphFunctional)
open Candidates (envConsPR useSequent)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken theoremIn andIntro andLeft andRight orLeft orRight orElim existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem EnvLiteral.formRename (l : EnvLiteral) (b : Bool) (args : List NTerm) (r : Nat→Nat) :
    (l.form b args).rename r=l.form b (args.map (NTerm.rename r)) := by
  rw [Formula.rename_as_subst,l.formSubst]
  exact congrArg (l.form b) (List.map_congr_left (fun t _=> (NTerm.rename_as_subst t r).symm))

theorem lookupRename (e : NTerm) (σ : Nat→NTerm) (i : Nat) (r : Nat→Nat) :
    (lookup e σ i).rename r=lookup (e.rename r) (fun j=>(σ j).rename r) i := rfl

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
noncomputable def envBindTrue (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (l : EnvLiteral)
    (ts : List NTerm) (e : NTerm) (acc : List NTerm) (σ : Nat→NTerm) :
    LookupEquiv B truth (ts.flatMap NTerm.free) e σ (l.form true (acc++ts.map (NTerm.subst σ)))
      (envBind l true ts e acc) := by
  induction ts generalizing e acc σ with
  | nil=>simpa [envBind] using LookupEquiv.refl (B:=B) (truth:=truth) [] e σ (l.form true acc)
  | cons t ts ih=>
    let v:=t.subst σ
    let P:=l.form true (acc++(t::ts).map (NTerm.subst σ))
    let Y:=envBind l true (t::ts) e acc
    let Γ:=P::envRoster ((t::ts).flatMap NTerm.free) e σ
    let Δ:=Y::envRoster ((t::ts).flatMap NTerm.free) e σ
    refine ⟨?_,?_⟩
    · have hv : Derives B truth Γ (graphAtom (envTermPR t) [e] v) :=
        envTermFrom parity t e σ (fun i hi=>lookupAfterHead i (List.mem_append.mpr (Or.inl hi)))
      have hp : Derives B truth Γ (l.form true ((acc++[v])++ts.map (NTerm.subst σ))) := by
        simpa only [P,v,List.map_cons,List.append_assoc,List.singleton_append] using (hyp (B:=B) (truth:=truth) (Γ:=Γ) List.mem_cons_self : Derives B truth Γ P)
      have hr : Derives B truth Γ (envBind l true ts e (acc++[v])) :=
        (ih e (acc++[v]) σ).applyForward hp (fun i hi=>lookupAfterHead i (List.mem_append.mpr (Or.inr hi)))
      change Derives B truth Γ (.ex (.conj (graphBody (envTermPR t) [e]) (envBind l true ts (e.rename Nat.succ) (acc.map (NTerm.rename Nat.succ)++[.var 0]))))
      apply existsIntro v
      change Derives B truth Γ (.conj ((graphBody (envTermPR t) [e]).at v)
        ((envBind l true ts (e.rename Nat.succ) (acc.map (NTerm.rename Nat.succ)++[.var 0])).at v))
      rw [graphAt,envBindAt]
      exact andIntro hv hr
    · let e':=e.rename Nat.succ
      let σ' := fun i=>(σ i).rename Nat.succ
      let a':=acc.map (NTerm.rename Nat.succ)
      let H:=Formula.conj (graphBody (envTermPR t) [e]) (envBind l true ts e' (a'++[.var 0]))
      have hy : Derives B truth Δ (.ex H):=hyp (by change Formula.ex H∈Δ; exact List.mem_cons_self)
      apply existsElim hy
      let Ξ:=H::Δ.map (Formula.rename Nat.succ)
      change Derives B truth Ξ (P.rename Nat.succ)
      have hh : Derives B truth Ξ H:=hyp List.mem_cons_self
      have hg : Derives B truth Ξ (graphAtom (envTermPR t) [e'] (.var 0)):=andLeft hh
      have hr : Derives B truth Ξ (envBind l true ts e' (a'++[.var 0])):=andRight hh
      have hl (i : Nat) (hi : i∈(t::ts).flatMap NTerm.free) : Derives B truth Ξ (lookup e' σ' i) :=
        lookupAfterBinder i hi
      have hsrc : Derives B truth Ξ (l.form true ((a'++[.var 0])++ts.map (NTerm.subst σ'))) :=
        (ih e' (a'++[.var 0]) σ').applyBackward hr (fun i hi=>hl i (List.mem_append.mpr (Or.inr hi)))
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
      have out:=envLiteralTransport eq hEq l true a' (ts.map (NTerm.subst σ')) (.var 0) w hsrc heq
      unfold P
      rw [l.formRename]
      simp only [List.map_append,List.map_cons,List.map_map,Function.comp_def,NTerm.subst_rename]
      simpa only [List.append_assoc,List.singleton_append] using out

noncomputable def envBindEquiv (parity : PRSource.GraphParity truth) (eq : Nat)
    (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y) (l : EnvLiteral) (b : Bool)
    (ts : List NTerm) (e : NTerm) (acc : List NTerm) (σ : Nat→NTerm) :
    LookupEquiv B truth (ts.flatMap NTerm.free) e σ (l.form b (acc++ts.map (NTerm.subst σ)))
      (envBind l b ts e acc) := by
  cases b with
  | true=>exact envBindTrue parity eq hEq l ts e acc σ
  | false=>simpa only [l.formNeg,envBindNeg,Bool.not_true] using (envBindTrue (B:=B) parity eq hEq l ts e acc σ).neg

#print axioms envBindTrue
#print axioms envBindEquiv
end ParameterFreeReaders.Buchholz.ID.ND

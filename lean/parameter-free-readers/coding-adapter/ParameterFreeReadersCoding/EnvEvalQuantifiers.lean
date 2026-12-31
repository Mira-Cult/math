import ParameterFreeReadersCoding.EnvEvalAtoms
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody graphAt NTerm.shiftAt)
open Candidates (envConsPR useSequent withGraph)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp andIntro andLeft andRight existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Inner existential of the translated quantified formula: a fresh
packed environment extending e by the actual numerical witness n. -/
def envQuantInner (F : Formula) (e n : NTerm) : Formula :=
  .ex (.conj (graphBody envConsPR [n,e]) (envEval F (.var 0)))

theorem envQuantInnerSubst (F : Formula) (e n : NTerm) (σ : Nat→NTerm) :
    (envQuantInner F e n).subst σ=envQuantInner F (e.subst σ) (n.subst σ) := by
  have hz : (NTerm.var 0).subst (subLift σ)=.var 0 := rfl
  simp only [envQuantInner,Formula.subst,graphBody,graphAtomSubstEnv,List.map_cons,List.map_nil,renameShiftSub,hz,envEvalSubst]

theorem envQuantInnerRename (F : Formula) (e n : NTerm) (r : Nat→Nat) :
    (envQuantInner F e n).rename r=envQuantInner F (e.rename r) (n.rename r) := by
  rw [Formula.rename_as_subst,envQuantInnerSubst,NTerm.rename_as_subst,NTerm.rename_as_subst]

theorem envQuantInnerAt (F : Formula) (e v : NTerm) :
    (envQuantInner F (e.rename Nat.succ) (.var 0)).at v=envQuantInner F e v := by
  rw [Formula.at,envQuantInnerSubst,NTerm.shiftAt]
  rfl

theorem envQuantValueAt (F : Formula) (e n v : NTerm) :
    (Formula.conj (graphBody envConsPR [n,e]) (envEval F (.var 0))).at v=
      .conj (graphAtom envConsPR [n,e] v) (envEval F v) := by
  have hz : (NTerm.var 0).subst (argSub v)=v := rfl
  change Formula.conj ((graphBody envConsPR [n,e]).at v) ((envEval F (.var 0)).subst (argSub v))=_
  rw [graphAt,envEvalSubst,hz]

/-- The old actual assignment, lifted twice because the translated
quantifier binds a number and then its packed extended environment. -/
def twiceAssign (σ : Nat→NTerm) : Nat→NTerm := fun i=>((σ i).rename Nat.succ).rename Nat.succ

def prependAssign (n : NTerm) (σ : Nat→NTerm) : Nat→NTerm
  | 0=>n
  | i+1=>σ i

theorem sourceBodyRename (F : Formula) (σ : Nat→NTerm) :
    (F.subst (subLift σ)).rename Nat.succ=F.subst (prependAssign (.var 1) (twiceAssign σ)) := by
  rw [Formula.subst_rename]
  congr 1
  funext i; cases i <;> rfl

theorem sourceBodyDoubleAt (F : Formula) (σ : Nat→NTerm) :
    (((F.subst (subLift σ)).rename (renLift Nat.succ)).rename (renLift Nat.succ)).at (.var 1)=
      F.subst (prependAssign (.var 1) (twiceAssign σ)) := by
  unfold Formula.at
  simp only [Formula.subst_rename,Formula.subst_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>simp only [subLift,prependAssign,twiceAssign]; cases σ i <;> rfl

private theorem lookupUnderTwo {xs : List Nat} {e : NTerm} {σ : Nat→NTerm} {P H K : Formula}
    (i : Nat) (hi : i∈xs) :
    lookup ((e.rename Nat.succ).rename Nat.succ) (twiceAssign σ) i∈
      K::(H::(P::envRoster xs e σ).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ) := by
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  refine ⟨lookup (e.rename Nat.succ) (fun j=>(σ j).rename Nat.succ) i,?_,rfl⟩
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  exact ⟨lookup e σ i,List.mem_cons_of_mem _ (lookupMem _ _ _ _ hi),rfl⟩

/-- Actual lookup proof in a cons-extended environment, following
exactly the original free-variable indices through the binder. -/
def consLookupProof (parity : PRSource.GraphParity truth) (xs : List Nat) (e e' n : NTerm) (σ : Nat→NTerm)
    {Γ : Sequent} (hG : Derives B truth Γ (graphAtom envConsPR [n,e] e'))
    (hOld : ∀ i∈bindFree xs,Derives B truth Γ (lookup e σ i)) (i : Nat) (hi : i∈xs) :
    Derives B truth Γ (lookup e' (prependAssign n σ) i) := by
  cases i with
  | zero=>
    apply useSequent [graphAtom envConsPR [n,e] e'] (envLookupZero parity n e e')
    intro q hq; have he:=List.mem_singleton.mp hq; subst q; exact hG
  | succ i=>
    apply useSequent [graphAtom envConsPR [n,e] e',lookup e σ i] (envLookupSucc parity i n e e' (σ i))
    intro q hq
    by_cases he : q=graphAtom envConsPR [n,e] e'
    · subst q; exact hG
    · have he' := List.mem_singleton.mp ((List.mem_cons.mp hq).resolve_left he)
      subst q; exact hOld i (mem_bindFree.mpr hi)

/-- Literal source equivalence for the translated existential. Forward
uses graph totality to extend the environment at the actual witness;
backward extracts that same witness and the literal source body. -/
def envExEquiv (parity : PRSource.GraphParity truth) (F : Formula)
    (ih : ∀ e σ,LookupEquiv B truth F.free e σ (F.subst σ) (envEval F e))
    (e : NTerm) (σ : Nat→NTerm) :
    LookupEquiv B truth (.ex F : Formula).free e σ ((Formula.ex F).subst σ) (envEval (.ex F) e) := by
  let xs:=bindFree F.free
  let P:=Formula.ex (F.subst (subLift σ))
  let Q:=envEval (.ex F) e
  let Γ:=P::envRoster xs e σ
  let Δ:=Q::envRoster xs e σ
  let e':=e.rename Nat.succ
  let e'':=e'.rename Nat.succ
  let τ:=prependAssign (.var 1) (twiceAssign σ)
  refine ⟨?_,?_⟩
  · change Derives B truth Γ Q
    have hp : Derives B truth Γ P:=hyp List.mem_cons_self
    apply existsElim hp
    let Γ':=F.subst (subLift σ)::Γ.map (Formula.rename Nat.succ)
    change Derives B truth Γ' (Q.rename Nat.succ)
    unfold Q
    rw [envEvalRename]
    change Derives B truth Γ' (.ex (envQuantInner F (e'.rename Nat.succ) (.var 0)))
    apply existsIntro (.var 0)
    rw [envQuantInnerAt]
    apply withGraph parity envConsPR [.var 0,e'] rfl
    let G:=graphBody envConsPR [.var 0,e']
    let Ξ:=G::Γ'.map (Formula.rename Nat.succ)
    change Derives B truth Ξ ((envQuantInner F e' (.var 0)).rename Nat.succ)
    rw [envQuantInnerRename]
    change Derives B truth Ξ (envQuantInner F e'' (.var 1))
    apply existsIntro (.var 0)
    rw [envQuantValueAt]
    have hG : Derives B truth Ξ (graphAtom envConsPR [.var 1,e''] (.var 0)) := hyp List.mem_cons_self
    have hOld (i : Nat) (hi : i∈xs) : Derives B truth Ξ (lookup e'' (twiceAssign σ) i) :=
      hyp (lookupUnderTwo i hi)
    have hBody : Derives B truth Ξ (F.subst τ) := by
      rw [←sourceBodyRename]
      exact hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩))
    have hNew:= (ih (.var 0) τ).applyForward hBody (consLookupProof parity F.free e'' (.var 0) (.var 1) (twiceAssign σ) hG hOld)
    exact andIntro hG hNew
  · change Derives B truth Δ P
    have hQ : Derives B truth Δ (.ex (envQuantInner F e' (.var 0))) := hyp List.mem_cons_self
    apply existsElim hQ
    let Δ':=envQuantInner F e' (.var 0)::Δ.map (Formula.rename Nat.succ)
    change Derives B truth Δ' (P.rename Nat.succ)
    let H:=Formula.conj (graphBody envConsPR [.var 0,e']) (envEval F (.var 0))
    have hInner : Derives B truth Δ' (.ex H):=hyp List.mem_cons_self
    apply existsElim hInner
    let Ξ:=H::Δ'.map (Formula.rename Nat.succ)
    change Derives B truth Ξ ((P.rename Nat.succ).rename Nat.succ)
    have hh : Derives B truth Ξ H:=hyp List.mem_cons_self
    have hG : Derives B truth Ξ (graphAtom envConsPR [.var 1,e''] (.var 0)):=andLeft hh
    have hF : Derives B truth Ξ (envEval F (.var 0)):=andRight hh
    have hOld (i : Nat) (hi : i∈xs) : Derives B truth Ξ (lookup e'' (twiceAssign σ) i) :=
      hyp (lookupUnderTwo i hi)
    have hs:= (ih (.var 0) τ).applyBackward hF (consLookupProof parity F.free e'' (.var 0) (.var 1) (twiceAssign σ) hG hOld)
    change Derives B truth Ξ (.ex (((F.subst (subLift σ)).rename (renLift Nat.succ)).rename (renLift Nat.succ)))
    apply existsIntro (.var 1)
    rw [sourceBodyDoubleAt]
    exact hs

#print axioms consLookupProof
#print axioms envExEquiv
end ParameterFreeReaders.Buchholz.ID.ND

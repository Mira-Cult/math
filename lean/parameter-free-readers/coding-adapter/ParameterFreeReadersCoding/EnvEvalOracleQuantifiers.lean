import ParameterFreeReadersCoding.EnvEvalOracleAtoms
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 500000
set_option maxRecDepth 512
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open PRSource (graphAtom graphBody)
open Candidates (envConsPR useSequent withGraph)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp andIntro andLeft andRight existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Interpret only the distinguished evaluated row by an actual fixed
external formula. The external numerical parameters of W remain in the
ambient scope, rather than being read from the packed environment. -/
def envEvalOracle (F : Formula) (j : Nat) (W : Formula) (e : NTerm) : Formula :=
  (envEval F e).replace j W

theorem envEvalOracleSubst (F : Formula) (j : Nat) (W : Formula) (e : NTerm) (σ : Nat→NTerm) :
    (envEvalOracle F j W e).subst σ=envEvalOracle F j (W.subst (subLift σ)) (e.subst σ) := by
  unfold envEvalOracle
  rw [Formula.replaceSubst,envEvalSubst]

private theorem lookupUnderTwoOracle {xs : List Nat} {e : NTerm} {σ : Nat→NTerm} {P H K : Formula}
    (i : Nat) (hi : i∈xs) :
    lookup ((e.rename Nat.succ).rename Nat.succ) (twiceAssign σ) i∈
      K::(H::(P::envRoster xs e σ).map (Formula.rename Nat.succ)).map (Formula.rename Nat.succ) := by
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  refine ⟨lookup (e.rename Nat.succ) (fun j=>(σ j).rename Nat.succ) i,?_,rfl⟩
  apply List.mem_cons_of_mem
  apply List.mem_map.mpr
  exact ⟨lookup e σ i,List.mem_cons_of_mem _ (lookupMem _ _ _ _ hi),rfl⟩

/-- Source existential equivalence with an arbitrary external oracle
formula. Exactly two numeric binders are traversed, and the external
oracle parameters are lifted twice; the oracle's argument slot stays
unchanged. -/
def envExOracleEquiv (parity : PRSource.GraphParity truth) (F : Formula) (j : Nat)
    (ih : ∀ e σ W,LookupEquiv B truth F.free e σ ((F.subst σ).replace j W) (envEvalOracle F j W e))
    (e : NTerm) (σ : Nat→NTerm) (W : Formula) :
    LookupEquiv B truth (.ex F : Formula).free e σ (((Formula.ex F).subst σ).replace j W) (envEvalOracle (.ex F) j W e) := by
  let xs:=bindFree F.free
  let P:=(Formula.ex (F.subst (subLift σ))).replace j W
  let Q:=envEvalOracle (.ex F) j W e
  let Γ:=P::envRoster xs e σ
  let Δ:=Q::envRoster xs e σ
  let e':=e.rename Nat.succ
  let e'':=e'.rename Nat.succ
  let τ:=prependAssign (.var 1) (twiceAssign σ)
  let W':=W.shiftParams
  let W'':=W'.shiftParams
  refine ⟨?_,?_⟩
  · change Derives B truth Γ Q
    have hp : Derives B truth Γ (.ex ((F.subst (subLift σ)).replace j W')):=hyp List.mem_cons_self
    apply existsElim hp
    let Γ':=(F.subst (subLift σ)).replace j W'::Γ.map (Formula.rename Nat.succ)
    change Derives B truth Γ' (Q.rename Nat.succ)
    unfold Q envEvalOracle
    rw [replaceRenameEnv,envEvalRename]
    change Derives B truth Γ' (.ex ((envQuantInner F (e'.rename Nat.succ) (.var 0)).replace j W''))
    apply existsIntro (.var 0)
    rw [replaceAtEnv,envQuantInnerAt]
    apply withGraph parity envConsPR [.var 0,e'] rfl
    let G:=graphBody envConsPR [.var 0,e']
    let Ξ:=G::Γ'.map (Formula.rename Nat.succ)
    change Derives B truth Ξ (((envQuantInner F e' (.var 0)).replace j W').rename Nat.succ)
    rw [replaceRenameEnv,envQuantInnerRename]
    change Derives B truth Ξ ((envQuantInner F e'' (.var 1)).replace j W'')
    change Derives B truth Ξ (.ex ((Formula.conj (graphBody envConsPR [.var 1,e'']) (envEval F (.var 0))).replace j W''.shiftParams))
    apply existsIntro (.var 0)
    rw [replaceAtEnv,envQuantValueAt]
    change Derives B truth Ξ (.conj (graphAtom envConsPR [.var 1,e''] (.var 0)) (envEvalOracle F j W'' (.var 0)))
    have hG : Derives B truth Ξ (graphAtom envConsPR [.var 1,e''] (.var 0)) := hyp List.mem_cons_self
    have hOld (i : Nat) (hi : i∈xs) : Derives B truth Ξ (lookup e'' (twiceAssign σ) i) := hyp (lookupUnderTwoOracle i hi)
    have hBody : Derives B truth Ξ ((F.subst τ).replace j W'') := by
      rw [←sourceBodyRename,←replaceRenameEnv]
      exact hyp (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩))
    have hNew:= (ih (.var 0) τ W'').applyForward hBody (consLookupProof parity F.free e'' (.var 0) (.var 1) (twiceAssign σ) hG hOld)
    exact andIntro hG hNew
  · change Derives B truth Δ P
    have hQ : Derives B truth Δ (.ex ((envQuantInner F e' (.var 0)).replace j W')) := hyp List.mem_cons_self
    apply existsElim hQ
    let Δ':=(envQuantInner F e' (.var 0)).replace j W'::Δ.map (Formula.rename Nat.succ)
    change Derives B truth Δ' (P.rename Nat.succ)
    let H:=Formula.conj (graphBody envConsPR [.var 0,e']) (envEvalOracle F j W'' (.var 0))
    have hInner : Derives B truth Δ' (.ex H):=hyp List.mem_cons_self
    apply existsElim hInner
    let Ξ:=H::Δ'.map (Formula.rename Nat.succ)
    change Derives B truth Ξ ((P.rename Nat.succ).rename Nat.succ)
    have hh : Derives B truth Ξ H:=hyp List.mem_cons_self
    have hG : Derives B truth Ξ (graphAtom envConsPR [.var 1,e''] (.var 0)):=andLeft hh
    have hF : Derives B truth Ξ (envEvalOracle F j W'' (.var 0)):=andRight hh
    have hOld (i : Nat) (hi : i∈xs) : Derives B truth Ξ (lookup e'' (twiceAssign σ) i) := hyp (lookupUnderTwoOracle i hi)
    have hs:= (ih (.var 0) τ W'').applyBackward hF (consLookupProof parity F.free e'' (.var 0) (.var 1) (twiceAssign σ) hG hOld)
    unfold P
    rw [replaceRenameEnv,replaceRenameEnv]
    change Derives B truth Ξ (.ex ((((F.subst (subLift σ)).rename (renLift Nat.succ)).rename (renLift Nat.succ)).replace j W''.shiftParams))
    apply existsIntro (.var 1)
    rw [replaceAtEnv,sourceBodyDoubleAt]
    exact hs

#print axioms envEvalOracleSubst
#print axioms envExOracleEquiv
end ParameterFreeReaders.Buchholz.ID.ND

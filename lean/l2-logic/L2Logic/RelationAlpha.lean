import L2Logic.RelationScope
import L2Logic.PRGraphTransport
import L2Logic.PRGraphCongruence

/-! Literal object-language substitution and alpha-equivalence for the
arithmetized relation compiler. This handles the bound names generated
by set-membership and quantified relation nodes. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context

private theorem renameUpdateBound {n : Nat} (ts : Fin n→Term) (e : Nat→Term) (v : Term) (i : Fin n) :
    renameTerm (updateEnv e (bound ts .zero) v) (ts i)=renameTerm e (ts i) := by
  apply renameTermCongr
  intro x hx
  have h := boundArg ts .zero i x hx
  simp [updateEnv,Nat.ne_of_lt h]

theorem compileAlphaRel {m : Nat} (r : Relation m) (ts us : Fin m→Term)
    (e e' : Nat→Term) (n : Nat) (h : ∀ i,renameTerm e (ts i)=renameTerm e' (us i)) :
    alphaEnv e (r.compile ts) n=alphaEnv e' (r.compile us) n := by
  induction r generalizing n e e' with
  | check p =>
    exact compileAlpha p ts us (.num 1) (.num 1) e e' n h (by rfl)
  | mem X p =>
    let z:=bound ts .zero
    let w:=bound us .zero
    let E:=updateEnv e z (.var n)
    let F:=updateEnv e' w (.var n)
    have eqs (i : Fin _) : renameTerm E (ts i)=renameTerm F (us i) := by
      rw [renameUpdateBound,renameUpdateBound]
      exact h i
    have out : renameTerm E (.var z)=renameTerm F (.var w):=by simp [E,F,renameTerm,updateEnv]
    have d:=compileAlpha p ts us (.var z) (.var w) E F (n+1) eqs out
    simp only [compile,L2.Form.ex0,L2.Form.and,alphaEnv]
    change _ = _
    rw [show updateEnv e (bound ts .zero) (.var n)=E from rfl,
      show updateEnv e' (bound us .zero) (.var n)=F from rfl,d,out]
  | imp p q ih jh=>simp [compile,alphaEnv,ih ts us e e' n h,jh ts us e e' n h]
  | neg p ih=>simp [compile,alphaEnv,ih ts us e e' n h]
  | all p ih =>
    let z:=bound ts .zero
    let w:=bound us .zero
    have eqs (i : Fin (_+1)) : renameTerm (updateEnv e z (.var n)) (Fin.cases (.var z) ts i)=
        renameTerm (updateEnv e' w (.var n)) (Fin.cases (.var w) us i) := by
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [renameTerm,updateEnv]
      · simp only [Fin.cases_succ,z,w]
        rw [renameUpdateBound,renameUpdateBound]
        exact h j
    simp only [compile,alphaEnv]
    exact congrArg (L2.Form.all0 n) (ih _ _ _ _ (n+1) eqs)

theorem compileSubstNorm {m : Nat} (r : Relation m) (ts : Fin m→Term) (x : Nat) (a : Term) (n : Nat)
    (xn : x<n) (hp : NamesBelow (r.compile ts) n)
    (hq : NamesBelow (r.compile (fun i=>(ts i).subst x a)) n) :
    (alphaNormalize (r.compile ts) n).subst0 x a=alphaNormalize (r.compile (fun i=>(ts i).subst x a)) n := by
  rw [← alphaEnvIdentity _ _ hp,← alphaEnvIdentity _ _ hq,← alphaEnvSubst Term.var _ _ _ _ xn]
  apply compileAlphaRel
  intro i
  rw [renameTermSubst,renameTermId,renameTermId]

theorem compileSubstDerives {m : Nat} (r : Relation m) (ts : Fin m→Term) (x : Nat) (a : Term)
    (safe : SafeSubst0 x a (r.compile ts)) {T : L2.Form→Prop} {Γ : List L2.Form} :
    D T Γ ((r.compile ts).subst0 x a) ↔ D T Γ (r.compile (fun i=>(ts i).subst x a)) := by
  let P:=r.compile ts
  let Q:=r.compile (fun i=>(ts i).subst x a)
  let R:=P.subst0 x a
  let used:=x::(a.vars++P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q++R.freeNumVars++boundNums R)
  let n:=freshVar used
  have low (v : Nat) (h : v∈used) : v<n:=by unfold n freshVar; have :=le_maxVar h; omega
  have xn : x<n:=low x (by simp [used])
  have an : ∀ v∈a.vars,v<n:=fun v hv=>low v (by simp [used,hv])
  have hp : NamesBelow P n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hq : NamesBelow Q n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq : alphaNormalize (P.subst0 x a) n=alphaNormalize Q n := by
    rw [alphaCommute P n x a xn an hp safe]
    exact compileSubstNorm r ts x a n xn hp hq
  have hsub : NamesBelow R n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  exact ⟨alphaTransport hsub hq eq,alphaTransport hq hsub eq.symm⟩

#print axioms compileAlphaRel
#print axioms compileSubstDerives
end L2Logic.Arithmetized.Relation

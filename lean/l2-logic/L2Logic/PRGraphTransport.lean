import L2Logic.PRAlphaRecursion

/-! The exact existing PR graph compiler, not a replacement formula
generator, respects capture-safe argument/output substitutions up to
literal object derivability. The proof accounts for all bound-variable
allocations made by the compiler. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem compileAlpha {m : Nat} (p : PR m) : GraphAlpha (compile p) := by
  induction p with
  | zero =>
    intro ts ts' out out' e e' n hi ho
    simp [compile,ofPA,alphaEnv,renameTerm,ho]
  | succ =>
    intro ts ts' out out' e e' n hi ho
    simp [compile,ofPA,alphaEnv,renameTerm,hi,ho]
  | proj i =>
    intro ts ts' out out' e e' n hi ho
    simp [compile,ofPA,alphaEnv,hi,ho]
  | comp f args ih jh => exact alphaComp ih jh
  | recN b s ih jh => exact alphaRec ih jh

def graph {m : Nat} (p : PR m) (ts : Fin m→Term) (out : Term) : L2.Form :=
  ofPA (compile p ts out)

theorem graphSubstNorm {m : Nat} (p : PR m) (ts : Fin m→Term) (out : Term)
    (x : Nat) (t : Term) (n : Nat) (xn : x<n) (tn : ∀ v∈t.vars,v<n)
    (hp : NamesBelow (graph p ts out) n)
    (hq : NamesBelow (graph p (fun i=>(ts i).subst x t) (out.subst x t)) n)
    (safe : SafeSubst0 x t (graph p ts out)) :
    alphaNormalize ((graph p ts out).subst0 x t) n=
      alphaNormalize (graph p (fun i=>(ts i).subst x t) (out.subst x t)) n := by
  rw [alphaCommute _ _ _ _ xn tn hp safe]
  rw [← alphaEnvIdentity _ _ hp,← alphaEnvIdentity _ _ hq]
  rw [← alphaEnvSubst Term.var _ _ _ _ xn]
  apply compileAlpha
  · intro i
    rw [renameTermSubst,renameTermId,renameTermId]
  · rw [renameTermSubst,renameTermId,renameTermId]

theorem graphSubstDerives {m : Nat} (p : PR m) (ts : Fin m→Term) (out : Term)
    (x : Nat) (t : Term) (safe : SafeSubst0 x t (graph p ts out)) :
    D T Γ ((graph p ts out).subst0 x t) ↔
      D T Γ (graph p (fun i=>(ts i).subst x t) (out.subst x t)) := by
  let P:=graph p ts out
  let Q:=graph p (fun i=>(ts i).subst x t) (out.subst x t)
  let R:=P.subst0 x t
  let used:=x::(t.vars++P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q++R.freeNumVars++boundNums R)
  let n:=freshVar used
  have f (v : Nat) (h : v∈used) : v<n := by
    unfold n freshVar
    have :=le_maxVar h
    omega
  have xn : x<n:=f x (by simp [used])
  have tn : ∀ v∈t.vars,v<n:=fun v h=>f v (by simp [used,h])
  have hp : NamesBelow P n:=by
    intro v h
    apply f
    rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hq : NamesBelow Q n:=by
    intro v h
    apply f
    rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hr : NamesBelow R n:=by
    intro v h
    apply f
    rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq := graphSubstNorm p ts out x t n xn tn hp hq safe
  exact ⟨alphaTransport hr hq eq,alphaTransport hq hr eq.symm⟩

#print axioms compileAlpha
#print axioms graphSubstDerives
end L2Logic.ACA0.Context

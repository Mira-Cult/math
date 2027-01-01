import L2Logic.RelationAlpha

/-! First-order relation macros with literal term arguments to graph
atoms. Predicate application remains an atom rather than being hidden
inside a recompiled PR composition. This is the syntax needed to
instantiate a fixed schematic ordinal-jump proof coherently. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace L2Logic.PredicateMacro
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context

inductive Arg (n : Nat) where
  | var : Fin n→Arg n
  | zero : Arg n
  | succ : Arg n→Arg n

def Arg.term {n : Nat} (a : Arg n) (ts : Fin n→Term) : Term :=
  match a with
  | .var i=>ts i
  | .zero=>.zero
  | .succ b=>.succ (b.term ts)

theorem Arg.rename {n : Nat} (a : Arg n) (ts us : Fin n→Term) (e e' : Nat→Term)
    (h : ∀i,renameTerm e (ts i)=renameTerm e' (us i)) :
    renameTerm e (a.term ts)=renameTerm e' (a.term us) := by
  induction a with
  | var i=>exact h i
  | zero=>rfl
  | succ a ih=>simp only [Arg.term,renameTerm,ih]

inductive Macro : Nat→Type where
  | check {n k : Nat} (p : PR k) (args : Fin k→Arg n) : Macro n
  | mem {n : Nat} (a : Arg n) : Macro n
  | imp {n : Nat} : Macro n→Macro n→Macro n
  | neg {n : Nat} : Macro n→Macro n
  | all {n : Nat} : Macro (n+1)→Macro n

def compile : {n : Nat}→Macro n→(Fin n→Term)→L2Logic.L2.Form
  | _,.check p args,ts=>graph p (fun i=>(args i).term ts) (.num 1)
  | _,.mem a,ts=>.mem (a.term ts) 0
  | _,.imp p q,ts=>.imp (compile p ts) (compile q ts)
  | _,.neg p,ts=>.neg (compile p ts)
  | _,.all p,ts=>.all0 (bound ts .zero) (compile p (Fin.cases (.var (bound ts .zero)) ts))

private theorem renameBound {n : Nat} (ts : Fin n→Term) (e : Nat→Term) (v : Term) (i : Fin n) :
    renameTerm (updateEnv e (bound ts .zero) v) (ts i)=renameTerm e (ts i) := by
  apply renameTermCongr
  intro x hx
  have h := boundArg ts .zero i x hx
  simp [updateEnv,Nat.ne_of_lt h]

theorem compileAlphaMacro {m : Nat} (r : Macro m) (ts us : Fin m→Term)
    (e e' : Nat→Term) (n : Nat) (h : ∀ i,renameTerm e (ts i)=renameTerm e' (us i)) :
    alphaEnv e (compile r ts) n=alphaEnv e' (compile r us) n := by
  induction r generalizing n e e' with
  | check p args =>
    exact compileAlpha p _ _ (.num 1) (.num 1) e e' n (fun i=>(args i).rename _ _ _ _ h) rfl
  | mem a =>
    simp only [compile,alphaEnv]
    rw [a.rename ts us e e' h]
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
        rw [renameBound,renameBound];exact h j
    simp only [compile,alphaEnv]
    exact congrArg (L2Logic.L2.Form.all0 n) (ih _ _ _ _ (n+1) eqs)

theorem compileSubstNorm {m : Nat} (r : Macro m) (ts : Fin m→Term) (x : Nat) (a : Term) (n : Nat)
    (xn : x<n) (hp : NamesBelow (compile r ts) n)
    (hq : NamesBelow (compile r (fun i=>(ts i).subst x a)) n) :
    (alphaNormalize (compile r ts) n).subst0 x a=alphaNormalize (compile r (fun i=>(ts i).subst x a)) n := by
  rw [← alphaEnvIdentity _ _ hp,← alphaEnvIdentity _ _ hq,← alphaEnvSubst Term.var _ _ _ _ xn]
  apply compileAlphaMacro
  intro i
  rw [renameTermSubst,renameTermId,renameTermId]

theorem compileSubstDerives {m : Nat} (r : Macro m) (ts : Fin m→Term) (x : Nat) (a : Term)
    (safe : SafeSubst0 x a (compile r ts)) {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form} :
    D T Γ ((compile r ts).subst0 x a) ↔ D T Γ (compile r (fun i=>(ts i).subst x a)) := by
  let P:=compile r ts
  let Q:=compile r (fun i=>(ts i).subst x a)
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

#print axioms compileAlphaMacro
#print axioms compileSubstDerives
end L2Logic.PredicateMacro

import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacro
import L2Logic.PAReplay.PAGraphReplay
import L2Logic.RelationAlpha

/-! First-order graph-only source syntax. Every numerical atom is an
actual original PR representation graph on explicit source arguments and
an explicit output term, not a composed truth flag. Reuses the existing
argument syntax and original graph alpha/substitution proof. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
namespace L2Logic.DirectGraph
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.PredicateMacro (Arg)

inductive GraphMacro : Nat→Type where
  | graph {n k:Nat} (p:PR k) (args:Fin k→Arg n) (out:Arg n) : GraphMacro n
  | imp {n:Nat} : GraphMacro n→GraphMacro n→GraphMacro n
  | neg {n:Nat} : GraphMacro n→GraphMacro n
  | all {n:Nat} : GraphMacro (n+1)→GraphMacro n

def compile : {n:Nat}→GraphMacro n→(Fin n→Term)→L2.Form
  | _,.graph p args out,ts=>L2Logic.ACA0.Context.graph p (fun i=>(args i).term ts) (out.term ts)
  | _,.imp p q,ts=>.imp (compile p ts) (compile q ts)
  | _,.neg p,ts=>.neg (compile p ts)
  | _,.all p,ts=>.all0 (bound ts .zero) (compile p (Fin.cases (.var (bound ts .zero)) ts))

private theorem renameBound {n : Nat} (ts : Fin n→Term) (e : Nat→Term) (v : Term) (i : Fin n) :
    renameTerm (updateEnv e (bound ts .zero) v) (ts i)=renameTerm e (ts i) := by
  apply renameTermCongr
  intro x hx
  have h := boundArg ts .zero i x hx
  simp [updateEnv,Nat.ne_of_lt h]

theorem compileAlphaGraph {m : Nat} (r : GraphMacro m) (ts us : Fin m→Term)
    (e e' : Nat→Term) (n : Nat) (h : ∀ i,renameTerm e (ts i)=renameTerm e' (us i)) :
    alphaEnv e (compile r ts) n=alphaEnv e' (compile r us) n := by
  induction r generalizing n e e' with
  | graph p args out =>
    exact compileAlpha p _ _ _ _ e e' n (fun i=>(args i).rename _ _ _ _ h) (out.rename _ _ _ _ h)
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

theorem compileSubstNorm {m : Nat} (r : GraphMacro m) (ts : Fin m→Term) (x : Nat) (a : Term) (n : Nat)
    (xn : x<n) (hp : NamesBelow (compile r ts) n)
    (hq : NamesBelow (compile r (fun i=>(ts i).subst x a)) n) :
    (alphaNormalize (compile r ts) n).subst0 x a=alphaNormalize (compile r (fun i=>(ts i).subst x a)) n := by
  rw [← alphaEnvIdentity _ _ hp,← alphaEnvIdentity _ _ hq,← alphaEnvSubst Term.var _ _ _ _ xn]
  apply compileAlphaGraph
  intro i
  rw [renameTermSubst,renameTermId,renameTermId]

theorem compileSubstDerives {m : Nat} (r : GraphMacro m) (ts : Fin m→Term) (x : Nat) (a : Term)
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

variable {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form}
theorem allCompileElim {m : Nat} (r : GraphMacro (m+1)) (ts : Fin m→Term) (a : Term)
    (d : D T Γ (compile (.all r) ts)) :
    D T Γ (compile r (Fin.cases a ts)) := by
  let z:=bound ts .zero
  let args : Fin (m+1)→Term:=Fin.cases (.var z) ts
  let P:=compile r args
  let A:=compile r (Fin.cases a ts)
  let used:=z::(a.vars++P.freeNumVars++boundNums P++A.freeNumVars++boundNums A)
  let n:=freshVar used
  have low (v : Nat) (h : v∈used) : v<n:=by unfold n freshVar; have :=le_maxVar h; omega
  have zn : z<n:=low z (by simp [used])
  have an : ∀ v∈a.vars,v<n:=fun v hv=>low v (by simp [used,hv])
  have hp : NamesBelow P n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have ha : NamesBelow A n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq : (fun i=>(args i).subst z a)=Fin.cases a ts := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [args,Term.subst]
    · have hz : z∉(ts j).vars:=fun h=>Nat.lt_irrefl _ (boundArg ts .zero j z h)
      exact term_subst_of_not_mem _ _ _ hz
  have hp' : NamesBelow (compile r (fun i=>(args i).subst z a)) n := by rw [eq]; exact ha
  have eqA := compileSubstNorm r args z a n zn hp hp'
  rw [eq] at eqA
  obtain ⟨_,pToQ,_⟩:=alphaSpec (T:=T) P n hp
  obtain ⟨_,_,aFromQ⟩:=alphaSpec (T:=T) A n ha
  let Q:=alphaNormalize P n
  have q : D T Γ (.all0 z Q) := by
    have imp : L2Logic.ACA0.Derives T (.all0 z (.imp P Q)):=.gen0 z pToQ
    have dist : D T Γ (.imp (.all0 z (.imp P Q)) (.imp (.all0 z P) (.all0 z Q))) :=
      lift (.ax (.all0Dist z P Q))
    exact mp (mp dist (lift imp)) d
  have result:=all0Elim q a (alphaSafeBelow P n z a an)
  rw [eqA] at result
  exact mp (weaken aFromQ (by simp)) result



#print axioms allCompileElim
end L2Logic.DirectGraph

import L2Logic.AlphaEnvironment
import PALogic.PRScope

/-! Lexical environments for the original PR compiler's quantified
witness blocks. All actual graph syntax remains PALogic.PRRepresentation.compile. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.Spec.TraceEncoding PALogic.PAControls PALogic.PRRepresentation

def bindRange (env : Nat→Term) (lo n m : Nat) : Nat→Term :=
  fun v=>if lo≤v ∧ v<lo+m then .var (n+(v-lo)) else env v

def quantifyL2 (lo : Nat) : Nat→L2.Form→L2.Form
  | 0,p=>p
  | m+1,p=>.ex0 lo (quantifyL2 (lo+1) m p)

theorem bindRangeSucc (env : Nat→Term) (lo n m : Nat) :
    bindRange (updateEnv env lo (.var n)) (lo+1) (n+1) m=bindRange env lo n (m+1) := by
  funext v
  by_cases e : v=lo
  · subst v; simp [bindRange,updateEnv]; omega
  · by_cases h : lo+1≤v ∧ v<lo+1+m
    · have b : lo≤v ∧ v<lo+(m+1):=by omega
      simp [bindRange,h,b]
      omega
    · have b : ¬(lo≤v ∧ v<lo+(m+1)):=by omega
      simp [bindRange,updateEnv,h,b,e]

theorem alphaEnvQuantify (env : Nat→Term) (lo n m : Nat) (p : PALogic.Spec.PA.Form) :
    alphaEnv env (ofPA (quantify lo m p)) n=
      quantifyL2 n m (alphaEnv (bindRange env lo n m) (ofPA p) (n+m)) := by
  induction m generalizing lo n env with
  | zero =>
    have e : bindRange env lo n 0=env:=by funext v; simp [bindRange]; omega
    simp [quantify,quantifyL2,e]
  | succ m ih=>
    simp only [quantify,PALogic.Spec.PA.Form.ex,ofPA,alphaEnv,ih,quantifyL2,bindRangeSucc]
    have e : n+1+m=n+(m+1):=by omega
    rw [e]
    rfl

theorem bindRangeLower (env : Nat→Term) (lo n m : Nat) (t : Term) (h : ∀ v∈t.vars,v<lo) :
    renameTerm (bindRange env lo n m) t=renameTerm env t := by
  apply renameTermCongr
  intro v hv
  have h' : ¬lo≤v:=by have :=h v hv; omega
  simp [bindRange,h']

theorem bindRangeSlot (env : Nat→Term) (lo n m i : Nat) (h : i<m) :
    renameTerm (bindRange env lo n m) (.var (lo+i))=.var (n+i) := by
  have e : lo≤lo+i ∧ lo+i<lo+m:=by omega
  simp [renameTerm,bindRange,e]

theorem alphaEnvAnd (env : Nat→Term) (p q : PALogic.Spec.PA.Form) (n : Nat) :
    alphaEnv env (ofPA (.and p q)) n =
      .and (alphaEnv env (ofPA p) n) (alphaEnv env (ofPA q) n) := rfl

theorem alphaEnvConjOfFn {m : Nat} (e e' : Nat→Term) (n : Nat)
    (p q : Fin m→PALogic.Spec.PA.Form)
    (h : ∀ i,alphaEnv e (ofPA (p i)) n=alphaEnv e' (ofPA (q i)) n) :
    alphaEnv e (ofPA (conjList (List.ofFn p))) n=
      alphaEnv e' (ofPA (conjList (List.ofFn q))) n := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    cases m with
    | zero=>simpa [List.ofFn_succ,conjList] using h 0
    | succ m=>
      have hP : List.ofFn p=p 0::List.ofFn (fun i : Fin (m+1)=>p i.succ) := List.ofFn_succ
      have hQ : List.ofFn q=q 0::List.ofFn (fun i : Fin (m+1)=>q i.succ) := List.ofFn_succ
      rw [hP,hQ]
      have ep : List.ofFn (fun i : Fin (m+1)=>p i.succ)=
          p (Fin.succ 0)::List.ofFn (fun i : Fin m=>p i.succ.succ) := List.ofFn_succ
      have eq : List.ofFn (fun i : Fin (m+1)=>q i.succ)=
          q (Fin.succ 0)::List.ofFn (fun i : Fin m=>q i.succ.succ) := List.ofFn_succ
      have htail:=ih (fun i=>p i.succ) (fun i=>q i.succ) (fun i=>h i.succ)
      rw [ep,eq] at htail
      rw [ep,eq]
      -- Restore the two tails as whole conjunctions, and use the
      -- induction hypothesis before reducing their own head.
      change L2.Form.and (alphaEnv e (ofPA (p 0)) n)
          (alphaEnv e (ofPA (conjList (p (Fin.succ 0)::List.ofFn (fun i : Fin m=>p i.succ.succ)))) n)=
        L2.Form.and (alphaEnv e' (ofPA (q 0)) n)
          (alphaEnv e' (ofPA (conjList (q (Fin.succ 0)::List.ofFn (fun i : Fin m=>q i.succ.succ)))) n)
      rw [h 0,htail]

theorem updateTermFresh (env : Nat→Term) (x : Nat) (s t : Term) (h : x∉t.vars) :
    renameTerm (updateEnv env x s) t=renameTerm env t := by
  apply renameTermCongr
  intro v hv
  have e : v≠x:=fun h'=>h (h' ▸ hv)
  simp [updateEnv,e]

theorem betaAlphaAgreement (e e' : Nat→Term) (n : Nat)
    (b c i v b' c' i' v' : Term)
    (h : renameTerm e b=renameTerm e' b' ∧ renameTerm e c=renameTerm e' c' ∧
      renameTerm e i=renameTerm e' i' ∧ renameTerm e v=renameTerm e' v')
    (f : 11∉b.vars ∧ 11∉c.vars ∧ 11∉i.vars ∧ 11∉v.vars)
    (f' : 11∉b'.vars ∧ 11∉c'.vars ∧ 11∉i'.vars ∧ 11∉v'.vars) :
    alphaEnv e (ofPA (betaForm b c i v)) n=alphaEnv e' (ofPA (betaForm b' c' i' v')) n := by
  obtain ⟨hb,hc,hi,hv⟩:=h
  obtain ⟨fb,fc,fi,fv⟩:=f
  obtain ⟨fb',fc',fi',fv'⟩:=f'
  simp [betaForm,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.ex,
    ofPA,alphaEnv,renameTerm,Term.num,updateEnv,
    updateTermFresh e 11 (.var n) b fb,updateTermFresh e 11 (.var n) c fc,
    updateTermFresh e 11 (.var n) i fi,updateTermFresh e 11 (.var n) v fv,
    updateTermFresh e' 11 (.var n) b' fb',updateTermFresh e' 11 (.var n) c' fc',
    updateTermFresh e' 11 (.var n) i' fi',updateTermFresh e' 11 (.var n) v' fv',hb,hc,hi,hv]

#print axioms alphaEnvQuantify
#print axioms betaAlphaAgreement
end L2Logic.ACA0.Context

import L2Logic.PRGraphTotality

/-! Actual equality substitution in the original PR graph compiler.
The lexical alpha theorem identifies recompilation after arbitrary
term replacement with substitution in a fresh canonical graph. Thus
the original object equality axiom applies even if raw compiler
binder allocation would otherwise collide with the replacement term. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem graphNormRecompile {m : Nat} (p : PR m) (ts : Fin m→Term) (out : Term)
    (x : Nat) (t : Term) (n : Nat) (xn : x<n)
    (hp : NamesBelow (graph p ts out) n)
    (hq : NamesBelow (graph p (fun i=>(ts i).subst x t) (out.subst x t)) n) :
    (alphaNormalize (graph p ts out) n).subst0 x t=
      alphaNormalize (graph p (fun i=>(ts i).subst x t) (out.subst x t)) n := by
  rw [← alphaEnvIdentity _ _ hp,← alphaEnvIdentity _ _ hq,← alphaEnvSubst Term.var _ _ _ _ xn]
  apply compileAlpha
  · intro i; rw [renameTermSubst,renameTermId,renameTermId]
  · rw [renameTermSubst,renameTermId,renameTermId]

theorem graphEqSubst {m : Nat} (p : PR m) (ts : Fin m→Term) (out : Term)
    (x : Nat) {a b : Term} (eq : D T Γ (.eq a b))
    (d : D T Γ (graph p (fun i=>(ts i).subst x a) (out.subst x a))) :
    D T Γ (graph p (fun i=>(ts i).subst x b) (out.subst x b)) := by
  let P:=graph p ts out
  let A:=graph p (fun i=>(ts i).subst x a) (out.subst x a)
  let B:=graph p (fun i=>(ts i).subst x b) (out.subst x b)
  let used:=x::(a.vars++b.vars++P.freeNumVars++boundNums P++A.freeNumVars++boundNums A++B.freeNumVars++boundNums B)
  let n:=freshVar used
  have f (v : Nat) (h : v∈used) : v<n := by
    unfold n freshVar
    have :=le_maxVar h
    omega
  have xn : x<n:=f x (by simp [used])
  have an : ∀ v∈a.vars,v<n:=fun v h=>f v (by simp [used,h])
  have bn : ∀ v∈b.vars,v<n:=fun v h=>f v (by simp [used,h])
  have hp : NamesBelow P n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have ha : NamesBelow A n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hb : NamesBelow B n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  let Q:=alphaNormalize P n
  have eqA : Q.subst0 x a=alphaNormalize A n:=graphNormRecompile p ts out x a n xn hp ha
  have eqB : Q.subst0 x b=alphaNormalize B n:=graphNormRecompile p ts out x b n xn hp hb
  obtain ⟨_,hl,_⟩:=alphaSpec (T:=T) A n ha
  obtain ⟨_,_,hr⟩:=alphaSpec (T:=T) B n hb
  have norm := mp (weaken hl (by simp)) d
  rw [← eqA] at norm
  have rule : D T Γ (.imp (.eq a b) (.imp (Q.subst0 x a) (Q.subst0 x b))) :=
    lift (.ax (.eqSubst x a b Q (alphaSafeBelow P n x a an) (alphaSafeBelow P n x b bn)))
  have norm' := mp (mp rule eq) norm
  rw [eqB] at norm'
  exact mp (weaken hr (by simp)) norm'

def replaceAt {m : Nat} (ts : Fin m→Term) (i : Fin m) (t : Term) : Fin m→Term :=
  fun j=>if j=i then t else ts j

theorem graphEqAt {m : Nat} (p : PR m) (ts : Fin m→Term) (out : Term)
    (i : Fin m) {a : Term} (eq : D T Γ (.eq (ts i) a))
    (d : D T Γ (graph p ts out)) :
    D T Γ (graph p (replaceAt ts i a) out) := by
  let used:=out.vars++(List.ofFn ts).flatMap Term.vars
  let x:=freshVar used
  have f : x∉used:=freshVar_not_mem used
  have ho : x∉out.vars:=fun h=>f (by simp [used,h])
  have hi (j : Fin m) : x∉(ts j).vars := by
    intro h
    exact f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ts j,by simp,h⟩))
  let args:=replaceAt ts i (.var x)
  have sub (t : Term) : (fun j=>(args j).subst x t)=replaceAt ts i t := by
    funext j; by_cases e : j=i <;> simp [args,replaceAt,e,Term.subst,term_subst_of_not_mem _ _ _ (hi j)]
  have e : replaceAt ts i (ts i)=ts := by
    funext j; by_cases h : j=i <;> simp [replaceAt,h]
  have d' : D T Γ (graph p (fun j=>(args j).subst x (ts i)) (out.subst x (ts i))) := by
    rwa [sub,e,term_subst_of_not_mem _ _ _ ho]
  have r:=graphEqSubst p args out x eq d'
  rwa [sub,term_subst_of_not_mem _ _ _ ho] at r

theorem graphEqOutput {m : Nat} (p : PR m) (ts : Fin m→Term) {a b : Term}
    (eq : D T Γ (.eq a b)) (d : D T Γ (graph p ts a)) :
    D T Γ (graph p ts b) := by
  let used:=(List.ofFn ts).flatMap Term.vars
  let x:=freshVar used
  have f : x∉used:=freshVar_not_mem used
  have hi (j : Fin m) : x∉(ts j).vars := by
    intro h; exact f (List.mem_flatMap.mpr ⟨ts j,by simp,h⟩)
  have sub (t : Term) : (fun j=>(ts j).subst x t)=ts := by
    funext j; exact term_subst_of_not_mem _ _ _ (hi j)
  have d' : D T Γ (graph p (fun j=>(ts j).subst x a) ((Term.var x).subst x a)) := by
    rw [sub]; simpa [Term.subst] using d
  have e:=graphEqSubst p ts (.var x) x eq d'
  rw [sub] at e
  simpa [Term.subst] using e

theorem graphEqArgs {m : Nat} (p : PR m) (ts ts' : Fin m→Term) (out : Term)
    (eq : ∀ i,D T Γ (.eq (ts i) (ts' i))) (d : D T Γ (graph p ts out)) :
    D T Γ (graph p ts' out) := by
  let args (n : Nat) : Fin m→Term:=fun i=>if i.val<n then ts' i else ts i
  have h (n : Nat) (hn : n≤m) : D T Γ (graph p (args n) out) := by
    induction n with
    | zero => simpa [args] using d
    | succ n ih =>
      let i : Fin m:=⟨n,by omega⟩
      have eq' : D T Γ (.eq (args n i) (ts' i)) := by
        simpa [args,i] using eq i
      have r:=graphEqAt p (args n) out i eq' (ih (by omega))
      have e : replaceAt (args n) i (ts' i)=args (n+1) := by
        funext j
        by_cases h : j=i
        · subst j; simp [replaceAt,args,i]
        · have ne : j.val≠n:=by
            intro e; apply h; apply Fin.ext; exact e
          have cmp : j.val<n+1↔j.val<n:=by omega
          simp [replaceAt,h,args,cmp]
      rwa [e] at r
  have e : args m=ts' := by
    funext j; simp [args,j.isLt]
  rw [← e]
  exact h m (Nat.le_refl _)

#print axioms graphEqSubst
#print axioms graphEqArgs
#print axioms graphEqOutput
end L2Logic.ACA0.Context

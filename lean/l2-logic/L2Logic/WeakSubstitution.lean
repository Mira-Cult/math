import L2Logic.AlphaEnvironment

/-! Capture-safe substitution need not reject a conflicting binder in
a subformula where the substituted variable is absent. These weaker
guards have actual proof rules in the original Hilbert calculus,
obtained by literal alpha normalization, not a semantic soundness
argument. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def WeakSafe (x : Nat) (t : Term) : L2.Form→Prop
  | .eq .. | .lt .. | .mem ..=>True
  | .imp p q=>WeakSafe x t p ∧ WeakSafe x t q
  | .neg p | .all1 _ p=>WeakSafe x t p
  | .all0 z p=>z=x ∨ x∉p.freeNumVars ∨ (z∉t.vars ∧ WeakSafe x t p)

theorem weakOfFresh (x : Nat) (t : Term) (p : L2.Form) (h : x∉p.freeNumVars) :
    WeakSafe x t p := by
  induction p with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh =>
    simp only [L2.Form.freeNumVars,List.mem_append,not_or] at h
    exact ⟨ih h.1,jh h.2⟩
  | neg p ih=>exact ih h
  | all1 X p ih=>exact ih h
  | all0 z p ih=>
    by_cases e : z=x
    · exact .inl e
    · refine .inr (.inl ?_)
      intro h'
      exact h (by simp [L2.Form.freeNumVars,h',Ne.symm e])

theorem weakOfSafe {x : Nat} {t : Term} {p : L2.Form} (h : SafeSubst0 x t p) : WeakSafe x t p := by
  induction p with
  | eq _ _=>trivial
  | lt _ _=>trivial
  | mem _ _=>trivial
  | imp p q ih jh=>exact ⟨ih h.1,jh h.2⟩
  | neg p ih=>exact ih h
  | all1 X p ih=>exact ih h
  | all0 z p ih=>
    rcases h with h|h
    · exact .inl h
    · exact .inr (.inr ⟨h.1,ih h.2⟩)

theorem alphaEnvCongr {e e' : Nat→Term} (p : L2.Form) (n : Nat)
    (h : ∀ v∈p.freeNumVars,e v=e' v) :
    alphaEnv e p n=alphaEnv e' p n := by
  induction p generalizing e e' n with
  | eq a b=>
    simp only [L2.Form.freeNumVars,List.mem_append] at h
    simp [alphaEnv,renameTermCongr a (fun v hv=>h v (.inl hv)),renameTermCongr b (fun v hv=>h v (.inr hv))]
  | lt a b=>
    simp only [L2.Form.freeNumVars,List.mem_append] at h
    simp [alphaEnv,renameTermCongr a (fun v hv=>h v (.inl hv)),renameTermCongr b (fun v hv=>h v (.inr hv))]
  | mem a X=>simp [alphaEnv,renameTermCongr a h]
  | imp p q ih jh =>
    simp only [L2.Form.freeNumVars,List.mem_append] at h
    simp [alphaEnv,ih n (fun v hv=>h v (.inl hv)),jh n (fun v hv=>h v (.inr hv))]
  | neg p ih=>simp [alphaEnv,ih n h]
  | all1 X p ih=>simp [alphaEnv,ih n h]
  | all0 z p ih=>
    simp only [alphaEnv]
    congr 1
    apply ih
    intro v hv
    by_cases e : v=z
    · simp [updateEnv,e]
    · simp [updateEnv,e,h v (by simp [L2.Form.freeNumVars,hv,e])]

theorem envInputSubstWeak (e : Nat→Term) (p : L2.Form) (n x : Nat) (t : Term)
    (h : WeakSafe x t p) :
    alphaEnv e (p.subst0 x t) n=alphaEnv (updateEnv e x (renameTerm e t)) p n := by
  induction p generalizing e n with
  | eq a b=>simp [L2.Form.subst0,alphaEnv,renameTermInputSubst]
  | lt a b=>simp [L2.Form.subst0,alphaEnv,renameTermInputSubst]
  | mem a X=>simp [L2.Form.subst0,alphaEnv,renameTermInputSubst]
  | imp p q ih jh=>simp [L2.Form.subst0,alphaEnv,ih e n h.1,jh e n h.2]
  | neg p ih=>simp [L2.Form.subst0,alphaEnv,ih e n h]
  | all1 X p ih=>simp [L2.Form.subst0,alphaEnv,ih e n h]
  | all0 z p ih=>
    by_cases e' : z=x
    · subst z
      simp only [L2.Form.subst0,ite_true,alphaEnv]
      have eu : updateEnv (updateEnv e x (renameTerm e t)) x (.var n)=updateEnv e x (.var n) := by
        funext v; by_cases h : v=x <;> simp [updateEnv,h]
      rw [eu]
    · simp only [L2.Form.subst0,ite_eq_right e',alphaEnv]
      rcases h with eq|fresh|safe
      · exact False.elim (e' eq)
      · rw [substNumFresh p x t fresh]
        congr 1
        apply alphaEnvCongr
        intro v hv
        have vx : v≠x:=fun eq=>fresh (eq ▸ hv)
        simp [updateEnv,vx]
      · rw [ih (updateEnv e z (.var n)) (n+1) safe.2]
        have et : renameTerm (updateEnv e z (.var n)) t=renameTerm e t := by
          apply renameTermCongr
          intro v hv
          have ne : v≠z:=fun eq=>safe.1 (eq ▸ hv)
          simp [updateEnv,ne]
        rw [et]
        have eu : updateEnv (updateEnv e z (.var n)) x (renameTerm e t)=
            updateEnv (updateEnv e x (renameTerm e t)) z (.var n) := by
          funext v
          by_cases vx : v=x
          · subst v; simp [updateEnv,Ne.symm e']
          · by_cases vz : v=z
            · subst v; simp [updateEnv,e']
            · simp [updateEnv,vx,vz]
        rw [eu]

theorem alphaSafeBelow (p : L2.Form) (n x : Nat) (t : Term) (h : ∀ v∈t.vars,v<n) :
    SafeSubst0 x t (alphaNormalize p n) := by
  have lem (q : L2.Form) (hq : ∀ v∈boundNums q,v∉t.vars) : SafeSubst0 x t q := by
    induction q with
    | eq _ _=>trivial
    | lt _ _=>trivial
    | mem _ _=>trivial
    | imp p q ih jh =>
      exact ⟨ih (fun v hv=>hq v (List.mem_append_left _ hv)),jh (fun v hv=>hq v (List.mem_append_right _ hv))⟩
    | neg p ih=>exact ih hq
    | all1 X p ih=>exact ih hq
    | all0 z p ih=>
      exact .inr ⟨hq z (by simp [boundNums]),ih (fun v hv=>hq v (List.mem_cons_of_mem _ hv))⟩
  apply lem
  intro v hv hvt
  have h1:=alphaBound p n v hv
  have h2:=h v hvt
  omega

theorem all0ElimWeak {x : Nat} {p : L2.Form}
    (d : D T Γ (.all0 x p)) (t : Term) (h : WeakSafe x t p) :
    D T Γ (p.subst0 x t) := by
  let q:=p.subst0 x t
  let used:=x::(t.vars++p.freeNumVars++boundNums p++q.freeNumVars++boundNums q)
  let n:=freshVar used
  have f (v : Nat) (h : v∈used) : v<n := by
    unfold n freshVar
    have :=le_maxVar h
    omega
  have xn : x<n:=f x (by simp [used])
  have tn : ∀ v∈t.vars,v<n:=fun v h=>f v (by simp [used,h])
  have hp : NamesBelow p n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hq : NamesBelow q n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  obtain ⟨_,hl,_⟩:=alphaSpec (T:=T) p n hp
  obtain ⟨_,_,hr⟩:=alphaSpec (T:=T) q n hq
  have d' := mp (weaken (allCongr x hl) (by simp)) d
  have result := all0Elim d' t (alphaSafeBelow p n x t tn)
  have e : (alphaNormalize p n).subst0 x t=alphaNormalize q n := by
    rw [← alphaEnvIdentity p n hp,← alphaEnvIdentity q n hq,← alphaEnvSubst Term.var p n x t xn]
    change alphaEnv (fun v=>(Term.var v).subst x t) p n=alphaEnv Term.var (p.subst0 x t) n
    rw [envInputSubstWeak _ _ _ _ _ h,renameTermId]
    rfl
  rw [e] at result
  exact mp (weaken hr (by simp)) result

theorem ex0IntroWeak {x : Nat} {p : L2.Form} {t : Term} (h : WeakSafe x t p)
    (d : D T Γ (p.subst0 x t)) : D T Γ (.ex0 x p) := by
  let H:=under T Γ
  have rule : D T Γ (.imp (.all0 x (.neg p)) (.neg (p.subst0 x t))) := by
    apply introImp
    exact all0ElimWeak (hyp (by simp) : D T (Γ++[.all0 x (.neg p)]) (.all0 x (.neg p))) t h
  exact H.mp (H.contrapos rule) (H.mp (H.dni _) d)

#print axioms all0ElimWeak
#print axioms ex0IntroWeak
end L2Logic.ACA0.Context

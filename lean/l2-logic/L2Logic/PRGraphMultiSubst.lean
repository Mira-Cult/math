import L2Logic.PRFunctionalComposition

/-! Finite simultaneous capture-safe substitution transport for the
actual graph compiler. Substitutions are performed in their listed
order on source syntax; the lexical environment composes them in the
corresponding reverse order. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def termSubs : List (Nat×Term)→Term→Term
  | [],t=>t
  | (x,s)::rest,t=>termSubs rest (t.subst x s)
def formSubs : List (Nat×Term)→L2.Form→L2.Form
  | [],p=>p
  | (x,s)::rest,p=>formSubs rest (p.subst0 x s)
def envSubs : List (Nat×Term)→(Nat→Term)→(Nat→Term)
  | [],e=>e
  | (x,s)::rest,e=>let E:=envSubs rest e; updateEnv E x (renameTerm E s)

def SafeSubs (ss : List (Nat×Term)) (p : L2.Form) : Prop :=
  ∀ a∈ss,∀ x∈boundNums p,x∉a.2.vars

theorem termSubsEnv (ss : List (Nat×Term)) (e : Nat→Term) (t : Term) :
    renameTerm e (termSubs ss t)=renameTerm (envSubs ss e) t := by
  induction ss generalizing t with
  | nil=>rfl
  | cons a rest ih =>
    rcases a with ⟨x,s⟩
    simp only [termSubs,envSubs,ih,renameTermInputSubst]

theorem formSubsEnv (ss : List (Nat×Term)) (e : Nat→Term) (p : L2.Form) (n : Nat)
    (safe : SafeSubs ss p) :
    alphaEnv e (formSubs ss p) n=alphaEnv (envSubs ss e) p n := by
  induction ss generalizing p with
  | nil=>rfl
  | cons a rest ih =>
    rcases a with ⟨x,s⟩
    have h : SafeSubs rest (p.subst0 x s) := by
      intro a ha v hv
      rw [boundNums_subst] at hv
      exact safe a (List.mem_cons_of_mem _ ha) v hv
    have first : SafeSubst0 x s p:=safeTermNoBind p x s (safe (x,s) (by simp))
    simp only [formSubs,envSubs,ih _ h]
    exact envInputSubstWeak _ _ _ _ _ (weakOfSafe first)

theorem graphMultiSubst {m : Nat} (p : PR m) (ts : Fin m→Term) (out : Term)
    (ss : List (Nat×Term)) (safe : SafeSubs ss (graph p ts out)) :
    D T Γ (formSubs ss (graph p ts out)) ↔
      D T Γ (graph p (fun i=>termSubs ss (ts i)) (termSubs ss out)) := by
  apply alphaEnvEquiv
  intro n
  rw [formSubsEnv ss Term.var (graph p ts out) n safe]
  apply compileAlpha
  · intro i
    rw [← termSubsEnv,renameTermId]
  · rw [← termSubsEnv,renameTermId]

#print axioms graphMultiSubst
end L2Logic.ACA0.Context

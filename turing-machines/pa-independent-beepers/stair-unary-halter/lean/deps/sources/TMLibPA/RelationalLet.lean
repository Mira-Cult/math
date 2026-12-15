import TMLibPA.QuantifierBounds

namespace TMLibPA.RelationalLet
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic TMLibPA.QuantifierBounds
set_option autoImplicit false

def witnessBody (output : Nat) (value : Term) (p : Form) : Form :=
  .and (.eq (.var output) value) p

def letWitness (output : Nat) (value : Term) (p : Form) : Form :=
  .ex output (witnessBody output value p)

theorem subst_removes_bound_term (x : Nat) (t s : Term) (h : x ∉ s.vars) :
    x ∉ (t.subst x s).vars := by
  induction t with
  | zero => simp [Term.subst,Term.vars]
  | var y =>
    by_cases he : y=x
    · simp [he,Term.subst,h]
    · simp [Term.vars,Term.subst,he,Ne.symm he]
  | succ t ih => exact ih
  | add t u ht hu => simp [Term.subst,Term.vars,ht,hu]
  | mul t u ht hu => simp [Term.subst,Term.vars,ht,hu]

theorem subst_removes_bound (x : Nat) (p : Form) (s : Term) (h : x ∉ s.vars) :
    x ∉ (p.subst x s).freeVars := by
  induction p with
  | eq t u => simp [Form.subst,Form.freeVars,subst_removes_bound_term x t s h,
      subst_removes_bound_term x u s h]
  | lt t u => simp [Form.subst,Form.freeVars,subst_removes_bound_term x t s h,
      subst_removes_bound_term x u s h]
  | imp p q hp hq => simp [Form.subst,Form.freeVars,hp,hq]
  | neg p hp => exact hp
  | all y p hp =>
    by_cases he : y=x
    · subst y
      simp [Form.subst,Form.freeVars]
    · simp [Form.subst,Form.freeVars,he,hp]

theorem let_elim (x : Nat) (t : Term) (p : Form)
    (hf : x ∉ t.vars) (hsafe : SafeSubst x t p) :
    Derives (.imp (letWitness x t p) (p.subst x t)) := by
  have heq : Derives (.imp (.eq (.var x) t) (.imp p (p.subst x t))) := by
    simpa only [form_subst_var_self] using (Derives.eqSubst x (.var x) t p
      (safeSubst_var_self x p) hsafe)
  have step : Derives (.imp (witnessBody x t p) (p.subst x t)) :=
    imp_mp_ctx (imp_syl (and_left _ _) heq) (and_right _ _)
  exact from_exists x (subst_removes_bound x p t hf) step

theorem let_intro (x : Nat) (t : Term) (p : Form)
    (hf : x ∉ t.vars) (hsafe : SafeSubst x t p) :
    Derives (.imp (p.subst x t) (letWitness x t p)) := by
  have h := ex_enter x t (witnessBody x t p) (show SafeSubst x t (witnessBody x t p) from
    ⟨trivial,hsafe⟩)
  have hs : (witnessBody x t p).subst x t = .and (.eq t t) (p.subst x t) := by
    simp [witnessBody,Form.and,Form.subst,Term.subst,term_subst_fixed _ _ _ hf]
  rw [hs] at h
  exact imp_syl (and_context (weaken _ (.eqRefl _)) (imp_id _)) h

theorem let_iff (x : Nat) (t : Term) (p : Form)
    (hf : x ∉ t.vars) (hsafe : SafeSubst x t p) :
    Derives (.iff (p.subst x t) (letWitness x t p)) :=
  and_intro (let_intro x t p hf hsafe) (let_elim x t p hf hsafe)

theorem let_mono (x : Nat) (t : Term) {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (letWitness x t p) (letWitness x t q)) :=
  exists_mono x (and_context (and_left _ _) (imp_syl (and_right _ _) h))

theorem let_comp {p q r : Form} (h : Derives (.iff p q)) (k : Derives (.iff q r)) :
    Derives (.iff p r) :=
  and_intro (imp_syl (iff_mp h) (iff_mp k)) (imp_syl (iff_mpr k) (iff_mpr h))

/-- Compositional graph lowering. A caller picks two real output binders
and proves substitution only from its precise source interface. -/
theorem let_zip (x y : Nat) (a byX : Term) (p : Form)
    (hax : x ∉ a.vars) (hay : y ∉ a.vars) (hxy : y ≠ x)
    (freshP : x ∉ p.freeVars) (safeP : SafeSubst x a p)
    (hByFinal : y ∉ (byX.subst x a).vars)
    (hSubFinal : SafeSubst y (byX.subst x a) p) :
    Derives (.iff (p.subst y (byX.subst x a))
      (letWitness x a (letWitness y byX p))) := by
  have hs : SafeSubst x a (letWitness y byX p) :=
    Or.inr ⟨hay,trivial,safeP⟩
  have h := let_iff x a (letWitness y byX p) hax hs
  have hSubWitness : (letWitness y byX p).subst x a = letWitness y (byX.subst x a) p := by
    simp [letWitness,witnessBody,Form.ex,Form.and,Form.subst,Term.subst,hxy,
      form_subst_fixed _ _ _ freshP]
  rw [hSubWitness] at h
  exact let_comp (let_iff y _ p hByFinal hSubFinal) h

/-- A nested arithmetic term not selected by the Stair proof. The
right-to-left proof uses two independently bound graph values. -/
def sampleP : Form := .eq (.var 32) (.var 41)
def sampleA : Term := .add (.var 0) (.var 0)
def sampleB : Term := .mul (.var 33) (.succ (.var 0))

theorem arithmetic_sample :
    Derives (.iff (.eq (.mul (.add (.var 0) (.var 0)) (.succ (.var 0))) (.var 41))
      (letWitness 33 sampleA (letWitness 32 sampleB sampleP))) := by
  have h := let_zip 33 32 sampleA sampleB sampleP
    (by decide) (by decide) (by decide) (by decide) trivial (by decide) trivial
  exact h

def safeCheck (x : Nat) (t : Term) : Form → Bool
  | .eq _ _ => true
  | .lt _ _ => true
  | .imp a b => safeCheck x t a && safeCheck x t b
  | .neg a => safeCheck x t a
  | .all y p => (y==x) || (!t.vars.contains y && safeCheck x t p)

theorem safeCheck_exact (x : Nat) (t : Term) (f : Form) :
    safeCheck x t f = true ↔ SafeSubst x t f := by
  induction f with
  | eq a b => simp [safeCheck,SafeSubst]
  | lt a b => simp [safeCheck,SafeSubst]
  | imp a b ha hb => simp [safeCheck,SafeSubst,ha,hb]
  | neg p hp => exact hp
  | all y p hp =>
    have he : t.vars.contains y = false ↔ ¬ y∈t.vars := by
      rw [← List.contains_iff_mem]
      cases t.vars.contains y <;> decide
    simp only [safeCheck,SafeSubst,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,
      Bool.not_eq_true',he,hp]

structure Exposure where
  output : Nat
  value : Term
  template : Form

def Exposure.from (e : Exposure) : Form := e.template.subst e.output e.value
def Exposure.to (e : Exposure) : Form := letWitness e.output e.value e.template

def Exposure.apply (e : Exposure) (f : Form) : Option Form :=
  if e.output ∉ e.value.vars then
    if safeCheck e.output e.value e.template then
      if e.from = f then some e.to else none
    else none
  else none

theorem Exposure.sound (e : Exposure) (f g : Form) (h : e.apply f = some g) :
    Derives (.iff f g) := by
  unfold Exposure.apply at h
  split at h
  next hf =>
    split at h
    next hs =>
      split at h
      next he =>
        have heu := Option.some.inj h
        rw [← he,← heu]
        exact let_iff _ _ _ hf ((safeCheck_exact _ _ _).mp hs)
      next => contradiction
    next => contradiction
  next => contradiction

def lower : List Exposure → Form → Option Form
  | [],p => some p
  | e::es,p => (e.apply p).bind (lower es)

theorem lower_sound (xs : List Exposure) (p q : Form) (h : lower xs p = some q) :
    Derives (.iff p q) := by
  induction xs generalizing p with
  | nil =>
    have e : p=q := Option.some.inj h
    subst q
    exact and_intro (imp_id _) (imp_id _)
  | cons x xs ih =>
    cases he : x.apply p with
    | none => simp [lower,he] at h
    | some r =>
      rw [lower,he] at h
      exact let_comp (x.sound _ _ he) (ih _ h)

def sampleSteps : List Exposure :=
  [⟨32,.mul sampleA (.succ (.var 0)),sampleP⟩,
   ⟨33,sampleA,letWitness 32 sampleB sampleP⟩]

theorem sample_from_exact_source :
    lower sampleSteps (.eq (.mul sampleA (.succ (.var 0))) (.var 41)) =
      some (letWitness 33 sampleA (letWitness 32 sampleB sampleP)) := by decide

theorem sample_generated_derivation :
    Derives (.iff (.eq (.mul sampleA (.succ (.var 0))) (.var 41))
      (letWitness 33 sampleA (letWitness 32 sampleB sampleP))) :=
  lower_sound _ _ _ sample_from_exact_source

/-- Here alpha-capture falsely turns a universally quantified equation into
reflexivity. It must never be a permitted graph exposure. -/
def captured : Exposure := ⟨33,.var 32,.all 32 (.eq (.var 33) (.var 32))⟩

example : captured.apply captured.from = none := by decide

/-- Both names are well scoped but the request belongs to a different
raw atom. The real evaluator must reject matching only a graph shape. -/
example : lower sampleSteps
    (.eq (.mul sampleA (.succ (.var 0))) (.var 42)) = none := by decide

#print axioms sample_generated_derivation
#print axioms lower_sound
#print axioms let_iff
#print axioms arithmetic_sample
end TMLibPA.RelationalLet

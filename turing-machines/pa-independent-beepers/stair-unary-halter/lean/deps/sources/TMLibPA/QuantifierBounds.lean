import TMLibPA.CertifiedArithmetic

namespace TMLibPA.QuantifierBounds
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
set_option autoImplicit false

theorem term_subst_fixed (x : Nat) (t v : Term) (hx : x ∉ t.vars) : t.subst x v = t :=
  term_subst_of_not_mem _ _ _ hx

theorem form_subst_fixed (x : Nat) (s : Term) (p : Form) (h : x ∉ p.freeVars) :
    p.subst x s = p := by
  induction p with
  | eq a b =>
    simp only [Form.freeVars,List.mem_append,not_or] at h
    simp [Form.subst,term_subst_fixed _ _ _ h.1,term_subst_fixed _ _ _ h.2]
  | lt a b =>
    simp only [Form.freeVars,List.mem_append,not_or] at h
    simp [Form.subst,term_subst_fixed _ _ _ h.1,term_subst_fixed _ _ _ h.2]
  | imp p q hp hq =>
    simp only [Form.freeVars,List.mem_append,not_or] at h
    simp [Form.subst,hp h.1,hq h.2]
  | neg p hp => simp [Form.subst,hp h]
  | all y p hp =>
    by_cases hy : y=x
    · simp [Form.subst,hy]
    · have h' : x ∉ p.freeVars := fun h' => h (by simp [Form.freeVars,h',Ne.symm hy])
      simp [Form.subst,hy,hp h']

theorem restrict_unused (x : Nat) (b : Term) (p : Form) (xb : x ∉ b.vars)
    (xp : x ∉ p.freeVars) (pos : Derives (.lt .zero b)) :
    Derives (.imp (.ex x p) (.bEx x b p)) := by
  have hz : SafeSubst x .zero (Form.and (.lt (.var x) b) p) :=
    safeSubst_of_vars_nil _ rfl _
  have introZero := ex_enter x .zero (.and (.lt (.var x) b) p) hz
  have hsub : (Form.and (.lt (.var x) b) p).subst x .zero = .and (.lt .zero b) p := by
    simp [Form.and,Form.subst,Term.subst,term_subst_fixed _ _ _ xb,form_subst_fixed _ _ _ xp]
  rw [hsub] at introZero
  exact imp_syl (from_exists x xp (imp_id _))
    (imp_syl (and_context (weaken _ pos) (imp_id _)) introZero)

def unbounded (xs : List Nat) (p : Form) : Form := xs.foldr Form.ex p
def bounded (b : Term) (xs : List Nat) (p : Form) : Form :=
  xs.foldr (fun x p => Form.bEx x b p) p

theorem free_of_bounded (b : Term) (xs : List Nat) (p : Form) {x : Nat}
    (xb : x ∉ b.vars) (xp : x ∉ p.freeVars) :
    x ∉ (bounded b xs p).freeVars := by
  induction xs with
  | nil => exact xp
  | cons y ys ih =>
    by_cases he : x=y
    · simp [bounded, Form.bEx,Form.ex,Form.freeVars,he]
    · simpa [bounded,Form.bEx,Form.ex,Form.freeVars,Form.and,Term.vars,he,xb] using ih

theorem consequence_of_bounded (b : Term) (xs : List Nat) (p q : Form)
    (h : Derives (.imp p q)) (hfree : ∀ x ∈ xs, x ∉ q.freeVars) :
    Derives (.imp (bounded b xs p) q) := by
  induction xs with
  | nil => exact h
  | cons x xs ih =>
    exact from_exists x (hfree _ (by simp))
      (imp_syl (and_right _ _) (ih (fun j hj => hfree _ (List.mem_cons_of_mem _ hj))))

theorem remove_all_bounds (b : Term) (xs : List Nat) (p : Form) :
    Derives (.imp (bounded b xs p) (unbounded xs p)) := by
  induction xs with
  | nil => exact imp_id _
  | cons x xs ih =>
    exact imp_syl (drop_exists_bound x b _) (exists_mono x ih)

theorem bound_all (b : Term) (xs : List Nat) (p : Form) (hord : xs.Nodup)
    (hbound : ∀ x ∈ xs, x ∉ b.vars)
    (hp : ∀ x ∈ xs, Derives (.imp p (.lt (.var x) b)) ∨ x ∉ p.freeVars)
    (hpos : Derives (.lt .zero b)) :
    Derives (.imp (unbounded xs p) (bounded b xs p)) := by
  induction xs with
  | nil => exact imp_id _
  | cons x tail ih =>
    have step1 := exists_mono x (ih (List.nodup_cons.mp hord).2
      (fun y hy => hbound y (List.mem_cons_of_mem _ hy))
      (fun y hy => hp y (List.mem_cons_of_mem _ hy)))
    have xb := hbound x (by simp)
    rcases hp x (by simp) with live|absent
    · have fresh (y : Nat) (hy : y ∈ tail) : y ∉ (Form.lt (.var x) b).freeVars := by
        have hb := hbound y (List.mem_cons_of_mem _ hy)
        have hne : y ≠ x := fun e => (List.nodup_cons.mp hord).1 (e ▸ hy)
        simp [Form.freeVars,Term.vars,hb,hne]
      exact imp_syl step1 (restrict_exists x b _ (consequence_of_bounded b _ _ _ live fresh))
    · exact imp_syl step1 (restrict_unused x b _ xb (free_of_bounded b _ _ xb absent) hpos)

theorem bound_all_iff (b : Term) (xs : List Nat) (p : Form) (hord : xs.Nodup)
    (hbound : ∀ x ∈ xs, x ∉ b.vars)
    (hp : ∀ x ∈ xs, Derives (.imp p (.lt (.var x) b)) ∨ x ∉ p.freeVars)
    (hpos : Derives (.lt .zero b)) :
    Derives (.iff (unbounded xs p) (bounded b xs p)) :=
  and_intro (bound_all b xs p hord hbound hp hpos) (remove_all_bounds b xs p)

theorem forall_mono (x : Nat) {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (.all x p) (.all x q)) :=
  .mp (.allDist _ _ _) (.gen _ h)

theorem bounded_all_mono (x : Nat) (b : Term) {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (.bAll x b p) (.bAll x b q)) := forall_mono x (postComp _ h)

theorem exists_list_mono (xs : List Nat) {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (unbounded xs p) (unbounded xs q)) := by
  induction xs with
  | nil => exact h
  | cons x xs ih => exact exists_mono x ih

theorem disjunction_map_mono {A : Type} (L : List A) (f g : A → Form)
    (h : ∀ a ∈ L, Derives (.imp (f a) (g a))) :
    Derives (.imp (BeeperPA.Spec.TraceEncoding.disjList (L.map f))
      (BeeperPA.Spec.TraceEncoding.disjList (L.map g))) := by
  induction L with
  | nil => exact imp_id _
  | cons a as ih =>
    cases as with
    | nil => exact h a (by simp)
    | cons b bs =>
      exact or_elim (imp_syl (h a (by simp)) (or_inl_imp _ _))
        (imp_syl (ih (fun x hx => h x (List.mem_cons_of_mem _ hx))) (or_inr_imp _ _))

#print axioms bound_all_iff
end TMLibPA.QuantifierBounds

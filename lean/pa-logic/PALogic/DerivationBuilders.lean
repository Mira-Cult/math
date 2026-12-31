import PALogic.Hilbert
import LogicCommon.Hilbert
import PALogic.FormulaSemantics

/-! # Reusable PA derivation builders -/
set_option autoImplicit false

namespace PALogic.PAControls
open Spec.PA Spec.TraceEncoding PATrace
/-! ## 2. Hilbert Calculus Combinators for `Spec.PA.Derives` -/

def hilbert : LogicCommon.Hilbert Form where
  derives := Derives
  imp := Form.imp
  neg := Form.neg
  mp := @Derives.mp
  k1 := Derives.k1
  k2 := Derives.k2
  k3 := Derives.k3

theorem imp_id (p : Form) : Derives (.imp p p) :=
  hilbert.imp_id p

theorem imp_syl {p q r : Form} (hpq : Derives (.imp p q)) (hqr : Derives (.imp q r)) :
    Derives (.imp p r) :=
  hilbert.imp_syl hpq hqr

theorem imp_mp_ctx {g p q : Form} (hpq : Derives (.imp g (.imp p q))) (hp : Derives (.imp g p)) :
    Derives (.imp g q) :=
  hilbert.imp_mp_ctx hpq hp

theorem imp_swap {p q r : Form} (h : Derives (.imp p (.imp q r))) :
    Derives (.imp q (.imp p r)) :=
  hilbert.imp_swap h

theorem ex_falso (p q : Form) : Derives (.imp (.neg p) (.imp p q)) :=
  hilbert.ex_falso p q

theorem dne (p : Form) : Derives (.imp (.neg (.neg p)) p) :=
  hilbert.dne p

theorem dni (p : Form) : Derives (.imp p (.neg (.neg p))) :=
  hilbert.dni p

theorem contrapos {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (.neg q) (.neg p)) :=
  hilbert.contrapos h

theorem clavius (r : Form) : Derives (.imp (.imp (.neg r) r) r) :=
  hilbert.clavius r

theorem and_intro {p q : Form} (hp : Derives p) (hq : Derives q) :
    Derives (.and p q) :=
  hilbert.and_intro hp hq

theorem and_left (p q : Form) : Derives (.imp (.and p q) p) :=
  hilbert.and_left p q

theorem and_right (p q : Form) : Derives (.imp (.and p q) q) :=
  hilbert.and_right p q

theorem iff_mp {p q : Form} (h : Derives (.iff p q)) : Derives (.imp p q) :=
  hilbert.iff_mp h

theorem iff_mpr {p q : Form} (h : Derives (.iff p q)) : Derives (.imp q p) :=
  hilbert.iff_mpr h

theorem or_inl_imp (p q : Form) : Derives (.imp p (.or p q)) :=
  hilbert.or_inl_imp p q

theorem or_inr_imp (p q : Form) : Derives (.imp q (.or p q)) :=
  hilbert.or_inr_imp p q

theorem or_inl {p q : Form} (hp : Derives p) : Derives (.or p q) :=
  hilbert.or_inl hp

theorem or_inr {p q : Form} (hq : Derives q) : Derives (.or p q) :=
  hilbert.or_inr hq

theorem or_elim {p q r : Form} (hp : Derives (.imp p r)) (hq : Derives (.imp q r)) :
    Derives (.imp (.or p q) r) :=
  hilbert.or_elim hp hq

theorem conjList_intro : ∀ {fs : List Form}, (∀ f ∈ fs, Derives f) → Derives (conjList fs)
  | [], _ => Derives.eqRefl .zero
  | [f], h => h f (.head _)
  | f :: _ :: _, h =>
    and_intro (h f (.head _)) (conjList_intro fun x hx => h x (.tail _ hx))

theorem disjList_intro : ∀ {fs : List Form} {f : Form}, f ∈ fs → Derives f → Derives (disjList fs)
  | [], _, hmem, _ => by cases hmem
  | [_], _, hmem, hf => by
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact hf
    · cases hm
  | _ :: _ :: _, _, hmem, hf => by
    rcases List.mem_cons.mp hmem with rfl | hm
    · exact or_inl hf
    · exact or_inr (disjList_intro hm hf)

/-! ## 3. Quantifier, Fresh Variable, Equality, and PA Arithmetic Lemmas -/

theorem safeSubst_of_vars_nil (x : Nat) {s : Term} (hs : s.vars = []) (p : Form) :
    SafeSubst x s p := by
  induction p with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | imp p q ihp ihq => exact ⟨ihp, ihq⟩
  | neg p ih => exact ih
  | all y p ih =>
    right
    rw [hs]
    exact ⟨by simp, ih⟩

theorem safeSubst_var_self (x : Nat) (p : Form) : SafeSubst x (.var x) p := by
  induction p with
  | eq _ _ => trivial
  | lt _ _ => trivial
  | imp p q ihp ihq => exact ⟨ihp, ihq⟩
  | neg p ih => exact ih
  | all y p ih =>
    by_cases hy : y = x
    · exact .inl hy
    · exact .inr ⟨by simp [Term.vars, hy], ih⟩

theorem term_subst_var_self (t : Term) (x : Nat) : t.subst x (.var x) = t := by
  induction t with
  | var j =>
    by_cases hj : j = x <;> simp [Term.subst, hj]
  | zero => rfl
  | succ t ih => simp [Term.subst, ih]
  | add t u iht ihu => simp [Term.subst, iht, ihu]
  | mul t u iht ihu => simp [Term.subst, iht, ihu]

theorem form_subst_var_self (p : Form) (x : Nat) : p.subst x (.var x) = p := by
  induction p with
  | eq t u => simp [Form.subst, term_subst_var_self]
  | lt t u => simp [Form.subst, term_subst_var_self]
  | imp p q ihp ihq => simp [Form.subst, ihp, ihq]
  | neg p ih => simp [Form.subst, ih]
  | all y p ih =>
    by_cases hy : y = x <;> simp [Form.subst, hy, ih]

theorem term_subst_of_not_mem (t : Term) (x : Nat) (s : Term) (hx : x ∉ t.vars) :
    t.subst x s = t := by
  induction t with
  | var j =>
    have hne : j ≠ x := fun h => hx (by subst h; simp [Term.vars])
    simp [Term.subst, hne]
  | zero => rfl
  | succ t ih =>
    simp only [Term.vars] at hx
    simp [Term.subst, ih hx]
  | add t u iht ihu =>
    simp only [Term.vars, List.mem_append, not_or] at hx
    simp [Term.subst, iht hx.1, ihu hx.2]
  | mul t u iht ihu =>
    simp only [Term.vars, List.mem_append, not_or] at hx
    simp [Term.subst, iht hx.1, ihu hx.2]

@[simp] theorem term_subst_num (n x : Nat) (s : Term) :
    (Term.num n).subst x s = Term.num n :=
  term_subst_of_not_mem (.num n) x s (by rw [vars_num]; simp)

def maxVar : List Nat → Nat
  | []      => 0
  | v :: vs => max v (maxVar vs)

theorem le_maxVar {v : Nat} {vs : List Nat} (h : v ∈ vs) : v ≤ maxVar vs := by
  induction vs with
  | nil => cases h
  | cons w ws ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

def freshVar (vs : List Nat) : Nat := maxVar vs + 1

theorem freshVar_not_mem (vs : List Nat) : freshVar vs ∉ vs := by
  intro hm
  have hle := le_maxVar hm
  unfold freshVar at hle
  omega

theorem ex_intro {x : Nat} {s : Term} {p : Form} (hs : SafeSubst x s p)
    (h : Derives (p.subst x s)) : Derives (.ex x p) :=
  Derives.mp (contrapos (Derives.allElim x s (.neg p) hs)) (Derives.mp (dni (p.subst x s)) h)

theorem eq_symm {t u : Term} (h : Derives (.eq t u)) : Derives (.eq u t) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq (.var z) t
  have hsub := Derives.eqSubst z t u p trivial trivial
  have hpt : p.subst z t = Form.eq t t := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z t hz]
  have hpu : p.subst z u = Form.eq u t := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u hz]
  rw [hpt, hpu] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl t)

theorem eq_trans {t u v : Term} (htu : Derives (.eq t u)) (huv : Derives (.eq u v)) :
    Derives (.eq t v) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq t (.var z)
  have hsub := Derives.eqSubst z u v p trivial trivial
  have hpu : p.subst z u = Form.eq t u := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u hz]
  have hpv : p.subst z v = Form.eq t v := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z v hz]
  rw [hpu, hpv] at hsub
  exact Derives.mp (Derives.mp hsub huv) htu

theorem congr_succ {t u : Term} (h : Derives (.eq t u)) :
    Derives (.eq (.succ t) (.succ u)) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq (.succ t) (.succ (.var z))
  have hsub := Derives.eqSubst z t u p trivial trivial
  have hpt : p.subst z t = Form.eq (.succ t) (.succ t) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z t hz]
  have hpu : p.subst z u = Form.eq (.succ t) (.succ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u hz]
  rw [hpt, hpu] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl (.succ t))

theorem congr_add_left {t₁ t₂ : Term} (u : Term) (h : Derives (.eq t₁ t₂)) :
    Derives (.eq (.add t₁ u) (.add t₂ u)) := by
  let z := freshVar (t₁.vars ++ u.vars)
  have hmem := freshVar_not_mem (t₁.vars ++ u.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := Form.eq (.add t₁ u) (.add (.var z) u)
  have hsub := Derives.eqSubst z t₁ t₂ p trivial trivial
  have hpt1 : p.subst z t₁ = Form.eq (.add t₁ u) (.add t₁ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t₁ z t₁ hmem.1,
          term_subst_of_not_mem u z t₁ hmem.2]
  have hpt2 : p.subst z t₂ = Form.eq (.add t₁ u) (.add t₂ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t₁ z t₂ hmem.1,
          term_subst_of_not_mem u z t₂ hmem.2]
  rw [hpt1, hpt2] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl _)

theorem congr_add_right (t : Term) {u₁ u₂ : Term} (h : Derives (.eq u₁ u₂)) :
    Derives (.eq (.add t u₁) (.add t u₂)) := by
  let z := freshVar (t.vars ++ u₁.vars)
  have hmem := freshVar_not_mem (t.vars ++ u₁.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := Form.eq (.add t u₁) (.add t (.var z))
  have hsub := Derives.eqSubst z u₁ u₂ p trivial trivial
  have hpu1 : p.subst z u₁ = Form.eq (.add t u₁) (.add t u₁) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₁ hmem.1,
          term_subst_of_not_mem u₁ z u₁ hmem.2]
  have hpu2 : p.subst z u₂ = Form.eq (.add t u₁) (.add t u₂) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₂ hmem.1,
          term_subst_of_not_mem u₁ z u₂ hmem.2]
  rw [hpu1, hpu2] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl _)

theorem congr_add {t₁ t₂ u₁ u₂ : Term} (ht : Derives (.eq t₁ t₂)) (hu : Derives (.eq u₁ u₂)) :
    Derives (.eq (.add t₁ u₁) (.add t₂ u₂)) :=
  eq_trans (congr_add_left u₁ ht) (congr_add_right t₂ hu)

theorem congr_mul_left {t₁ t₂ : Term} (u : Term) (h : Derives (.eq t₁ t₂)) :
    Derives (.eq (.mul t₁ u) (.mul t₂ u)) := by
  let z := freshVar (t₁.vars ++ u.vars)
  have hmem := freshVar_not_mem (t₁.vars ++ u.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := Form.eq (.mul t₁ u) (.mul (.var z) u)
  have hsub := Derives.eqSubst z t₁ t₂ p trivial trivial
  have hpt1 : p.subst z t₁ = Form.eq (.mul t₁ u) (.mul t₁ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t₁ z t₁ hmem.1,
          term_subst_of_not_mem u z t₁ hmem.2]
  have hpt2 : p.subst z t₂ = Form.eq (.mul t₁ u) (.mul t₂ u) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t₁ z t₂ hmem.1,
          term_subst_of_not_mem u z t₂ hmem.2]
  rw [hpt1, hpt2] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl _)

theorem congr_mul_right (t : Term) {u₁ u₂ : Term} (h : Derives (.eq u₁ u₂)) :
    Derives (.eq (.mul t u₁) (.mul t u₂)) := by
  let z := freshVar (t.vars ++ u₁.vars)
  have hmem := freshVar_not_mem (t.vars ++ u₁.vars)
  simp only [List.mem_append, not_or] at hmem
  let p := Form.eq (.mul t u₁) (.mul t (.var z))
  have hsub := Derives.eqSubst z u₁ u₂ p trivial trivial
  have hpu1 : p.subst z u₁ = Form.eq (.mul t u₁) (.mul t u₁) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₁ hmem.1,
          term_subst_of_not_mem u₁ z u₁ hmem.2]
  have hpu2 : p.subst z u₂ = Form.eq (.mul t u₁) (.mul t u₂) := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₂ hmem.1,
          term_subst_of_not_mem u₁ z u₂ hmem.2]
  rw [hpu1, hpu2] at hsub
  exact Derives.mp (Derives.mp hsub h) (Derives.eqRefl _)

theorem congr_mul {t₁ t₂ u₁ u₂ : Term} (ht : Derives (.eq t₁ t₂)) (hu : Derives (.eq u₁ u₂)) :
    Derives (.eq (.mul t₁ u₁) (.mul t₂ u₂)) :=
  eq_trans (congr_mul_left u₁ ht) (congr_mul_right t₂ hu)

theorem lt_rw_left {t₁ t₂ : Term} (u : Term) (ht : Derives (.eq t₁ t₂)) :
    Derives (.imp (.lt t₁ u) (.lt t₂ u)) := by
  let z := freshVar u.vars
  have hz : z ∉ u.vars := freshVar_not_mem u.vars
  let p := Form.lt (.var z) u
  have hsub := Derives.eqSubst z t₁ t₂ p trivial trivial
  have hp1 : p.subst z t₁ = Form.lt t₁ u := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem u z t₁ hz]
  have hp2 : p.subst z t₂ = Form.lt t₂ u := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem u z t₂ hz]
  rw [hp1, hp2] at hsub
  exact Derives.mp hsub ht

theorem lt_rw_right (t : Term) {u₁ u₂ : Term} (hu : Derives (.eq u₁ u₂)) :
    Derives (.imp (.lt t u₁) (.lt t u₂)) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.lt t (.var z)
  have hsub := Derives.eqSubst z u₁ u₂ p trivial trivial
  have hp1 : p.subst z u₁ = Form.lt t u₁ := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₁ hz]
  have hp2 : p.subst z u₂ = Form.lt t u₂ := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u₂ hz]
  rw [hp1, hp2] at hsub
  exact Derives.mp hsub hu

/-! ### Closed Numeral Arithmetic & Elementary PA Induction Lemmas -/

theorem num_add (m n : Nat) :
    Derives (.eq (.add (.num m) (.num n)) (.num (m + n))) := by
  induction n with
  | zero => exact Derives.pa3 (.num m)
  | succ n ih =>
    exact eq_trans (Derives.pa4 (.num m) (.num n)) (congr_succ ih)

theorem num_mul (m n : Nat) :
    Derives (.eq (.mul (.num m) (.num n)) (.num (m * n))) := by
  induction n with
  | zero => exact Derives.pa5 (.num m)
  | succ n ih =>
    have h1 := Derives.pa6 (.num m) (.num n)
    have h2 := congr_add_left (.num m) ih
    have h3 := num_add (m * n) m
    have hm : m * n + m = m * (n + 1) := by rw [Nat.mul_succ]
    rw [hm] at h3
    exact eq_trans h1 (eq_trans h2 h3)

theorem closed_term_eval (t : Term) (ht : t.vars = []) :
    Derives (.eq t (.num (t.eval env0))) := by
  induction t with
  | var i => simp [Term.vars] at ht
  | zero => exact Derives.eqRefl .zero
  | succ t ih =>
    simp only [Term.vars] at ht
    exact congr_succ (ih ht)
  | add t u iht ihu =>
    have htu : t.vars = [] ∧ u.vars = [] := List.append_eq_nil_iff.mp ht
    exact eq_trans (congr_add (iht htu.1) (ihu htu.2)) (num_add _ _)
  | mul t u iht ihu =>
    have htu : t.vars = [] ∧ u.vars = [] := List.append_eq_nil_iff.mp ht
    exact eq_trans (congr_mul (iht htu.1) (ihu htu.2)) (num_mul _ _)

theorem lt_succ_self (t : Term) : Derives (.lt t (.succ t)) :=
  Derives.mp (iff_mpr (Derives.ltSucc t t)) (or_inr (Derives.eqRefl t))

theorem lt_succ_of_lt {t u : Term} (h : Derives (.lt t u)) : Derives (.lt t (.succ u)) :=
  Derives.mp (iff_mpr (Derives.ltSucc t u)) (or_inl h)

theorem num_lt {m n : Nat} (h : m < n) : Derives (.lt (.num m) (.num n)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases heq : m = n
    · subst heq; exact lt_succ_self (.num m)
    · exact lt_succ_of_lt (ih (by omega))

theorem derives_closed_eq {t u : Term} (ht : t.vars = []) (hu : u.vars = [])
    (heq : t.eval env0 = u.eval env0) : Derives (.eq t u) := by
  have h1 := closed_term_eval t ht
  have h2 := closed_term_eval u hu
  rw [← heq] at h2
  exact eq_trans h1 (eq_symm h2)

theorem derives_closed_lt {t u : Term} (ht : t.vars = []) (hu : u.vars = [])
    (hlt : t.eval env0 < u.eval env0) : Derives (.lt t u) := by
  have h1 := eq_symm (closed_term_eval t ht)
  have h2 := eq_symm (closed_term_eval u hu)
  have hn := num_lt hlt
  exact Derives.mp (lt_rw_right t h2) (Derives.mp (lt_rw_left (.num (u.eval env0)) h1) hn)

theorem zero_lt_succ (t : Term) : Derives (.lt .zero (.succ t)) := by
  let p := Form.lt .zero (.succ (.var 0))
  have hbase : Derives (p.subst 0 .zero) := lt_succ_self .zero
  have hstep : Derives (.imp p (p.subst 0 (.succ (.var 0)))) :=
    imp_syl (or_inl_imp p (.eq .zero (.succ (.var 0))))
            (iff_mpr (Derives.ltSucc .zero (.succ (.var 0))))
  have hall : Derives (.all 0 p) :=
    Derives.mp (Derives.mp (Derives.ind 0 p trivial trivial) hbase) (Derives.gen 0 hstep)
  exact Derives.mp (Derives.allElim 0 t p trivial) hall

theorem one_lt_succ_succ (t : Term) : Derives (.lt (.num 1) (.succ (.succ t))) := by
  let p := Form.lt (.num 1) (.succ (.succ (.var 0)))
  have hbase : Derives (p.subst 0 .zero) := lt_succ_self (.num 1)
  have hstep : Derives (.imp p (p.subst 0 (.succ (.var 0)))) :=
    imp_syl (or_inl_imp p (.eq (.num 1) (.succ (.succ (.var 0)))))
            (iff_mpr (Derives.ltSucc (.num 1) (.succ (.succ (.var 0)))))
  have hall : Derives (.all 0 p) :=
    Derives.mp (Derives.mp (Derives.ind 0 p trivial trivial) hbase) (Derives.gen 0 hstep)
  exact Derives.mp (Derives.allElim 0 t p trivial) hall

theorem zero_add (t : Term) : Derives (.eq (.add .zero t) t) := by
  let p := Form.eq (.add .zero (.var 0)) (.var 0)
  have hbase : Derives (p.subst 0 .zero) := Derives.pa3 .zero
  have hstep : Derives (.imp p (p.subst 0 (.succ (.var 0)))) := by
    change Derives (.imp (.eq (.add .zero (.var 0)) (.var 0))
                         (.eq (.add .zero (.succ (.var 0))) (.succ (.var 0))))
    have hpa4 := Derives.pa4 .zero (.var 0)
    let q := Form.eq (.add .zero (.succ (.var 0))) (.succ (.var 1))
    have hsub := Derives.eqSubst 1 (.add .zero (.var 0)) (.var 0) q trivial trivial
    exact imp_mp_ctx hsub (Derives.mp (Derives.k1 _ _) hpa4)
  have hall : Derives (.all 0 p) :=
    Derives.mp (Derives.mp (Derives.ind 0 p trivial trivial) hbase) (Derives.gen 0 hstep)
  exact Derives.mp (Derives.allElim 0 t p trivial) hall

theorem succ_add (t u : Term) : Derives (.eq (.add (.succ t) u) (.succ (.add t u))) := by
  let x := freshVar t.vars
  have hx : x ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq (.add (.succ t) (.var x)) (.succ (.add t (.var x)))
  have hbase : Derives (p.subst x .zero) := by
    simp only [p, Form.subst, Term.subst, ite_true, term_subst_of_not_mem t x .zero hx]
    exact eq_trans (Derives.pa3 (.succ t)) (congr_succ (eq_symm (Derives.pa3 t)))
  have hstep : Derives (.imp p (p.subst x (.succ (.var x)))) := by
    simp only [p, Form.subst, Term.subst, ite_true,
               term_subst_of_not_mem t x (.succ (.var x)) hx]
    have h1 := Derives.pa4 (.succ t) (.var x)
    have h2 := congr_succ (eq_symm (Derives.pa4 t (.var x)))
    let z := freshVar (t.vars ++ [x])
    have hz : z ∉ t.vars ∧ z ≠ x := by
      have h := freshVar_not_mem (t.vars ++ [x])
      simpa only [z, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] using h
    have hxz : x ≠ z := Ne.symm hz.2
    let q := Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.var z))
    have hsub := Derives.eqSubst z (.add (.succ t) (.var x)) (.succ (.add t (.var x))) q trivial trivial
    have hq1 : q.subst z (.add (.succ t) (.var x)) =
               Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.add (.succ t) (.var x))) := by
      simp [q, Form.subst, Term.subst, term_subst_of_not_mem t z _ hz.1, hxz]
    have hq2 : q.subst z (.succ (.add t (.var x))) =
               Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.succ (.add t (.var x)))) := by
      simp [q, Form.subst, Term.subst, term_subst_of_not_mem t z _ hz.1, hxz]
    rw [hq1, hq2] at hsub
    have hmid : Derives (.imp (.eq (.add (.succ t) (.var x)) (.succ (.add t (.var x))))
                              (.eq (.add (.succ t) (.succ (.var x))) (.succ (.succ (.add t (.var x)))))) :=
      imp_mp_ctx hsub (Derives.mp (Derives.k1 _ _) h1)
    let r := Form.eq (.add (.succ t) (.succ (.var x))) (.var z)
    have hrsub := Derives.eqSubst z (.succ (.succ (.add t (.var x)))) (.succ (.add t (.succ (.var x)))) r trivial trivial
    have hr1 : r.subst z (.succ (.succ (.add t (.var x)))) =
               Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.succ (.add t (.var x)))) := by
      simp [r, Form.subst, Term.subst, term_subst_of_not_mem t z _ hz.1, hxz]
    have hr2 : r.subst z (.succ (.add t (.succ (.var x)))) =
               Form.eq (.add (.succ t) (.succ (.var x))) (.succ (.add t (.succ (.var x)))) := by
      simp [r, Form.subst, Term.subst, term_subst_of_not_mem t z _ hz.1, hxz]
    rw [hr1, hr2] at hrsub
    exact imp_syl hmid (Derives.mp hrsub h2)
  have hall : Derives (.all x p) :=
    Derives.mp (Derives.mp (Derives.ind x p trivial trivial) hbase) (Derives.gen x hstep)
  have helim := Derives.mp (Derives.allElim x u p trivial) hall
  simpa [p, Form.subst, Term.subst, term_subst_of_not_mem t x u hx] using helim

theorem zero_mul (t : Term) : Derives (.eq (.mul .zero t) .zero) := by
  let p := Form.eq (.mul .zero (.var 0)) .zero
  have hbase : Derives (p.subst 0 .zero) := Derives.pa5 .zero
  have hstep : Derives (.imp p (p.subst 0 (.succ (.var 0)))) := by
    change Derives (.imp (.eq (.mul .zero (.var 0)) .zero)
                         (.eq (.mul .zero (.succ (.var 0))) .zero))
    have h1 := eq_trans (Derives.pa6 .zero (.var 0)) (Derives.pa3 (.mul .zero (.var 0)))
    let q := Form.eq (.mul .zero (.succ (.var 0))) (.var 1)
    have hsub := Derives.eqSubst 1 (.mul .zero (.var 0)) .zero q trivial trivial
    exact imp_mp_ctx hsub (Derives.mp (Derives.k1 _ _) h1)
  have hall : Derives (.all 0 p) :=
    Derives.mp (Derives.mp (Derives.ind 0 p trivial trivial) hbase) (Derives.gen 0 hstep)
  exact Derives.mp (Derives.allElim 0 t p trivial) hall

/-! ## 4. General Closed-Σ₁ Completeness in `Spec.PA.Derives` -/

theorem bAll_num_open (x : Nat) (K : Nat) (p : Form)
    (hp : ∀ v < K, Derives (p.subst x (.num v))) :
    Derives (.imp (.lt (.var x) (.num K)) p) := by
  induction K with
  | zero =>
    exact Derives.mp (ex_falso (.lt (.var x) .zero) p) (Derives.ltZero (.var x))
  | succ K ih =>
    have hltK : Derives (.imp (.lt (.var x) (.num K)) p) :=
      ih (fun v hv => hp v (by omega))
    have hK : Derives (p.subst x (.num K)) := hp K (Nat.lt_succ_self K)
    have hsub := Derives.eqSubst x (.num K) (.var x) p
      (safeSubst_of_vars_nil x (vars_num K) p) (safeSubst_var_self x p)
    rw [form_subst_var_self p x] at hsub
    have hsym_imp : Derives (.imp (.eq (.var x) (.num K)) (.eq (.num K) (.var x))) := by
      let z := freshVar [x]
      have hz : z ≠ x := fun h => freshVar_not_mem [x] (by simp [z, h])
      let q := Form.eq (.var z) (.var x)
      have hs := Derives.eqSubst z (.var x) (.num K) q trivial trivial
      have hq1 : q.subst z (.var x) = Form.eq (.var x) (.var x) := by
        simp [q, Form.subst, Term.subst, hz.symm]
      have hq2 : q.subst z (.num K) = Form.eq (.num K) (.var x) := by
        simp [q, Form.subst, Term.subst, hz.symm]
      rw [hq1, hq2] at hs
      exact imp_mp_ctx hs (Derives.mp (Derives.k1 _ _) (Derives.eqRefl (.var x)))
    have heqK : Derives (.imp (.eq (.var x) (.num K)) p) :=
      imp_mp_ctx (imp_syl hsym_imp hsub) (Derives.mp (Derives.k1 _ _) hK)
    exact imp_syl (iff_mp (Derives.ltSucc (.var x) (.num K))) (or_elim hltK heqK)

theorem derives_bAll_closed {x : Nat} {bnd : Term} {p : Form}
    (hb : bnd.vars = []) (hp : ∀ v < bnd.eval env0, Derives (p.subst x (.num v))) :
    Derives (.bAll x bnd p) := by
  have heq := closed_term_eval bnd hb
  have hrw := lt_rw_right (.var x) heq
  have hopen := bAll_num_open x (bnd.eval env0) p hp
  exact Derives.gen x (imp_syl hrw hopen)

theorem derives_bEx_closed {x : Nat} {bnd : Term} {p : Form}
    (hb : bnd.vars = []) {v : Nat} (hv : v < bnd.eval env0)
    (hp : Derives (p.subst x (.num v))) :
    Derives (.bEx x bnd p) := by
  have hlt : Derives (.lt (.num v) bnd) := by
    have heval : (Term.num v).eval env0 < bnd.eval env0 := by rw [eval_num]; exact hv
    exact derives_closed_lt (vars_num v) hb heval
  have hand : Derives (.and (.lt (.num v) bnd) (p.subst x (.num v))) := and_intro hlt hp
  have hbnd_sub : bnd.subst x (.num v) = bnd := by
    apply term_subst_of_not_mem
    rw [hb]; simp
  have hsub_eq : (Form.and (.lt (.var x) bnd) p).subst x (.num v) =
                 Form.and (.lt (.num v) bnd) (p.subst x (.num v)) := by
    simp [Form.and, Form.subst, Term.subst, hbnd_sub]
  rw [← hsub_eq] at hand
  exact ex_intro (safeSubst_of_vars_nil x (vars_num v) _) hand

inductive PosForm where
  | top  : PosForm
  | bot  : PosForm
  | eq   : Term → Term → PosForm
  | lt   : Term → Term → PosForm
  | and  : PosForm → PosForm → PosForm
  | or   : PosForm → PosForm → PosForm
  | bEx  : Nat → Term → PosForm → PosForm
  | bAll : Nat → Term → PosForm → PosForm
  | ex   : Nat → PosForm → PosForm

def PosForm.toForm : PosForm → Form
  | .top        => .top
  | .bot        => .bot
  | .eq t u     => .eq t u
  | .lt t u     => .lt t u
  | .and p q    => .and p.toForm q.toForm
  | .or p q     => .or p.toForm q.toForm
  | .bEx x b p  => .bEx x b p.toForm
  | .bAll x b p => .bAll x b p.toForm
  | .ex x p     => .ex x p.toForm

def PosForm.size : PosForm → Nat
  | .top        => 1
  | .bot        => 1
  | .eq _ _     => 1
  | .lt _ _     => 1
  | .and p q    => 1 + p.size + q.size
  | .or p q     => 1 + p.size + q.size
  | .bEx _ _ p  => 1 + p.size
  | .bAll _ _ p => 1 + p.size
  | .ex _ p     => 1 + p.size

def PosForm.subst (P : PosForm) (x : Nat) (s : Term) : PosForm :=
  match P with
  | .top        => .top
  | .bot        => .bot
  | .eq t u     => .eq (t.subst x s) (u.subst x s)
  | .lt t u     => .lt (t.subst x s) (u.subst x s)
  | .and p q    => .and (p.subst x s) (q.subst x s)
  | .or p q     => .or (p.subst x s) (q.subst x s)
  | .bEx y b p  => if y = x then .bEx y b p else .bEx y (b.subst x s) (p.subst x s)
  | .bAll y b p => if y = x then .bAll y b p else .bAll y (b.subst x s) (p.subst x s)
  | .ex y p     => if y = x then .ex y p else .ex y (p.subst x s)

@[simp] theorem PosForm.size_subst (P : PosForm) (x : Nat) (s : Term) :
    (P.subst x s).size = P.size := by
  induction P with
  | top | bot | eq _ _ | lt _ _ => rfl
  | and p q ihp ihq => simp [PosForm.subst, PosForm.size, ihp, ihq]
  | or p q ihp ihq => simp [PosForm.subst, PosForm.size, ihp, ihq]
  | bEx y b p ih => by_cases h : y = x <;> simp [PosForm.subst, PosForm.size, h, ih]
  | bAll y b p ih => by_cases h : y = x <;> simp [PosForm.subst, PosForm.size, h, ih]
  | ex y p ih => by_cases h : y = x <;> simp [PosForm.subst, PosForm.size, h, ih]

theorem PosForm.toForm_subst (P : PosForm) (x : Nat) (s : Term) :
    (P.subst x s).toForm = P.toForm.subst x s := by
  induction P with
  | top => rfl
  | bot => rfl
  | eq t u => rfl
  | lt t u => rfl
  | and p q ihp ihq => simp [PosForm.subst, PosForm.toForm, Form.and, Form.subst, ihp, ihq]
  | or p q ihp ihq => simp [PosForm.subst, PosForm.toForm, Form.or, Form.subst, ihp, ihq]
  | bEx y b p ih =>
    by_cases h : y = x
    · simp [PosForm.subst, PosForm.toForm, Form.bEx, Form.ex, Form.subst, h]
    · simp [PosForm.subst, PosForm.toForm, Form.bEx, Form.ex, Form.and, Form.subst, Term.subst, h, ih]
  | bAll y b p ih =>
    by_cases h : y = x
    · simp [PosForm.subst, PosForm.toForm, Form.bAll, Form.subst, h]
    · simp [PosForm.subst, PosForm.toForm, Form.bAll, Form.subst, Term.subst, h, ih]
  | ex y p ih =>
    by_cases h : y = x <;> simp [PosForm.subst, PosForm.toForm, Form.ex, Form.subst, h, ih]

def PosForm.WellScoped : PosForm → Prop
  | .top        => True
  | .bot        => True
  | .eq _ _     => True
  | .lt _ _     => True
  | .and p q    => p.WellScoped ∧ q.WellScoped
  | .or p q     => p.WellScoped ∧ q.WellScoped
  | .bEx y b p  => y ∉ b.vars ∧ p.WellScoped
  | .bAll y b p => y ∉ b.vars ∧ p.WellScoped
  | .ex _ p     => p.WellScoped

theorem term_vars_subst_closed (t : Term) (x : Nat) {s : Term} (hs : s.vars = []) :
    ∀ v ∈ (t.subst x s).vars, v ∈ t.vars ∧ v ≠ x := by
  induction t with
  | var j =>
    intro v hv
    by_cases hj : j = x
    · simp [Term.subst, hj, hs] at hv
    · simp only [Term.subst, ite_eq_right hj, Term.vars, List.mem_cons, List.not_mem_nil, or_false] at hv
      subst hv
      exact ⟨by simp [Term.vars], hj⟩
  | zero => intro _ hv; cases hv
  | succ t ih => exact ih
  | add t u iht ihu =>
    intro v hv
    simp only [Term.subst, Term.vars, List.mem_append] at hv
    rcases hv with hvt | hvu
    · exact ⟨List.mem_append_left _ (iht v hvt).1, (iht v hvt).2⟩
    · exact ⟨List.mem_append_right _ (ihu v hvu).1, (ihu v hvu).2⟩
  | mul t u iht ihu =>
    intro v hv
    simp only [Term.subst, Term.vars, List.mem_append] at hv
    rcases hv with hvt | hvu
    · exact ⟨List.mem_append_left _ (iht v hvt).1, (iht v hvt).2⟩
    · exact ⟨List.mem_append_right _ (ihu v hvu).1, (ihu v hvu).2⟩

theorem PosForm.wellScoped_subst (P : PosForm) (x : Nat) {s : Term} (hs : s.vars = [])
    (hw : P.WellScoped) : (P.subst x s).WellScoped := by
  induction P with
  | top | bot | eq _ _ | lt _ _ => trivial
  | and p q ihp ihq => exact ⟨ihp hw.1, ihq hw.2⟩
  | or p q ihp ihq => exact ⟨ihp hw.1, ihq hw.2⟩
  | bEx y b p ih =>
    by_cases h : y = x
    · simpa [PosForm.subst, h] using hw
    · simp only [PosForm.subst, ite_eq_right h, PosForm.WellScoped]
      refine ⟨fun hm => hw.1 (term_vars_subst_closed b x hs y hm).1, ih hw.2⟩
  | bAll y b p ih =>
    by_cases h : y = x
    · simpa [PosForm.subst, h] using hw
    · simp only [PosForm.subst, ite_eq_right h, PosForm.WellScoped]
      refine ⟨fun hm => hw.1 (term_vars_subst_closed b x hs y hm).1, ih hw.2⟩
  | ex y p ih =>
    by_cases h : y = x
    · simpa [PosForm.subst, h] using hw
    · simpa [PosForm.subst, h, PosForm.WellScoped] using ih hw

theorem freeVars_subst_closed (p : Form) (x : Nat) {s : Term} (hs : s.vars = []) :
    ∀ v ∈ (p.subst x s).freeVars, v ∈ p.freeVars ∧ v ≠ x := by
  induction p with
  | eq t u =>
    intro v hv
    simp only [Form.subst, Form.freeVars, List.mem_append] at hv
    rcases hv with hvt | hvu
    · exact ⟨List.mem_append_left _ (term_vars_subst_closed t x hs v hvt).1,
             (term_vars_subst_closed t x hs v hvt).2⟩
    · exact ⟨List.mem_append_right _ (term_vars_subst_closed u x hs v hvu).1,
             (term_vars_subst_closed u x hs v hvu).2⟩
  | lt t u =>
    intro v hv
    simp only [Form.subst, Form.freeVars, List.mem_append] at hv
    rcases hv with hvt | hvu
    · exact ⟨List.mem_append_left _ (term_vars_subst_closed t x hs v hvt).1,
             (term_vars_subst_closed t x hs v hvt).2⟩
    · exact ⟨List.mem_append_right _ (term_vars_subst_closed u x hs v hvu).1,
             (term_vars_subst_closed u x hs v hvu).2⟩
  | imp p q ihp ihq =>
    intro v hv
    simp only [Form.subst, Form.freeVars, List.mem_append] at hv
    rcases hv with hvp | hvq
    · exact ⟨List.mem_append_left _ (ihp v hvp).1, (ihp v hvp).2⟩
    · exact ⟨List.mem_append_right _ (ihq v hvq).1, (ihq v hvq).2⟩
  | neg p ih => exact ih
  | all y p ih =>
    intro v hv
    by_cases hy : y = x
    · subst hy
      simp only [Form.subst, ite_true, Form.freeVars, List.mem_filter, bne_iff_ne] at hv
      exact ⟨by simp [Form.freeVars, List.mem_filter, bne_iff_ne, hv.1, hv.2], hv.2⟩
    · simp only [Form.subst, ite_eq_right hy, Form.freeVars, List.mem_filter, bne_iff_ne] at hv
      have hp := ih v hv.1
      exact ⟨by simp [Form.freeVars, List.mem_filter, bne_iff_ne, hp.1, hv.2], hp.2⟩

theorem subst_closed_of_subset_singleton {p : Form} {x : Nat} {s : Term}
    (hs : s.vars = []) (hp : ∀ v ∈ p.freeVars, v = x) :
    (p.subst x s).freeVars = [] := by
  cases hfv : (p.subst x s).freeVars with
  | nil => rfl
  | cons v vs =>
    have hmem : v ∈ (p.subst x s).freeVars := by rw [hfv]; exact .head _
    obtain ⟨hvp, hne⟩ := freeVars_subst_closed p x hs v hmem
    exact False.elim (hne (hp v hvp))

theorem PosForm.sigma1_complete (P : PosForm)
    (hcl : P.toForm.freeVars = []) (hw : P.WellScoped)
    (htrue : P.toForm.holds env0) : Derives P.toForm := by
  match P with
  | .top => exact Derives.eqRefl .zero
  | .bot =>
    rw [PosForm.toForm, bot_holds] at htrue
    exact False.elim htrue
  | .eq t u =>
    have htu : t.vars = [] ∧ u.vars = [] := List.append_eq_nil_iff.mp hcl
    exact derives_closed_eq htu.1 htu.2 htrue
  | .lt t u =>
    have htu : t.vars = [] ∧ u.vars = [] := List.append_eq_nil_iff.mp hcl
    exact derives_closed_lt htu.1 htu.2 htrue
  | .and p q =>
    simp only [PosForm.toForm, Form.and, Form.freeVars, List.append_eq_nil_iff] at hcl
    rw [PosForm.toForm, and_holds] at htrue
    exact and_intro (PosForm.sigma1_complete p hcl.1 hw.1 htrue.1)
                    (PosForm.sigma1_complete q hcl.2 hw.2 htrue.2)
  | .or p q =>
    simp only [PosForm.toForm, Form.or, Form.freeVars, List.append_eq_nil_iff] at hcl
    rw [PosForm.toForm, or_holds] at htrue
    rcases htrue with hp | hq
    · exact or_inl (PosForm.sigma1_complete p hcl.1 hw.1 hp)
    · exact or_inr (PosForm.sigma1_complete q hcl.2 hw.2 hq)
  | .ex x p =>
    rw [PosForm.toForm, ex_holds] at htrue
    obtain ⟨v, hv⟩ := htrue
    have hsub_cl : (p.subst x (.num v)).toForm.freeVars = [] := by
      rw [PosForm.toForm_subst]
      apply subst_closed_of_subset_singleton (vars_num v)
      intro w hw
      by_cases hwx : w = x
      · exact hwx
      · have hmem : w ∈ (Form.ex x p.toForm).freeVars := by
          simp [Form.ex, Form.freeVars, List.mem_filter, hw, bne_iff_ne, hwx]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    have hsub_true : (p.subst x (.num v)).toForm.holds env0 := by
      rw [PosForm.toForm_subst]
      apply (holds_subst p.toForm x (.num v) (safeSubst_of_vars_nil x (vars_num v) _) env0).mpr
      simpa [eval_num] using hv
    have ih := PosForm.sigma1_complete (p.subst x (.num v)) hsub_cl
                 (PosForm.wellScoped_subst p x (vars_num v) hw) hsub_true
    rw [PosForm.toForm_subst] at ih
    exact ex_intro (safeSubst_of_vars_nil x (vars_num v) _) ih
  | .bEx x bnd p =>
    obtain ⟨hxb, hwp⟩ := hw
    have hbnd_cl : bnd.vars = [] := by
      cases hbv : bnd.vars with
      | nil => rfl
      | cons w ws =>
        have hw_mem : w ∈ bnd.vars := by rw [hbv]; exact .head _
        have hne : w ≠ x := fun h => hxb (h ▸ hw_mem)
        have hmem : w ∈ (Form.bEx x bnd p.toForm).freeVars := by
          simp [Form.bEx, Form.ex, Form.and, Form.freeVars, List.mem_filter,
                List.mem_append, hw_mem, bne_iff_ne, hne]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    rw [PosForm.toForm, bEx_holds env0 x bnd p.toForm hxb] at htrue
    obtain ⟨v, hvlt, hv⟩ := htrue
    have hsub_cl : (p.subst x (.num v)).toForm.freeVars = [] := by
      rw [PosForm.toForm_subst]
      apply subst_closed_of_subset_singleton (vars_num v)
      intro w hw
      by_cases hwx : w = x
      · exact hwx
      · have hmem : w ∈ (Form.bEx x bnd p.toForm).freeVars := by
          simp [Form.bEx, Form.ex, Form.and, Form.freeVars, List.mem_filter,
                List.mem_append, hw, bne_iff_ne, hwx]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    have hsub_true : (p.subst x (.num v)).toForm.holds env0 := by
      rw [PosForm.toForm_subst]
      apply (holds_subst p.toForm x (.num v) (safeSubst_of_vars_nil x (vars_num v) _) env0).mpr
      simpa [eval_num] using hv
    have ih := PosForm.sigma1_complete (p.subst x (.num v)) hsub_cl
                 (PosForm.wellScoped_subst p x (vars_num v) hwp) hsub_true
    rw [PosForm.toForm_subst] at ih
    exact derives_bEx_closed hbnd_cl hvlt ih
  | .bAll x bnd p =>
    obtain ⟨hxb, hwp⟩ := hw
    have hbnd_cl : bnd.vars = [] := by
      cases hbv : bnd.vars with
      | nil => rfl
      | cons w ws =>
        have hw_mem : w ∈ bnd.vars := by rw [hbv]; exact .head _
        have hne : w ≠ x := fun h => hxb (h ▸ hw_mem)
        have hmem : w ∈ (Form.bAll x bnd p.toForm).freeVars := by
          simp [Form.bAll, Form.freeVars, List.mem_filter,
                List.mem_append, hw_mem, bne_iff_ne, hne]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    rw [PosForm.toForm, bAll_holds env0 x bnd p.toForm hxb] at htrue
    apply derives_bAll_closed hbnd_cl
    intro v hvlt
    have hsub_cl : (p.subst x (.num v)).toForm.freeVars = [] := by
      rw [PosForm.toForm_subst]
      apply subst_closed_of_subset_singleton (vars_num v)
      intro w hw
      by_cases hwx : w = x
      · exact hwx
      · have hmem : w ∈ (Form.bAll x bnd p.toForm).freeVars := by
          simp [Form.bAll, Form.freeVars, List.mem_filter,
                List.mem_append, hw, bne_iff_ne, hwx]
        rw [PosForm.toForm] at hcl
        rw [hcl] at hmem
        cases hmem
    have hsub_true : (p.subst x (.num v)).toForm.holds env0 := by
      rw [PosForm.toForm_subst]
      apply (holds_subst p.toForm x (.num v) (safeSubst_of_vars_nil x (vars_num v) _) env0).mpr
      simpa [eval_num] using htrue v hvlt
    have ih := PosForm.sigma1_complete (p.subst x (.num v)) hsub_cl
                 (PosForm.wellScoped_subst p x (vars_num v) hwp) hsub_true
    rwa [PosForm.toForm_subst] at ih
termination_by P.size
decreasing_by all_goals (simp [PosForm.size]; try omega)


end PALogic.PAControls

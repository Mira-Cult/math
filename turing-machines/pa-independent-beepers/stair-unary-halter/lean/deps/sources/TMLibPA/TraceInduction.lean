import TMLibPA.TraceWitness

/-! Actual Hilbert derivations for induction in a fixed open certificate
context. The induction counter may not occur free in that context;
in particular a finite halt clock cannot also be the changing counter. -/
namespace TMLibPA.TraceInduction

open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.TraceWitness
set_option autoImplicit false

theorem all_ctx (x : Nat) {g p : Form} (fresh : x ∉ g.freeVars)
    (h : Derives (.imp g p)) : Derives (.imp g (.all x p)) :=
  imp_syl (Derives.allVacuous x g fresh)
    (Derives.mp (Derives.allDist x g p) (Derives.gen x h))

theorem ex_close (x : Nat) {a b : Form} (fresh : x ∉ b.freeVars)
    (h : Derives (.imp a b)) : Derives (.imp (.ex x a) b) := by
  have hf : x ∉ (Form.neg b).freeVars := fresh
  exact imp_syl (contrapos (all_ctx x hf (contrapos h))) (dne _)

theorem context_induction (x : Nat) {g p : Form} (fresh : x ∉ g.freeVars)
    (atZero : SafeSubst x .zero p) (atSucc : SafeSubst x (.succ (.var x)) p)
    (base : Derives (.imp g (p.subst x .zero)))
    (advance : Derives (.imp g (.imp p (p.subst x (.succ (.var x)))))) :
    Derives (.imp g (.all x p)) := by
  have ax : Derives (.imp g (inductionAx x p)) :=
    Derives.mp (Derives.k1 _ _) (Derives.ind x p atZero atSucc)
  exact imp_mp_ctx (imp_mp_ctx ax base) (all_ctx x fresh advance)

theorem form_subst_of_not_free (x : Nat) (t : Term) (p : Form)
    (fresh : x ∉ p.freeVars) : p.subst x t = p := by
  induction p with
  | eq a b =>
    simp only [Form.freeVars, List.mem_append, not_or] at fresh
    simp [Form.subst,term_subst_of_not_mem _ _ _ fresh.1,term_subst_of_not_mem _ _ _ fresh.2]
  | lt a b =>
    simp only [Form.freeVars, List.mem_append, not_or] at fresh
    simp [Form.subst,term_subst_of_not_mem _ _ _ fresh.1,term_subst_of_not_mem _ _ _ fresh.2]
  | imp p q hp hq =>
    simp only [Form.freeVars, List.mem_append, not_or] at fresh
    simp [Form.subst,hp fresh.1,hq fresh.2]
  | neg p hp => simp [Form.subst,hp fresh]
  | all y p hp =>
    by_cases e : y = x
    · simp [Form.subst,e]
    · have hf : x ∉ p.freeVars := fun h => fresh (by simp [Form.freeVars,h,Ne.symm e])
      simp [Form.subst,e,hp hf]

private theorem false_ctx {g a b : Form} (ha : Derives (.imp g a))
    (hn : Derives (.imp g (.neg a))) : Derives (.imp g b) :=
  imp_mp_ctx (imp_syl hn (ex_falso _ _)) ha


private theorem or_ctx {g a b r : Form}
    (cases : Derives (.imp g (.or a b)))
    (ha : Derives (.imp g (.imp a r))) (hb : Derives (.imp g (.imp b r))) :
    Derives (.imp g r) :=
  imp_mp_ctx (imp_swap (or_elim (imp_swap ha) (imp_swap hb))) cases

theorem preComp (c : Form) {a b : Form} (ab : Derives (.imp a b)) :
    Derives (.imp (.imp b c) (.imp a c)) :=
  Derives.mp (imp_swap (imp_syl (Derives.k1 (.imp b c) a) (Derives.k2 a b c))) ab

theorem postComp (a : Form) {b c : Form} (bc : Derives (.imp b c)) :
    Derives (.imp (.imp a b) (.imp a c)) :=
  Derives.mp (Derives.k2 a b c) (Derives.mp (Derives.k1 (.imp b c) a) bc)

private theorem contraRule (a b : Form) :
    Derives (.imp (.imp a b) (.imp (.neg b) (.neg a))) :=
  imp_syl (imp_syl (postComp a (dni b)) (preComp (.neg (.neg b)) (dne a)))
    (Derives.k3 (.neg b) (.neg a))

theorem and_curry (a b : Form) : Derives (.imp a (.imp b (.and a b))) :=
  imp_syl (imp_syl (imp_swap (imp_id (.imp a (.neg b))))
    (contraRule (.imp a (.neg b)) (.neg b))) (preComp (.and a b) (dni b))

/-- Insert an antecedent into a fixed conjunction, then discharge it. -/
theorem discharge_and {a b p : Form} (h : Derives (.imp (.and a b) p)) :
    Derives (.imp a (.imp b p)) :=
  imp_syl (and_curry a b) (postComp b h)

theorem eq_symm_imp (t u : Term) : Derives (.imp (.eq t u) (.eq u t)) := by
  let z := freshVar t.vars
  have hz : z ∉ t.vars := freshVar_not_mem t.vars
  let p := Form.eq (.var z) t
  have hsub := Derives.eqSubst z t u p trivial trivial
  have hpt : p.subst z t = Form.eq t t := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z t hz]
  have hpu : p.subst z u = Form.eq u t := by
    simp [p, Form.subst, Term.subst, term_subst_of_not_mem t z u hz]
  rw [hpt,hpu] at hsub
  exact imp_mp_ctx hsub (Derives.mp (Derives.k1 _ _) (Derives.eqRefl t))

/-- Strong induction derived in the object theory, not a use of Lean's
standard-model validity to discharge an object arithmetic premise.
`slot` names the quantified predecessor variable, `counter` the successor
induction variable. The output is intentionally at the counter name. -/
theorem strong_induction (slot counter : Nat) (g p : Form)
    (ne : slot ≠ counter) (fixedS : slot ∉ g.freeVars) (fixedC : counter ∉ g.freeVars)
    (par : counter ∉ p.freeVars) (safeP : SafeSubst slot (.var counter) p)
    (ss : SafeSubst counter (.succ (.var counter)) (.bAll slot (.var counter) p))
    (advance : Derives (.imp g (.imp (.bAll slot (.var counter) p)
      (p.subst slot (.var counter))))) :
    Derives (.imp g (.all counter (p.subst slot (.var counter)))) := by
  let pred := Form.bAll slot (.var counter) p
  let context := Form.and g pred
  let c := Term.var counter
  let s := Term.var slot
  have base0 : Derives (.imp g (.imp (.lt s .zero) p)) :=
    imp_syl (Derives.mp (Derives.k1 _ _) (Derives.ltZero s)) (ex_falso _ _)
  have baseSub : pred.subst counter .zero = .bAll slot .zero p := by
    simp [pred, Form.bAll, Form.subst, Term.subst, ne,
      form_subst_of_not_free _ _ _ par]
  have nextSub : pred.subst counter (.succ c) = .bAll slot (.succ c) p := by
    simp [pred, Form.bAll, Form.subst, Term.subst, ne,
      form_subst_of_not_free _ _ _ par]
  have ctxFresh : slot ∉ context.freeVars := by
    simp [context,pred,Form.and,Form.bAll,Form.freeVars,fixedS]
  have base : Derives (.imp g (pred.subst counter .zero)) := by
    rw [baseSub]
    exact all_ctx slot fixedS base0
  let now := p.subst slot c
  have curr : Derives (.imp context now) :=
    imp_mp_ctx (imp_syl (and_left _ _) advance) (and_right _ _)
  have prv : Derives (.imp context (.imp (.lt s c) p)) := by
    have elim := Derives.allElim slot s (.imp (.lt s c) p) (safeSubst_var_self _ _)
    rw [form_subst_var_self] at elim
    exact imp_syl (and_right _ _) elim
  have eqCase0 : Derives (.imp (.eq c s) (.imp now p)) := by
    have h := Derives.eqSubst slot c s p safeP (safeSubst_var_self _ _)
    simpa [now,s,form_subst_var_self] using h
  have eqCase : Derives (.imp context (.imp (.eq s c) p)) :=
    imp_syl curr (imp_swap (imp_syl (eq_symm_imp _ _) eqCase0))
  let next := Form.and context (.lt s (.succ c))
  have nextCases : Derives (.imp next (.or (.lt s c) (.eq s c))) :=
    imp_syl (and_right _ _) (iff_mp (Derives.ltSucc _ _))
  have nextP : Derives (.imp next p) :=
    or_ctx nextCases (imp_syl (and_left _ _) prv) (imp_syl (and_left _ _) eqCase)
  have packed : Derives (.imp context (.imp (.lt s (.succ c)) p)) :=
    discharge_and nextP
  have step : Derives (.imp g (.imp pred (pred.subst counter (.succ c)))) := by
    rw [nextSub]
    exact discharge_and (all_ctx slot ctxFresh packed)
  have full := context_induction counter fixedC (safeSubst_of_vars_nil _ rfl _) ss base step
  have exp : Derives (.imp g pred) := by
    exact imp_syl full (by simpa [c,form_subst_var_self] using
      (Derives.allElim counter c pred (safeSubst_var_self _ _)))
  exact all_ctx counter fixedC (imp_mp_ctx advance exp)

/-- Eliminate the six existential registers only if the client conclusion
does not mention them. A context-specific row claim must retain them. -/
theorem close_registers {w result : Form}
    (fresh : ∀ i, 2 ≤ i → i ≤ 7 → i ∉ result.freeVars)
    (h : Derives (.imp w result)) : Derives (.imp (registers w) result) :=
  ex_close 2 (fresh 2 (by decide) (by decide))
    (ex_close 3 (fresh 3 (by decide) (by decide))
      (ex_close 4 (fresh 4 (by decide) (by decide))
        (ex_close 5 (fresh 5 (by decide) (by decide))
          (ex_close 6 (fresh 6 (by decide) (by decide))
            (ex_close 7 (fresh 7 (by decide) (by decide)) h)))))

/-- Keep the certificate body, including its end event, alongside a
new invariant proved uniformly on those same retained registers. -/
theorem apply_on_registers {w result : Form} (h : Derives (.imp w result)) :
    Derives (.imp (registers w) (registers (.and w result))) :=
  register_mono (and_ctx (imp_id _) h)

end TMLibPA.TraceInduction

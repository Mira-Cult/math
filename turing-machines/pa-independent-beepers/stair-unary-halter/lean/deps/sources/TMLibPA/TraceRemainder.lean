import TMLibPA.TraceArithmetic

/-! Object-PA functionality of bounded remainder by two quotient inductions. -/
namespace TMLibPA.TraceRemainder
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.TraceWitness
open TMLibPA.TraceInduction TMLibPA.TraceOrder TMLibPA.TraceArithmetic
set_option autoImplicit false

def total (r m q : Term) : Term := .add r (.mul q m)
def range (r s m : Term) : Form := .and (.lt r m) (.lt s m)
def equality (r s m q u : Term) : Form := .eq (total r m q) (total s m u)
def functional (r s m q u : Term) : Form :=
  .imp (range r s m) (.imp (equality r s m q u) (.eq r s))

private theorem lt_subs_left (a b c : Term) :
    Derives (.imp (.eq a b) (.imp (.lt a c) (.lt b c))) := by
  let i := freshVar c.vars
  have hi : i ∉ c.vars := freshVar_not_mem c.vars
  let p := Form.lt (.var i) c
  have d := Derives.eqSubst i a b p trivial trivial
  simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using d

private theorem at_zeros (r s m : Term) : Derives (functional r s m .zero .zero) :=
  weaken _ (imp_syl (el _ (quotient_left_zero r m)) (er _ (quotient_left_zero s m)))

private theorem zero_succ (r s m p : Term) : Derives (functional r s m .zero (.succ p)) := by
  let C := Form.and (range r s m) (equality r s m .zero (.succ p))
  have L : Derives (.imp C (.lt r m)) := imp_syl (and_left _ _) (and_left _ _)
  have E : Derives (.imp C (.eq r (.add (total s m p) m))) :=
    imp_syl (and_right _ _) (imp_syl (el _ (quotient_left_zero r m))
      (er _ (quotient_left_succ s m p)))
  have below : Derives (.imp C (.lt (.add (total s m p) m) m)) :=
    imp_mp_ctx (imp_syl E (lt_subs_left _ _ _)) L
  have zero : Derives (.imp C (.lt (total s m p) .zero)) :=
    imp_syl below (imp_syl (lr _ (eq_symm (zero_add m))) (iff_mp (add_cancel_lt _ _ _)))
  exact discharge_and (imp_syl zero (Derives.mp (ex_falso _ _) (Derives.ltZero _)))

private theorem succ_zero (r s m q : Term) : Derives (functional r s m (.succ q) .zero) := by
  let C := Form.and (range r s m) (equality r s m (.succ q) .zero)
  have R : Derives (.imp C (range s r m)) :=
    and_ctx (imp_syl (and_left _ _) (and_right _ _)) (imp_syl (and_left _ _) (and_left _ _))
  have E : Derives (.imp C (equality s r m .zero (.succ q))) :=
    imp_syl (and_right _ _) (eq_symm_imp _ _)
  exact discharge_and (imp_syl (imp_mp_ctx (imp_syl R (zero_succ s r m q)) E) (eq_symm_imp _ _))

private theorem succ_succ (r s m q u : Term) :
    Derives (.imp (functional r s m q u) (functional r s m (.succ q) (.succ u))) := by
  have ce : Derives (.imp (equality r s m (.succ q) (.succ u)) (equality r s m q u)) :=
    imp_syl (el _ (quotient_left_succ r m q))
      (imp_syl (er _ (quotient_left_succ s m u)) (add_cancel_eq _ _ _))
  exact TraceInduction.postComp _ (TraceInduction.preComp _ ce)

theorem remainder_unique (r s m q u : Term) : Derives (functional r s m q u) := by
  let used := r.vars ++ s.vars ++ m.vars ++ q.vars ++ u.vars
  let i := freshVar used
  let j := freshVar (i :: used)
  have ni : i ∉ used := freshVar_not_mem _
  have nj : j ∉ i :: used := freshVar_not_mem _
  have ji : j ≠ i := fun e => nj (by simp [e])
  have nj' : j ∉ used := fun t => nj (List.mem_cons_of_mem _ t)
  have ⟨ir,is,im,_,_⟩ : i ∉ r.vars ∧ i ∉ s.vars ∧ i ∉ m.vars ∧ i ∉ q.vars ∧ i ∉ u.vars := by
    simpa [used,List.mem_append,not_or] using ni
  have ⟨jr,js,jm,jq,_⟩ : j ∉ r.vars ∧ j ∉ s.vars ∧ j ∉ m.vars ∧ j ∉ q.vars ∧ j ∉ u.vars := by
    simpa [used,List.mem_append,not_or] using nj'
  let f := functional r s m
  let pi := Term.var i
  let pj := Term.var j
  let F := fun t => Form.all j (f t pj)
  have sub1 (t v : Term) : (f pi v).subst i t = f t (v.subst i t) := by
    simp [f,functional,range,equality,total,pi,Form.and,Form.subst,Term.subst,
      term_subst_of_not_mem _ _ _ ir,term_subst_of_not_mem _ _ _ is,term_subst_of_not_mem _ _ _ im]
  have sub2 (t v : Term) : (f v pj).subst j t = f (v.subst j t) t := by
    simp [f,functional,range,equality,total,pj,Form.and,Form.subst,Term.subst,
      term_subst_of_not_mem _ _ _ jr,term_subst_of_not_mem _ _ _ js,term_subst_of_not_mem _ _ _ jm]
  have subF (t : Term) : (F pi).subst i t = F t := by
    simp [F,Form.subst,ji,sub1,Term.subst,pj]
  have sf (t : Term) (ht : j ∉ t.vars) : SafeSubst i t (F pi) := by
    simp [F,SafeSubst,ht, f,functional,range,equality,Form.and]
  have inner (v : Term) (vj : j ∉ v.vars) (g : Form) (gj : j ∉ g.freeVars)
      (h0 : Derives (.imp g (f v .zero)))
      (hS : Derives (.imp g (f v (.succ pj)))) : Derives (.imp g (F v)) := by
    have h00 : Derives (.imp g ((f v pj).subst j .zero)) := by
      rwa [sub2,term_subst_of_not_mem _ _ _ vj]
    have hs : Derives (.imp g (.imp (f v pj) ((f v pj).subst j (.succ pj)))) := by
      rw [sub2,term_subst_of_not_mem _ _ _ vj]
      exact imp_syl hS (Derives.k1 _ _)
    have safe (t : Term) : SafeSubst j t (f v pj) := by
      simp [f,functional,range,equality,Form.and,SafeSubst]
    exact context_induction _ gj (safe _) (safe _) h00 hs
  have base : Derives ((F pi).subst i .zero) := by
    rw [subF]
    exact Derives.mp
      (inner .zero (by simp [Term.vars]) Form.top (by simp [Form.top,Form.freeVars,Term.vars])
        (weaken _ (at_zeros r s m)) (weaken _ (zero_succ r s m pj)))
      (Derives.eqRefl .zero)
  have advancing : Derives (.imp (F pi) ((F pi).subst i (.succ pi))) := by
    rw [subF]
    have h : Derives (.imp (F pi) (f pi pj)) := by
      have er := Derives.allElim j (.var j) (f pi pj) (safeSubst_var_self _ _)
      simpa [F,pj,form_subst_var_self] using er
    exact inner (.succ pi) (by simpa [pi,Term.vars] using ji) (F pi)
      (by simp [F,Form.freeVars])
      (weaken _ (succ_zero r s m pi)) (imp_syl h (succ_succ r s m pi pj))
  have full :=
    Derives.mp (Derives.mp (Derives.ind i (F pi)
      (sf .zero (by simp [Term.vars])) (sf (.succ pi) (by simpa [pi,Term.vars] using ji))) base)
      (Derives.gen i advancing)
  have x := Derives.mp (Derives.allElim i q (F pi) (sf q jq)) full
  rw [subF] at x
  have safe : SafeSubst j u (f q pj) := by
    simp [f,functional,range,equality,Form.and,SafeSubst]
  have endProof := Derives.mp (Derives.allElim j u (f q pj) safe) x
  rwa [sub2,term_subst_of_not_mem _ _ _ jq] at endProof

end TMLibPA.TraceRemainder

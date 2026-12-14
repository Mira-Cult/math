import TMLibPA.LeastOrigin

namespace TMLibPA.Euclidean
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.RelationalLet TMLibPA.LeastOrigin
set_option autoImplicit false

theorem eq_tr_right_assumption (a b b' : Term) :
    Derives (.imp (.eq b b') (.imp (.eq a b) (.eq a b'))) := by
  let i := freshVar a.vars
  have hi : i ∉ a.vars := freshVar_not_mem a.vars
  let p := Form.eq a (.var i)
  simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
    (Derives.eqSubst i b b' p trivial trivial)

theorem add_cong_right_imp (a b c : Term) :
    Derives (.imp (.eq b c) (.eq (.add a b) (.add a c))) := by
  let x := freshVar (a.vars++b.vars)
  have hx : x ∉ a.vars++b.vars := freshVar_not_mem _
  have ha : x ∉ a.vars := fun h => hx (List.mem_append_left _ h)
  have hb : x ∉ b.vars := fun h => hx (List.mem_append_right _ h)
  let p := Form.eq (.add a b) (.add a (.var x))
  have d := Derives.eqSubst x b c p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hb] at d
  exact imp_mp_ctx d (weaken _ (.eqRefl _))

theorem strictS (a b : Term) : Derives (.imp (.lt a b) (.lt (.succ a) (.succ b))) := by
  let i := freshVar a.vars
  have ih : i ∉ a.vars := freshVar_not_mem _
  let F (b : Term) := Form.imp (.lt a b) (.lt (.succ a) (.succ b))
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ b
  · intro t
    simp [F,Form.subst,Term.subst,term_subst_fixed _ _ _ ih]
  · intro t; exact ⟨trivial,trivial⟩
  · exact .mp (ex_falso _ _) (.ltZero _)
  · let b := Term.var i
    have one : Derives (.imp (F b) (.imp (.lt a b) (.lt (.succ a) (.succ (.succ b))))) :=
      postComp _ (lt_extend _ _)
    have two : Derives (.imp (.eq a b) (.lt (.succ a) (.succ (.succ b)))) :=
      imp_mp_ctx (imp_syl (imp_syl (eq_symm_imp _ _) (succ_eq_imp _ _))
        (lt_tr_left_assumption _ _ _)) (weaken _ (lt_succ_self (.succ b)))
    let O := Form.or (.lt a b) (.eq a b)
    let C := Form.and (F b) O
    have disj : Derives (.imp C (.lt (.succ a) (.succ (.succ b)))) :=
      or_ctx (and_right _ _) (imp_syl (and_left _ _) one) (weaken _ two)
    exact imp_syl (discharge_and disj) (preComp _ (iff_mp (.ltSucc _ _)))

theorem residue_next_case (m r : Term) :
    Derives (.imp (.lt r m) (.or (.lt (.succ r) m) (.eq (.succ r) m))) :=
  imp_syl (strictS _ _) (iff_mp (.ltSucc _ _))

def body (b m q v : Term) : Form :=
  .and (.lt v m) (.eq b (.add (.mul m q) v))

theorem advance_remainder (b m q r : Term) :
    Derives (.imp (body b m q r) (.imp (.lt (.succ r) m) (body (.succ b) m q (.succ r)))) := by
  let C := Form.and (body b m q r) (.lt (.succ r) m)
  have eq : Derives (.imp C (.eq (.succ b) (.add (.mul m q) (.succ r)))) :=
    imp_syl (imp_syl (imp_syl (and_left _ _) (and_right _ _)) (succ_eq_imp _ _))
      (eq_tr_right _ (eq_symm (.pa4 _ _)))
  exact discharge_and (and_context (and_right _ _) eq)

theorem advance_quotient (b m q r : Term) (hpos : Derives (.lt .zero m)) :
    Derives (.imp (body b m q r) (.imp (.eq (.succ r) m) (body (.succ b) m (.succ q) .zero))) := by
  let C := Form.and (body b m q r) (.eq (.succ r) m)
  have hmul : Derives (.imp C (.eq (.add (.mul m q) (.succ r)) (.add (.mul m q) m))) :=
    imp_syl (and_right _ _) (add_cong_right_imp _ _ _)
  have code : Derives (.imp C (.eq (.succ b) (.add (.mul m q) (.succ r)))) :=
    imp_syl (imp_syl (imp_syl (and_left _ _) (and_right _ _)) (succ_eq_imp _ _))
      (eq_tr_right _ (eq_symm (.pa4 _ _)))
  have eq : Derives (.imp C (.eq (.succ b) (.add (.mul m (.succ q)) .zero))) := by
    have eq' := imp_mp_ctx (imp_syl hmul (eq_tr_right_assumption _ _ _)) code
    exact imp_syl eq' (eq_tr_right _ (eq_trans (eq_symm (.pa6 _ _)) (eq_symm (.pa3 _))))
  exact discharge_and (and_context (weaken _ hpos) eq)

def witnesses (iq ir : Nat) (b m : Term) : Form :=
  .ex iq (.ex ir (body b m (.var iq) (.var ir)))

theorem witness_pair (iq ir : Nat) (b m q r : Term)
    (ne : iq ≠ ir)
    (qb : iq ∉ b.vars) (qm : iq ∉ m.vars)
    (rb : ir ∉ b.vars) (rm : ir ∉ m.vars) (rq : ir ∉ q.vars) :
    Derives (.imp (body b m q r) (witnesses iq ir b m)) := by
  have far (x : Term) : (body b m q (.var ir)).subst ir x = body b m q x := by
    simp [body,Form.and,Form.subst,Term.subst,term_subst_fixed _ _ _ rb,
      term_subst_fixed _ _ _ rm,term_subst_fixed _ _ _ rq]
  have one := ex_enter ir r (body b m q (.var ir)) (show SafeSubst ir r _ from ⟨trivial,trivial⟩)
  rw [far] at one
  have two := ex_enter iq q (.ex ir (body b m (.var iq) (.var ir)))
    (show SafeSubst iq q _ from Or.inr ⟨rq,trivial,trivial⟩)
  have h : (.ex ir (body b m (.var iq) (.var ir)) : Form).subst iq q =
      .ex ir (body b m q (.var ir)) := by
    simp [body,Form.ex,Form.and,Form.subst,Term.subst,Ne.symm ne,
      term_subst_fixed _ _ _ qb,term_subst_fixed _ _ _ qm]
  rw [h] at two
  exact imp_syl one two

theorem witness_step (iq ir jq jr : Nat) (b m : Term)
    (neq : iq ≠ ir) (nb : iq ∉ b.vars) (nm : iq ∉ m.vars)
    (rb : ir ∉ b.vars) (rm : ir ∉ m.vars) (rjq : ir ≠ jq)
    (fq : jq ∉ (witnesses iq ir (.succ b) m).freeVars)
    (fr : jr ∉ (witnesses iq ir (.succ b) m).freeVars)
    (hpos : Derives (.lt .zero m)) :
    Derives (.imp (witnesses jq jr b m) (witnesses iq ir (.succ b) m)) := by
  let q := Term.var jq
  let r := Term.var jr
  let C := body b m q r
  let W := witnesses iq ir (.succ b) m
  have case0 : Derives (.imp C (.imp (.lt (.succ r) m) W)) :=
    imp_syl (advance_remainder _ _ _ _) (postComp _ (witness_pair iq ir _ _ q (.succ r)
      neq nb nm rb rm (by simp [q,Term.vars,rjq])))
  have case1 : Derives (.imp C (.imp (.eq (.succ r) m) W)) :=
    imp_syl (advance_quotient _ _ _ _ hpos) (postComp _ (witness_pair iq ir _ _ (.succ q) .zero
      neq nb nm rb rm (by simp [q,Term.vars,rjq])))
  have cases := imp_syl (and_left (.lt r m) (Form.eq b (.add (.mul m q) r))) (residue_next_case m r)
  exact from_exists jq fq (from_exists jr fr (or_ctx cases case0 case1))

/-- Changing both bound index names carries the same old numerator and
the same exact graph row, not a new quotient candidate. -/
theorem witness_rename (iq ir jq jr : Nat) (b m : Term)
    (ne : jq ≠ jr)
    (bq : jq ∉ b.vars) (mq : jq ∉ m.vars)
    (br : jr ∉ b.vars) (mr : jr ∉ m.vars)
    (rq : jr ≠ iq)
    (fq : iq ∉ (witnesses jq jr b m).freeVars)
    (fr : ir ∉ (witnesses jq jr b m).freeVars) :
    Derives (.imp (witnesses iq ir b m) (witnesses jq jr b m)) :=
  from_exists iq fq (from_exists ir fr (witness_pair jq jr _ _ (.var iq) (.var ir) ne bq mq br mr
    (by simp [Term.vars,rq])))

theorem witnesses_free {x iq ir : Nat} {b m : Term}
    (hb : x ∉ b.vars) (hm : x ∉ m.vars) :
    x ∉ (witnesses iq ir b m).freeVars := by
  by_cases hq : x=iq
  · subst x
    simp [witnesses,Form.ex,Form.freeVars]
  · by_cases hr : x=ir
    · subst x
      simp [witnesses,Form.ex,Form.freeVars]
    · simp [witnesses,body,Form.ex,Form.and,Form.freeVars,Term.vars,hq,hr,hb,hm]

theorem closed_zero_free (x : Nat) : x ∉ (Term.zero).vars := by simp [Term.vars]

theorem euclidean_exists (iq ir : Nat) (b m : Term)
    (ne : iq ≠ ir) (qb : iq ∉ b.vars) (rb : ir ∉ b.vars)
    (qm : iq ∉ m.vars) (rm : ir ∉ m.vars) (hp : Derives (.lt .zero m)) :
    Derives (witnesses iq ir b m) := by
  let j := freshVar (iq::ir::m.vars++b.vars)
  have fj : j ∉ iq::ir::m.vars++b.vars := freshVar_not_mem _
  have ⟨nqj,nrj,jm,_⟩ : j≠iq ∧ j≠ir ∧ j∉m.vars ∧ j∉b.vars := by
    simpa [List.mem_append,not_or] using fj
  let jq := freshVar (j::iq::ir::m.vars)
  have fjq : jq ∉ j::iq::ir::m.vars := freshVar_not_mem _
  have ⟨qj,qq,qr,qm'⟩ : jq≠j ∧ jq≠iq ∧ jq≠ir ∧ jq∉m.vars := by
    simpa [not_or] using fjq
  let jr := freshVar (jq::j::iq::ir::m.vars)
  have fjr : jr ∉ jq::j::iq::ir::m.vars := freshVar_not_mem _
  have ⟨rq,rj,rq',rr,rm'⟩ : jr≠jq ∧ jr≠j ∧ jr≠iq ∧ jr≠ir ∧ jr∉m.vars := by
    simpa [not_or] using fjr
  let F (t : Term) := witnesses iq ir t m
  have sub (t : Term) : (F (.var j)).subst j t = F t := by
    simp [F,witnesses,body,Form.ex,Form.and,Form.subst,Term.subst,Ne.symm nqj,
      Ne.symm nrj,term_subst_fixed _ _ _ jm]
  have H0 : Derives (F .zero) := by
    have eq := eq_symm (eq_trans (.pa3 (.mul m .zero)) (.pa5 m))
    exact .mp (witness_pair iq ir .zero m .zero .zero ne (closed_zero_free _) qm
      (closed_zero_free _) rm (closed_zero_free _)) (and_intro hp eq)
  let V := Term.var j
  have how : Derives (.imp (F V) (witnesses jq jr V m)) :=
    witness_rename iq ir jq jr V m (Ne.symm rq)
      (by simp [V,Term.vars,qj]) qm' (by simp [V,Term.vars,rj]) rm' rq'
      (witnesses_free (by simp [V,Term.vars,Ne.symm nqj]) qm)
      (witnesses_free (by simp [V,Term.vars,Ne.symm nrj]) rm)
  have next : Derives (.imp (witnesses jq jr V m) (F (.succ V))) :=
    witness_step iq ir jq jr V m ne (by simp [V,Term.vars,Ne.symm nqj]) qm
      (by simp [V,Term.vars,Ne.symm nrj]) rm (Ne.symm qr)
      (witnesses_free (by simp [V,Term.vars,qj]) qm')
      (witnesses_free (by simp [V,Term.vars,rj]) rm') hp
  have h0 : Derives ((F V).subst j .zero) := by rw [sub]; exact H0
  have hs : Derives (.imp (F V) ((F V).subst j (.succ V))) := by rw [sub]; exact imp_syl how next
  have result := Derives.mp (Derives.mp (.ind j (F V) (safeSubst_of_vars_nil j rfl _)
    (safe_successor_self j (F V))) h0) (.gen j hs)
  have safe : SafeSubst j b (F V) := Or.inr ⟨qb,Or.inr ⟨rb,trivial,trivial⟩⟩
  have h := Derives.mp (.allElim j b _ safe) result
  rwa [sub] at h

theorem add_assoc_explicit (a b c : Term) :
    Derives (.eq (.add (.add a b) c) (.add a (.add b c))) := by
  let x := freshVar (a.vars ++ b.vars)
  have fresh : x ∉ a.vars ++ b.vars := freshVar_not_mem _
  have ha : x ∉ a.vars := fun h => fresh (List.mem_append_left _ h)
  have hb : x ∉ b.vars := fun h => fresh (List.mem_append_right _ h)
  let f (t : Term) := Form.eq (.add (.add a b) t) (.add a (.add b t))
  refine by_substitution_induction x f ?_ ?_ ?_ ?_ c
  · intro t
    simp [f,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hb]
  · intro t; trivial
  · exact eq_trans (.pa3 _) (eq_symm (congr_add_right a (.pa3 b)))
  · let v := Term.var x
    have l := eq_symm (.pa4 (.add a b) v)
    have r := eq_symm (eq_trans (congr_add_right a (.pa4 b v)) (.pa4 a (.add b v)))
    exact imp_syl (succ_eq_imp _ _) (imp_syl (eq_tr_left _ l) (eq_tr_right _ r))

theorem add_cong_left_imp (a b c : Term) :
    Derives (.imp (.eq a b) (.eq (.add a c) (.add b c))) := by
  let x := freshVar (a.vars ++ c.vars)
  have hf : x ∉ a.vars ++ c.vars := freshVar_not_mem _
  have ha : x ∉ a.vars := fun h => hf (List.mem_append_left _ h)
  have hc : x ∉ c.vars := fun h => hf (List.mem_append_right _ h)
  let p := Form.eq (.add a c) (.add (.var x) c)
  have h := Derives.eqSubst x a b p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hc] at h
  exact imp_mp_ctx h (weaken _ (Derives.eqRefl _))

theorem swap_add_ends (a b c : Term) :
    Derives (.eq (.add (.add a b) c) (.add (.add a c) b)) :=
  eq_trans (add_assoc_explicit _ _ _) (eq_trans
    (congr_add_right a (add_comm_derived b c)) (eq_symm (add_assoc_explicit _ _ _)))

theorem succ_mul_left (a b : Term) :
    Derives (.eq (.mul (.succ a) b) (.add (.mul a b) b)) := by
  let x := freshVar a.vars
  have ha : x ∉ a.vars := freshVar_not_mem _
  let f (t : Term) := Form.eq (.mul (.succ a) t) (.add (.mul a t) t)
  refine by_substitution_induction x f ?_ ?_ ?_ ?_ b
  · intro t; simp [f,Form.subst,Term.subst,term_subst_fixed _ _ _ ha]
  · intro t; trivial
  · exact eq_trans (.pa5 _) (eq_symm (eq_trans (.pa3 _) (.pa5 a)))
  · let v := Term.var x
    have agree : Derives (.eq (.add (.add (.mul a v) v) (.succ a))
        (.add (.mul a (.succ v)) (.succ v))) :=
      eq_trans (.pa4 _ _) (eq_trans (congr_succ (swap_add_ends _ _ _))
        (eq_trans (eq_symm (.pa4 _ _)) (congr_add_left _ (eq_symm (.pa6 a v)))))
    exact imp_syl (add_cong_left_imp _ _ (.succ a))
      (imp_syl (eq_tr_left _ (eq_symm (.pa6 (.succ a) v))) (eq_tr_right _ agree))

theorem mul_comm_explicit (a b : Term) : Derives (.eq (.mul a b) (.mul b a)) := by
  let x := freshVar a.vars
  have ha : x ∉ a.vars := freshVar_not_mem _
  let f (t : Term) := Form.eq (.mul a t) (.mul t a)
  refine by_substitution_induction x f ?_ ?_ ?_ ?_ b
  · intro t; simp [f,Form.subst,Term.subst,term_subst_fixed _ _ _ ha]
  · intro t; trivial
  · exact eq_trans (.pa5 _) (eq_symm (zero_mul _))
  · let v := Term.var x
    exact imp_syl (add_cong_left_imp _ _ a)
      (imp_syl (eq_tr_left _ (eq_symm (.pa6 a v))) (eq_tr_right _
        (eq_symm (succ_mul_left _ _))))

theorem bound_quotient_successor (b m q r : Term) :
    Derives (.imp (body b (.succ m) q r) (lex q b)) := by
  let v := Term.succ m
  have mult : Derives (.eq (.mul v q) (.add (.mul q m) q)) :=
    eq_trans (mul_comm_explicit _ _) (.pa6 q m)
  have one : Derives (lex q (.mul v q)) :=
    .mp (lt_rw_right _ (congr_succ (eq_symm mult))) (right_le_add _ _)
  have two : Derives (lex q (.add (.mul v q) r)) :=
    .mp (.mp (leTrans _ _ _) one) (left_le_add _ _)
  have eq : Derives (.imp (body b v q r) (.eq (.succ (.add (.mul v q) r)) (.succ b))) :=
    imp_syl (imp_syl (and_right _ _) (eq_symm_imp _ _)) (succ_eq_imp _ _)
  exact imp_mp_ctx (imp_syl eq (lt_tr_right_assumption _ _ _)) (weaken _ two)

/-- Inside PA, the chosen quotient satisfies the literal beta collateral
q < S b. No trusted external remainder function is introduced. -/
theorem beta_from_body (iq : Nat) (b m q r : Term)
    (qb : iq ∉ b.vars) (qm : iq ∉ m.vars) (qr : iq ∉ r.vars) :
    Derives (.imp (body b (.succ m) q r) (boundedSlot iq b (.succ m) r)) := by
  let M := Term.succ m
  let C := body b M q r
  let p := Form.and (.lt (.var iq) (.succ b))
    (.eq b (.add (.mul (.var iq) M) r))
  have pair : Derives (.imp C (p.subst iq q)) := by
    have E : Derives (.imp C (.eq b (.add (.mul q M) r))) :=
      imp_syl (and_right _ _) (eq_tr_right _ (congr_add_left r (mul_comm_explicit M q)))
    simp [p,Form.and,Form.subst,Term.subst,term_subst_fixed _ _ _ qb,
      term_subst_fixed _ _ _ qm,term_subst_fixed _ _ _ qr,M]
    exact and_context (bound_quotient_successor _ _ _ _) E
  have existsQ := imp_syl pair (ex_enter iq q p (show SafeSubst iq q p from ⟨trivial,trivial⟩))
  exact and_context (and_left _ _) existsQ

theorem beta_exists (iq ir : Nat) (b m : Term)
    (ne : iq ≠ ir)
    (qb : iq ∉ b.vars) (qm : iq ∉ m.vars)
    (rb : ir ∉ b.vars) (rm : ir ∉ m.vars) :
    Derives (.ex ir (boundedSlot iq b (.succ m) (.var ir))) := by
  let jq := freshVar (iq::ir::b.vars ++ m.vars)
  have fjq : jq ∉ iq::ir::b.vars++m.vars := freshVar_not_mem _
  have ⟨qq,qr,jqb,jqm⟩ : jq≠iq ∧ jq≠ir ∧ jq∉b.vars ∧ jq∉m.vars := by
    simpa [List.mem_append,not_or] using fjq
  let jr := freshVar (jq::iq::ir::b.vars ++ m.vars)
  have fjr : jr ∉ jq::iq::ir::b.vars++m.vars := freshVar_not_mem _
  have ⟨rq,rq',rr,jrb,jrm⟩ : jr≠jq ∧ jr≠iq ∧ jr≠ir ∧ jr∉b.vars ∧ jr∉m.vars := by
    simpa [List.mem_append,not_or] using fjr
  let R := boundedSlot iq b (.succ m) (.var ir)
  have witness := euclidean_exists jq jr b (.succ m) (Ne.symm rq)
    jqb jrb jqm jrm (zero_lt_succ _)
  have closeB : Derives (.imp (body b (.succ m) (.var jq) (.var jr))
      (boundedSlot iq b (.succ m) (.var jr))) :=
    beta_from_body _ _ _ _ _ qb qm (by simp [Term.vars,Ne.symm rq'])
  have hs : SafeSubst ir (.var jr) R := by
    exact ⟨trivial,Or.inr ⟨by simp [Term.vars,Ne.symm rq'],trivial,trivial⟩⟩
  have h1 := ex_enter ir (.var jr) R hs
  have hsub : R.subst ir (.var jr) = boundedSlot iq b (.succ m) (.var jr) := by
    simp [R,boundedSlot,Form.bEx,Form.ex,Form.and,Form.subst,Term.subst,ne,
      term_subst_fixed _ _ _ rb,term_subst_fixed _ _ _ rm]
  rw [hsub] at h1
  have qFresh : jq ∉ (Form.ex ir R).freeVars := by
    simp [R,boundedSlot,Form.bEx,Form.ex,Form.and,Form.freeVars,Term.vars,qq,qr,jqb,jqm]
  have rFresh : jr ∉ (Form.ex ir R).freeVars := by
    simp [R,boundedSlot,Form.bEx,Form.ex,Form.and,Form.freeVars,Term.vars,rq',rr,jrb,jrm]
  exact .mp (from_exists jq qFresh (from_exists jr rFresh (imp_syl closeB h1))) witness

/-- Use the literal ConPA-style β modulus pattern at arbitrary arithmetic
arguments. This example is independent of any solvable trace. -/
theorem arbitrary_slot_total :
    Derives (.all 0 (.all 1 (.all 2
      (.ex 3 (boundedSlot 9 (.var 0) (.succ (.mul (.succ (.var 1)) (.var 2))) (.var 3)))))) :=
  .gen 0 (.gen 1 (.gen 2 (beta_exists 9 3 (.var 0) (.mul (.succ (.var 1)) (.var 2))
    (by decide) (by decide) (by decide) (by decide) (by decide))))

#print axioms arbitrary_slot_total
#print axioms beta_exists
#print axioms bound_quotient_successor
#print axioms euclidean_exists
#print axioms witness_step
#print axioms advance_remainder
#print axioms advance_quotient
end TMLibPA.Euclidean

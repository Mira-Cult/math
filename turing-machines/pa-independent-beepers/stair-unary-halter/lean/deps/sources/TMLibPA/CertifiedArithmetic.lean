import BeeperPA.PAControls

namespace TMLibPA.CertifiedArithmetic
open BeeperPA.Spec.PA BeeperPA.PAControls
set_option autoImplicit false

def lex (a b : Term) : Form := .lt a (.succ b)

theorem weaken (ctx : Form) {p : Form} (hp : Derives p) : Derives (.imp ctx p) :=
  .mp (.k1 _ _) hp

theorem to_context_all (i : Nat) {a b : Form} (h : i ∉ a.freeVars)
    (hp : Derives (.imp a b)) : Derives (.imp a (.all i b)) :=
  imp_syl (.allVacuous _ _ h) (.mp (.allDist _ _ _) (.gen _ hp))

theorem from_exists (i : Nat) {a b : Form} (h : i ∉ b.freeVars)
    (hp : Derives (.imp a b)) : Derives (.imp (.ex i a) b) :=
  imp_syl (contrapos (to_context_all i (show i ∉ (Form.neg b).freeVars from h) (contrapos hp)))
    (dne _)

theorem eq_tr_left (b : Term) {a a' : Term} (he : Derives (.eq a a')) :
    Derives (.imp (.eq a b) (.eq a' b)) := by
  let i := freshVar b.vars
  have hi : i ∉ b.vars := freshVar_not_mem b.vars
  let p := Form.eq (.var i) b
  simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
    (Derives.mp (Derives.eqSubst i a a' p trivial trivial) he)

theorem eq_tr_right (a : Term) {b b' : Term} (he : Derives (.eq b b')) :
    Derives (.imp (.eq a b) (.eq a b')) := by
  let i := freshVar a.vars
  have hi : i ∉ a.vars := freshVar_not_mem a.vars
  let p := Form.eq a (.var i)
  simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
    (Derives.mp (Derives.eqSubst i b b' p trivial trivial) he)

theorem lt_tr_right_assumption (a b b' : Term) :
    Derives (.imp (.eq b b') (.imp (.lt a b) (.lt a b'))) := by
  let i := freshVar a.vars
  have hi : i ∉ a.vars := freshVar_not_mem a.vars
  let p := Form.lt a (.var i)
  simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
    (Derives.eqSubst i b b' p trivial trivial)

theorem lt_tr_left_assumption (a a' b : Term) :
    Derives (.imp (.eq a a') (.imp (.lt a b) (.lt a' b))) := by
  let i := freshVar b.vars
  have hi : i ∉ b.vars := freshVar_not_mem b.vars
  let p := Form.lt (.var i) b
  simpa [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] using
    (Derives.eqSubst i a a' p trivial trivial)

theorem succ_eq_imp (a b : Term) : Derives (.imp (.eq a b) (.eq (.succ a) (.succ b))) := by
  let z := freshVar a.vars
  have hz : z ∉ a.vars := freshVar_not_mem a.vars
  let p := Form.eq (.succ a) (.succ (.var z))
  have h := Derives.eqSubst z a b p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hz] at h
  exact imp_mp_ctx h (weaken _ (Derives.eqRefl _))

theorem eq_symm_imp (a b : Term) : Derives (.imp (.eq a b) (.eq b a)) := by
  let i := freshVar a.vars
  have hi : i ∉ a.vars := freshVar_not_mem a.vars
  let p := Form.eq (.var i) a
  have d := Derives.eqSubst i a b p trivial trivial
  simp [p,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi] at d
  exact imp_mp_ctx d (weaken _ (.eqRefl _))

theorem by_substitution_induction (i : Nat) (F : Term → Form)
    (sub : ∀ t, (F (.var i)).subst i t = F t)
    (safe : ∀ t, SafeSubst i t (F (.var i)))
    (base : Derives (F .zero))
    (step : Derives (.imp (F (.var i)) (F (.succ (.var i)))))
    (t : Term) : Derives (F t) := by
  have h0 : Derives ((F (.var i)).subst i .zero) := by rwa [sub]
  have hs : Derives (.imp (F (.var i)) ((F (.var i)).subst i (.succ (.var i)))) := by rwa [sub]
  have p := Derives.mp (Derives.mp (Derives.ind i (F (.var i)) (safe _) (safe _)) h0) (.gen i hs)
  have r := Derives.mp (.allElim i t _ (safe _)) p
  rwa [sub] at r

theorem add_comm_derived (a b : Term) : Derives (.eq (.add a b) (.add b a)) := by
  let i := freshVar a.vars
  have hi : i ∉ a.vars := freshVar_not_mem a.vars
  let F (t : Term) := Form.eq (.add a t) (.add t a)
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ b
  · intro t
    simp [F,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi]
  · intro t; trivial
  · exact eq_trans (.pa3 _) (eq_symm (zero_add _))
  · let t := Term.var i
    exact imp_syl (succ_eq_imp _ _) (imp_syl (eq_tr_left _ (eq_symm (.pa4 a t)))
      (eq_tr_right _ (eq_symm (succ_add t a))))

theorem lt_extend (a b : Term) : Derives (.imp (.lt a b) (.lt a (.succ b))) :=
  imp_syl (or_inl_imp _ _) (iff_mpr (.ltSucc _ _))

theorem left_le_add (a b : Term) : Derives (lex a (.add a b)) := by
  let i := freshVar a.vars
  have hi : i ∉ a.vars := freshVar_not_mem a.vars
  let F (t : Term) := lex a (.add a t)
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ b
  · intro t
    simp [F,lex,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ hi]
  · intro t; trivial
  · exact .mp (lt_rw_right a (eq_symm (congr_succ (.pa3 a)))) (lt_succ_self _)
  · let t := Term.var i
    exact imp_syl (lt_extend a (.succ (.add a t)))
      (lt_rw_right a (congr_succ (eq_symm (.pa4 a t))))

theorem right_le_add (a b : Term) : Derives (lex b (.add a b)) :=
  .mp (lt_rw_right b (congr_succ (add_comm_derived b a))) (left_le_add b a)

theorem sum_eq_bound (a b r : Term) :
    Derives (.imp (.eq r (.add a b)) (lex b r)) := by
  have hh : Derives (.imp (.eq r (.add a b)) (.eq (.succ (.add a b)) (.succ r))) :=
    imp_syl (eq_symm_imp _ _) (succ_eq_imp _ _)
  exact imp_mp_ctx (imp_syl hh (lt_tr_right_assumption b _ _)) (weaken _ (right_le_add a b))

theorem beta_raw_numerator (q : Nat) (b m val : Term)
    (qb : q ∉ b.vars) (qv : q ∉ val.vars) :
    Derives (.imp
      (.bEx q (.succ b) (.eq b (.add (.mul (.var q) m) val)))
      (lex val b)) := by
  have hf : q ∉ (lex val b).freeVars := by simp [lex,Form.freeVars,Term.vars,qv,qb]
  exact from_exists q hf (imp_syl (and_right _ _) (sum_eq_bound _ _ _))


/-- Shared β-like slot, indexed by a caller-owned quotient binder. -/
def boundedSlot (q : Nat) (b m val : Term) : Form :=
  .and (.lt val m) (.bEx q (.succ b) (.eq b (.add (.mul (.var q) m) val)))

theorem boundedSlot_numerator (q : Nat) (b m val : Term)
    (qb : q ∉ b.vars) (qv : q ∉ val.vars) :
    Derives (.imp (boundedSlot q b m val) (lex val b)) :=
  imp_syl (and_right _ _) (beta_raw_numerator q b m val qb qv)

/-- Positive packing polynomial. Both components are strictly below the code. -/
def positivePair (a b : Term) : Term :=
  let s := Term.add a b
  .succ (.add (.mul s s) a)

theorem first_pair_strict (a b : Term) : Derives (.lt a (positivePair a b)) :=
  right_le_add _ _

theorem preComp (c : Form) {a b : Form} (ab : Derives (.imp a b)) :
    Derives (.imp (.imp b c) (.imp a c)) :=
  .mp (imp_swap (imp_syl (.k1 (.imp b c) a) (.k2 a b c))) ab

theorem postComp (a : Form) {b c : Form} (bc : Derives (.imp b c)) :
    Derives (.imp (.imp a b) (.imp a c)) :=
  .mp (.k2 a b c) (weaken _ bc)

theorem contraRule (a b : Form) :
    Derives (.imp (.imp a b) (.imp (.neg b) (.neg a))) :=
  imp_syl (imp_syl (postComp a (dni b)) (preComp (.neg (.neg b)) (dne a)))
    (.k3 (.neg b) (.neg a))

theorem and_curry (a b : Form) : Derives (.imp a (.imp b (.and a b))) :=
  imp_syl (imp_syl (imp_swap (imp_id (.imp a (.neg b))))
    (contraRule (.imp a (.neg b)) (.neg b))) (preComp (.and a b) (dni b))

theorem discharge_and {a b p : Form} (h : Derives (.imp (.and a b) p)) :
    Derives (.imp a (.imp b p)) :=
  imp_syl (and_curry a b) (postComp b h)

theorem or_ctx {g a b r : Form}
    (cases : Derives (.imp g (.or a b)))
    (ha : Derives (.imp g (.imp a r))) (hb : Derives (.imp g (.imp b r))) :
    Derives (.imp g r) :=
  imp_mp_ctx (imp_swap (or_elim (imp_swap ha) (imp_swap hb))) cases

def ltTransForm (a b c : Term) : Form := .imp (.lt a b) (.imp (.lt b c) (.lt a c))

theorem ltTrans_step (a b c : Term) :
    Derives (.imp (ltTransForm a b c) (ltTransForm a b (.succ c))) := by
  let p := ltTransForm a b c
  let pa := Form.and p (Form.lt a b)
  let r := Form.lt b (.succ c)
  let g := Form.and pa r
  have fromLt : Derives (.imp g (.imp (.lt b c) (.lt a (.succ c)))) :=
    imp_syl (imp_mp_ctx
      (imp_syl (and_left _ _) (and_left _ _))
      (imp_syl (and_left _ _) (and_right _ _)))
      (postComp _ (lt_extend a c))
  have fromEq : Derives (.imp g (.imp (.eq b c) (.lt a (.succ c)))) :=
    imp_mp_ctx
      (weaken g (imp_swap (imp_syl (lt_tr_right_assumption a b c) (postComp _ (lt_extend a c)))))
      (imp_syl (and_left _ _) (and_right _ _))
  have cases : Derives (.imp g (.or (.lt b c) (.eq b c))) :=
    imp_syl (and_right _ _) (iff_mp (.ltSucc b c))
  exact discharge_and (discharge_and (or_ctx cases fromLt fromEq))

theorem ltTrans (a b c : Term) : Derives (ltTransForm a b c) := by
  let i := freshVar (a.vars++b.vars)
  have hi : i ∉ a.vars++b.vars := freshVar_not_mem _
  have ha : i ∉ a.vars := fun h => hi (List.mem_append_left _ h)
  have hb : i ∉ b.vars := fun h => hi (List.mem_append_right _ h)
  let F (t : Term) := ltTransForm a b t
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ c
  · intro t
    simp [F,ltTransForm,Form.subst,Term.subst,term_subst_of_not_mem _ _ _ ha,
      term_subst_of_not_mem _ _ _ hb]
  · intro t; exact ⟨trivial,⟨trivial,trivial⟩⟩
  · exact weaken _ (.mp (ex_falso _ _) (.ltZero b))
  · exact ltTrans_step _ _ _

theorem le_lt_trans (a b c : Term) : Derives (.imp (lex a b) (.imp (.lt b c) (.lt a c))) := by
  have h1 : Derives (.imp (.lt a b) (.imp (.lt b c) (.lt a c))) := ltTrans a b c
  have h2 : Derives (.imp (.eq a b) (.imp (.lt b c) (.lt a c))) :=
    imp_syl (eq_symm_imp _ _) (lt_tr_left_assumption _ _ _)
  exact imp_syl (iff_mp (.ltSucc a b)) (or_elim h1 h2)

theorem lt_le_trans (a b c : Term) : Derives (.imp (.lt a b) (.imp (lex b c) (.lt a c))) := by
  have h1 := imp_swap (ltTrans a b c)
  have h2 := lt_tr_right_assumption a b c
  exact imp_swap (imp_syl (iff_mp (.ltSucc b c)) (or_elim h1 h2))

theorem leTrans (a b c : Term) : Derives (.imp (lex a b) (.imp (lex b c) (lex a c))) :=
  le_lt_trans a b (.succ c)

theorem square_self (a : Term) : Derives (lex a (.mul a a)) := by
  let i := 0
  let F (t : Term) := lex t (.mul t t)
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ a
  · intro t
    simp [F,lex,Term.subst,Form.subst]
  · intro t; trivial
  · exact .mp (lt_rw_right .zero (congr_succ (eq_symm (.pa5 .zero)))) (lt_succ_self .zero)
  · let n := Term.var i
    let v := Term.succ n
    have d : Derives (lex v (.mul v v)) :=
      .mp (lt_rw_right v (congr_succ (eq_symm (.pa6 v n)))) (right_le_add _ _)
    exact weaken _ d

theorem second_pair_strict (a b : Term) : Derives (.lt b (positivePair a b)) := by
  let s := Term.add a b
  let m := Term.mul s s
  have bm : Derives (lex b m) := .mp (.mp (leTrans b s m) (right_le_add a b)) (square_self s)
  exact .mp (.mp (leTrans b m (.add m a)) bm) (left_le_add _ _)


/-- Definitional sharing of a value expression's repeated pair children,
without choosing a source formula or a proof calculus. -/
inductive PackedExpr where
  | var : Nat → PackedExpr
  | num : Nat → PackedExpr
  | pack : PackedExpr → PackedExpr → PackedExpr

def PackedExpr.vars : PackedExpr → List Nat
  | .var i => [i]
  | .num _ => []
  | .pack a b => a.vars ++ b.vars

def PackedExpr.toTerm (off : Nat) : PackedExpr → Term
  | .var i => .var (off+i)
  | .num n => .num n
  | .pack a b => positivePair (a.toTerm off) (b.toTerm off)

theorem observed_subterm (o k : Nat) (e : PackedExpr) (hk : k ∈ e.vars) :
    Derives (lex (.var (o+k)) (e.toTerm o)) := by
  induction e with
  | num n => simp [PackedExpr.vars] at hk
  | var i =>
    have eq : k=i := by simpa [PackedExpr.vars] using hk
    subst k
    exact lt_succ_self _
  | pack a b ha hb =>
    rcases List.mem_append.mp hk with H|H
    · have hs := first_pair_strict (a.toTerm o) (b.toTerm o)
      have d := Derives.mp (.mp (le_lt_trans (.var (o+k)) (a.toTerm o) _) (ha H)) hs
      exact .mp (lt_extend _ _) d
    · have hs := second_pair_strict (a.toTerm o) (b.toTerm o)
      have d := Derives.mp (.mp (le_lt_trans (.var (o+k)) (b.toTerm o) _) (hb H)) hs
      exact .mp (lt_extend _ _) d

def allNumerators (rs : List Term) : Term := rs.foldl Term.add .zero

theorem addlist_le (initial : Term) (rs : List Term) :
    Derives (lex initial (rs.foldl Term.add initial)) := by
  induction rs generalizing initial with
  | nil => exact lt_succ_self _
  | cons a rs ih =>
    exact .mp (.mp (leTrans initial (.add initial a) _) (left_le_add initial a)) (ih _)

theorem addlist_occurrence (initial a : Term) (rs : List Term) (h : a ∈ rs) :
    Derives (lex a (rs.foldl Term.add initial)) := by
  induction rs generalizing initial with
  | nil => contradiction
  | cons b rs ih =>
    rcases List.mem_cons.mp h with eq|h
    · subst b
      exact .mp (.mp (leTrans a (.add initial a) _) (right_le_add initial a))
        (addlist_le (.add initial a) rs)
    · exact ih (.add initial b) h


theorem relayed_slot_parameter_bound (q : Nat) (numerator modulus : Term)
    (rail : List Term) (he : numerator ∈ rail)
    (offset k : Nat) (a : PackedExpr) (ha : k ∈ a.vars)
    (qb : q ∉ numerator.vars) (qv : q ∉ (a.toTerm offset).vars) :
    Derives (.imp (boundedSlot q numerator modulus (a.toTerm offset))
      (lex (.var (offset+k)) (allNumerators rail))) := by
  exact imp_syl (boundedSlot_numerator q numerator modulus _ qb qv)
    (imp_syl (Derives.mp (leTrans (.var (offset+k)) (a.toTerm offset) _) (observed_subterm offset k a ha))
      (Derives.mp (imp_swap (leTrans (.var (offset+k)) numerator (allNumerators rail)))
        (addlist_occurrence .zero _ _ he)))

theorem exists_mono (x : Nat) {p q : Form} (h : Derives (.imp p q)) :
    Derives (.imp (.ex x p) (.ex x q)) :=
  contrapos (Derives.mp (Derives.allDist x _ _) (Derives.gen x (contrapos h)))

theorem ex_enter (x : Nat) (t : Term) (p : Form) (h : SafeSubst x t p) :
    Derives (.imp (p.subst x t) (.ex x p)) :=
  imp_syl (dni _) (contrapos (Derives.allElim x t (.neg p) h))

theorem and_context {a b c : Form} (b' : Derives (.imp a b)) (c' : Derives (.imp a c)) :
    Derives (.imp a (.and b c)) :=
  imp_mp_ctx (imp_syl b' (and_curry b c)) c'

theorem restrict_exists (x : Nat) (lim : Term) (p : Form)
    (proof : Derives (.imp p (.lt (.var x) lim))) :
    Derives (.imp (.ex x p) (.bEx x lim p)) :=
  exists_mono x (and_context proof (imp_id _))

theorem drop_exists_bound (x : Nat) (lim : Term) (p : Form) :
    Derives (.imp (.bEx x lim p) (.ex x p)) :=
  exists_mono x (and_right _ _)

theorem restricted_exists_iff (x : Nat) (lim : Term) (p : Form)
    (proof : Derives (.imp p (.lt (.var x) lim))) :
    Derives (.iff (.ex x p) (.bEx x lim p)) :=
  and_intro (restrict_exists x lim p proof) (drop_exists_bound x lim p)

#print axioms restricted_exists_iff
#print axioms relayed_slot_parameter_bound

end TMLibPA.CertifiedArithmetic

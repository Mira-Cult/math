import TMLibPA.BetaGrowingProjection

namespace TMLibPA.PAPairArithmetic
open BeeperPA.Spec.PA BeeperPA.PAControls BeeperPA.PATrace
open TMLibPA.CertifiedArithmetic TMLibPA.QuantifierBounds
open TMLibPA.Euclidean TMLibPA.BetaAppend TMLibPA.BetaGrowingProjection
set_option autoImplicit false

theorem le_tr_right_assumption (a b c : Term) :
    Derives (.imp (.eq b c) (.imp (lex a b) (lex a c))) :=
  imp_syl (succ_eq_imp _ _) (lt_tr_right_assumption _ _ _)

theorem shift_le (a b : Term) (x : Term) :
    Derives (.imp (lex a b) (lex (.add x a) (.add x b))) := by
  let i := freshVar ((a.vars++b.vars)++x.vars)
  let w := Term.var i
  have hf : i∉((a.vars++b.vars)++x.vars) := freshVar_not_mem _
  have hi : i∉a.vars ∧ i∉b.vars ∧ i∉x.vars := by
    simpa [List.mem_append,not_or,and_assoc] using hf
  have eqA := add_cong_right_imp x (.add a w) b
  have eqB := eq_tr_left (.add x b) (eq_symm (add_assoc_explicit x a w))
  have eqC := imp_syl eqA eqB
  have outcome : Derives (.imp (.eq (.add a w) b) (lex (.add x a) (.add x b))) :=
    imp_mp_ctx (imp_syl eqC (le_tr_right_assumption _ _ _)) (weaken _ (left_le_add _ _))
  exact imp_syl (add_difference i a b hi.1 hi.2.1)
    (from_exists i (by simp [lex,Form.freeVars,Term.vars,hi.1,hi.2.1,hi.2.2]) outcome)

theorem scaled_le (a b : Term) (x : Term) :
    Derives (.imp (lex a b) (lex (.mul x a) (.mul x b))) := by
  let i := freshVar ((a.vars++b.vars)++x.vars)
  let w := Term.var i
  have hf : i∉((a.vars++b.vars)++x.vars) := freshVar_not_mem _
  have hi : i∉a.vars ∧ i∉b.vars ∧ i∉x.vars := by
    simpa [List.mem_append,not_or,and_assoc] using hf
  have eqA := mul_cong_right_imp x (.add a w) b
  have eqB := eq_tr_left (.mul x b) (mul_add_second x a w)
  have eqC := imp_syl eqA eqB
  have outcome : Derives (.imp (.eq (.add a w) b) (lex (.mul x a) (.mul x b))) :=
    imp_mp_ctx (imp_syl eqC (le_tr_right_assumption _ _ _)) (weaken _ (left_le_add _ _))
  exact imp_syl (add_difference i a b hi.1 hi.2.1)
    (from_exists i (by simp [lex,Form.freeVars,Term.vars,hi.1,hi.2.1,hi.2.2]) outcome)

abbrev square (a : Term) : Term := .mul a a

theorem square_le (a b : Term) : Derives (.imp (lex a b) (lex (square a) (square b))) := by
  have first := scaled_le a b a
  have second := imp_syl (scaled_le a b b)
    (lt_rw_left (.succ (square b)) (mul_comm_explicit b a))
  exact imp_mp_ctx (imp_syl first (leTrans _ _ _)) second

def tri (a b : Term) := Form.or (.lt a b) (.or (.eq a b) (.lt b a))

theorem tri_total (a b : Term) : Derives (tri a b) := by
  let i := freshVar a.vars
  have hi : i∉a.vars := freshVar_not_mem _
  let F := tri a
  let V := Term.var i
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ b
  · intro t; simp [F,tri,Form.or,Form.subst,Term.subst,term_subst_fixed _ _ _ hi]
  · intro t; exact ⟨trivial,⟨trivial,trivial⟩⟩
  · have hz : Derives (lex .zero a) :=
      .mp (lt_rw_right .zero (congr_succ (zero_add _))) (left_le_add .zero a)
    have h0 : Derives (.or (.lt .zero a) (.eq .zero a)) :=
      .mp (iff_mp (.ltSucc _ _)) hz
    have left : Derives (.imp (.lt .zero a) (tri a .zero)) :=
      imp_syl (or_inr_imp _ _) (or_inr_imp _ _)
    have right : Derives (.imp (.eq .zero a) (tri a .zero)) :=
      imp_syl (eq_symm_imp _ _) (imp_syl (or_inl_imp _ _) (or_inr_imp _ _))
    exact .mp (or_elim left right) h0
  · have l : Derives (.imp (.lt a V) (tri a (.succ V))) :=
      imp_syl (lt_extend _ _) (or_inl_imp _ _)
    have m : Derives (.imp (.eq a V) (tri a (.succ V))) :=
      imp_syl
        (imp_mp_ctx (imp_syl (succ_eq_imp a V) (lt_tr_right_assumption a (.succ a) (.succ V)))
          (weaken _ (lt_succ_self _)))
        (or_inl_imp _ _)
    have rb : Derives (.imp (.eq (.succ V) a) (tri a (.succ V))) :=
      imp_syl (eq_symm_imp _ _) (imp_syl (or_inl_imp _ _) (or_inr_imp _ _))
    have ra : Derives (.imp (.lt (.succ V) a) (tri a (.succ V))) :=
      imp_syl (or_inr_imp _ _) (or_inr_imp _ _)
    have r : Derives (.imp (.lt V a) (tri a (.succ V))) :=
      imp_syl (imp_syl (strictS _ _) (iff_mp (.ltSucc _ _))) (or_elim ra rb)
    exact or_elim l (or_elim m r)

theorem add_cancel_right (a b c : Term) :
    Derives (.imp (.eq (.add a c) (.add b c)) (.eq a b)) := by
  let i := freshVar (a.vars++b.vars)
  let V := Term.var i
  have hf : i∉a.vars++b.vars := freshVar_not_mem _
  have ha : i∉a.vars := fun h => hf (List.mem_append_left _ h)
  have hb : i∉b.vars := fun h => hf (List.mem_append_right _ h)
  let F (t : Term) := Form.imp (.eq (.add a t) (.add b t)) (.eq a b)
  refine by_substitution_induction i F ?_ ?_ ?_ ?_ c
  · intro t; simp [F,Form.subst,Term.subst,term_subst_fixed _ _ _ ha,term_subst_fixed _ _ _ hb]
  · intro t; exact ⟨trivial,trivial⟩
  · exact imp_syl (eq_tr_left _ (.pa3 _)) (eq_tr_right _ (.pa3 _))
  · have step : Derives (.imp (.eq (.add a (.succ V)) (.add b (.succ V)))
        (.eq (.add a V) (.add b V))) :=
      imp_syl (eq_tr_left _ (.pa4 _ _)) (imp_syl (eq_tr_right _ (.pa4 _ _)) (.pa2 _ _))
    exact preComp _ step

theorem add_cancel_left (a b c : Term) :
    Derives (.imp (.eq (.add c a) (.add c b)) (.eq a b)) :=
  imp_syl (eq_tr_left _ (add_comm_derived _ _))
    (imp_syl (eq_tr_right _ (add_comm_derived _ _)) (add_cancel_right _ _ _))

theorem succ_add_left (a b : Term) :
    Derives (.eq (.add (.succ a) b) (.succ (.add a b))) :=
  eq_trans (add_comm_derived _ _) (eq_trans (.pa4 b a)
    (congr_succ (add_comm_derived _ _)))

theorem square_block (s : Term) :
    Derives (.eq (square (.succ s)) (.add (.succ (.add (square s) s)) s)) := by
  let p := Term.add (square s) s
  exact eq_trans (.pa6 _ _) (eq_trans (congr_add_left (.succ s) (succ_mul_left s s))
    (eq_trans (.pa4 p s) (eq_symm (succ_add_left p s))))

/-- Every genuine source pair at diagonal a+b lies below or at the
next diagonal's square. No choice of unseen fields is assumed. -/
theorem paired_ceiling (a b : Term) :
    Derives (lex (positivePair a b) (square (.succ (.add a b)))) := by
  let s := Term.add a b
  have localBound := Derives.mp (shift_le a s (square s)) (left_le_add a b)
  have spike := Derives.mp (strictS (.add (square s) a) (.succ (.add (square s) s))) localBound
  have keep : Derives (lex (.succ (.add (square s) s)) (square (.succ s))) :=
    .mp (lt_rw_right _ (congr_succ (eq_symm (square_block s)))) (left_le_add _ _)
  exact .mp (.mp (leTrans _ _ _) spike) keep

theorem diagonal_separates (a b c d : Term) :
    Derives (.imp (.lt (.add a b) (.add c d)) (.lt (positivePair a b) (positivePair c d))) := by
  let s := Term.add a b
  let t := Term.add c d
  have sq : Derives (.imp (.lt s t) (lex (square (.succ s)) (square t))) :=
    imp_syl (strictS _ _) (square_le _ _)
  have lhs : Derives (.imp (.lt s t) (lex (positivePair a b) (square t))) :=
    imp_syl sq (.mp (leTrans _ _ _) (paired_ceiling a b))
  have rhs : Derives (.lt (square t) (positivePair c d)) :=
    left_le_add _ _
  exact imp_syl lhs (.mp (imp_swap (le_lt_trans _ _ _)) rhs)

theorem square_eq_imp (a b : Term) : Derives (.imp (.eq a b) (.eq (square a) (square b))) := by
  have first := mul_cong_left_imp a b a
  have second := mul_cong_right_imp b a b
  exact imp_mp_ctx (imp_syl first (eq_trans_imp _ _ _)) second

def packedEqual (a b c d : Term) : Form := .eq (positivePair a b) (positivePair c d)
def fieldEqual (a b c d : Term) : Form := .and (.eq a c) (.eq b d)

theorem same_diagonal_cancels (a b c d : Term) :
    Derives (.imp (.eq (.add a b) (.add c d))
      (.imp (packedEqual a b c d) (fieldEqual a b c d))) := by
  let s := Term.add a b
  let t := Term.add c d
  let G := Form.and (.eq s t) (packedEqual a b c d)
  have raw : Derives (.imp G (.eq (.add (square s) a) (.add (square t) c))) :=
    imp_syl (and_right _ _) (.pa2 _ _)
  have align : Derives (.imp G (.eq (.add (square t) c) (.add (square s) c))) :=
    imp_syl (imp_syl (imp_syl (and_left _ _) (eq_symm_imp _ _)) (square_eq_imp _ _))
      (add_cong_left_imp _ _ _)
  have aEq : Derives (.imp G (.eq a c)) :=
    imp_syl (imp_mp_ctx (imp_syl align (eq_tr_right_assumption _ _ _)) raw)
      (add_cancel_left _ _ _)
  have shift : Derives (.imp G (.eq (.add c d) (.add a d))) :=
    imp_syl (imp_syl aEq (eq_symm_imp _ _)) (add_cong_left_imp _ _ _)
  have bEq : Derives (.imp G (.eq b d)) :=
    imp_syl (imp_mp_ctx (imp_syl shift (eq_tr_right_assumption _ _ _)) (and_left _ _))
      (add_cancel_left _ _ _)
  exact discharge_and (and_context aEq bEq)

theorem no_less_if_equal (a b : Term) (q : Form) :
    Derives (.imp (.eq a b) (.imp (.lt a b) q)) :=
  imp_syl (imp_syl (eq_symm_imp _ _) (lt_tr_right_assumption _ _ _))
    (postComp _ (.mp (ex_falso _ _) (lt_irreflexive a)))

theorem pair_injective (a b c d : Term) :
    Derives (.imp (packedEqual a b c d) (fieldEqual a b c d)) := by
  let P := packedEqual a b c d
  let Q := fieldEqual a b c d
  let s := Term.add a b
  let t := Term.add c d
  have left : Derives (.imp P (.imp (.lt s t) Q)) :=
    imp_syl (no_less_if_equal _ _ _) (preComp _ (diagonal_separates a b c d))
  have mid : Derives (.imp P (.imp (.eq s t) Q)) :=
    imp_swap (same_diagonal_cancels a b c d)
  have right : Derives (.imp P (.imp (.lt t s) Q)) :=
    imp_syl (imp_syl (eq_symm_imp _ _) (no_less_if_equal _ _ _))
      (preComp _ (diagonal_separates c d a b))
  have discharge : Derives (.imp P (Form.imp (.or (.eq s t) (.lt t s)) Q)) :=
    imp_swap (or_elim (imp_swap mid) (imp_swap right))
  exact or_ctx (weaken _ (tri_total s t)) left discharge

theorem closed_pair_injective :
    Derives (.all 0 (.all 1 (.all 2 (.all 3
      (.imp (packedEqual (.var 0) (.var 1) (.var 2) (.var 3))
        (fieldEqual (.var 0) (.var 1) (.var 2) (.var 3))))))) :=
  .gen 0 (.gen 1 (.gen 2 (.gen 3 (pair_injective _ _ _ _))))

#print axioms closed_pair_injective
#print axioms diagonal_separates
#print axioms square_le
#print axioms tri_total
#print axioms add_cancel_left
end TMLibPA.PAPairArithmetic

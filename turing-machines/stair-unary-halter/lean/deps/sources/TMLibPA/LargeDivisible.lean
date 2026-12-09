import TMLibPA.BetaInverse

namespace TMLibPA.LargeDivisible
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.LeastOrigin TMLibPA.Euclidean TMLibPA.BetaWrite
open TMLibPA.BetaAppend TMLibPA.BetaInverse
set_option autoImplicit false

theorem divides_intro (iq : Nat) (m a k : Term) (hm : iq ∉ m.vars) (ha : iq ∉ a.vars) :
    Derives (.imp (.eq a (.mul k m)) (Divides iq m a)) := by
  let F := Form.eq a (.mul (.var iq) m)
  have e := ex_enter iq k F (show SafeSubst iq k F from trivial)
  have h : F.subst iq k = .eq a (.mul k m) := by
    simp [F,Form.subst,Term.subst,term_subst_fixed _ _ _ hm,term_subst_fixed _ _ _ ha]
  rwa [h] at e

theorem divides_mul_right (iq : Nat) (m a b : Term)
    (hm : iq ∉ m.vars) (ha : iq ∉ a.vars) (hb : iq ∉ b.vars) :
    Derives (.imp (Divides iq m a) (Divides iq m (.mul a b))) := by
  let k := Term.var iq
  have rhs : Derives (.eq (.mul (.mul k m) b) (.mul (.mul k b) m)) := mul_swap_ends _ _ _
  have e := imp_syl (mul_cong_left_imp a (.mul k m) b) (eq_tr_right _ rhs)
  have hp := divides_intro iq m (.mul a b) (.mul k b) hm (by simp [Term.vars,ha,hb])
  exact from_exists iq (by simp [Divides,Form.ex,Form.freeVars]) (imp_syl e hp)

def dividesEarlier (n a : Term) : Form := .bAll 2 n (Divides 3 (.succ (.var 2)) a)
def current (n a : Term) : Form := .and (.lt (.var 4) a) (dividesEarlier n a)
def large (n : Term) : Form := .ex 1 (current n (.var 1))

theorem large_seed : Derives (large .zero) := by
  let Q := current .zero (.var 1)
  let A := Term.var 4
  let a := Term.succ A
  have R : Derives (dividesEarlier .zero a) :=
    .gen 2 (.mp (ex_falso _ _) (.ltZero _))
  have P : Derives (current .zero a) := and_intro (lt_succ_self A) R
  have h : Q.subst 1 a = current .zero a := rfl
  have E := ex_enter 1 a Q ((TMLibPA.RelationalLet.safeCheck_exact _ _ _).mp (by decide : TMLibPA.RelationalLet.safeCheck 1 a Q = true))
  rw [h] at E
  exact .mp E P

theorem large_step : Derives (.imp (large (.var 0)) (large (.succ (.var 0)))) := by
  let n := Term.var 0
  let a := Term.var 1
  let A := Term.var 4
  let m := Term.succ n
  let a' := Term.mul a m
  let P := current n a
  let C := Form.and P (.lt (.var 2) m)
  let D := Divides 3 (.succ (.var 2)) a'
  have keepA : Derives (.imp P (.lt A a')) := by
    have F : Derives (lex a a') := .mp (lt_rw_right a (congr_succ (eq_symm (.pa6 a n))))
      (right_le_add _ _)
    exact imp_syl (and_left _ _) (.mp (imp_swap (lt_le_trans _ _ _)) F)
  have old : Derives (.imp P (.imp (.lt (.var 2) n) (Divides 3 (.succ (.var 2)) a))) := by
    have g := Derives.allElim 2 (.var 2)
      (.imp (.lt (.var 2) n) (Divides 3 (.succ (.var 2)) a)) (safeSubst_var_self _ _)
    rw [form_subst_var_self] at g
    exact imp_syl (and_right _ _) g
  have extrap : Derives (.imp P (.imp (.lt (.var 2) n) D)) :=
    imp_syl old (postComp _ (divides_mul_right 3 (.succ (.var 2)) a m
      (by decide) (by decide) (by decide)))
  have direct : Derives (Divides 3 m a') :=
    .mp (divides_intro 3 m a' a (by decide) (by decide)) (.eqRefl _)
  have transfer : Derives (.imp (.eq (.var 2) n) D) := by
    let Q := Divides 3 (.succ (.var 2)) a'
    have g := Derives.eqSubst 2 n (.var 2) Q ((TMLibPA.RelationalLet.safeCheck_exact _ _ _).mp (by decide : TMLibPA.RelationalLet.safeCheck 2 n Q = true)) (safeSubst_var_self _ _)
    have he : Q.subst 2 n = Divides 3 m a' := rfl
    rw [he,form_subst_var_self] at g
    exact imp_mp_ctx (imp_syl (eq_symm_imp _ _) g) (weaken _ direct)
  have cur : Derives (.imp C D) :=
    or_ctx (imp_syl (and_right _ _) (iff_mp (.ltSucc _ _))) (imp_syl (and_left _ _) extrap)
      (weaken _ transfer)
  have hAll : Derives (.imp P (dividesEarlier m a')) :=
    to_context_all 2 (by decide) (discharge_and cur)
  have certificate : Derives (.imp P (current m a')) := and_context keepA hAll
  let Q := current m a
  have e := ex_enter 1 a' Q ((TMLibPA.RelationalLet.safeCheck_exact _ _ _).mp (by decide : TMLibPA.RelationalLet.safeCheck 1 a' Q = true))
  have h : Q.subst 1 a' = current m a' := rfl
  rw [h] at e
  exact from_exists 1 (by decide) (imp_syl certificate e)

theorem large_divisible : Derives (.all 4 (.all 0 (large (.var 0)))) := by
  let P := large (.var 0)
  have base : Derives (P.subst 0 .zero) := large_seed
  have step : Derives (.imp P (P.subst 0 (.succ (.var 0)))) := large_step
  have d := Derives.mp (Derives.mp (Derives.ind 0 P (safeSubst_of_vars_nil _ rfl _) (safe_successor_self _ _))
    base) (.gen 0 step)
  exact .gen 4 d

#print axioms large_divisible
end TMLibPA.LargeDivisible

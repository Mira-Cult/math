import TMLibPA.LargeDivisible

namespace TMLibPA.BetaGap
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.LeastOrigin TMLibPA.Euclidean
open TMLibPA.BetaWrite TMLibPA.BetaAppend TMLibPA.BetaInverse TMLibPA.LargeDivisible
set_option autoImplicit false

def inverseW (x e k : Term) : Term :=
  .mul (.add x (.succ e)) (betaM (.add x (.succ e)) (.mul e k))
def inverseK (x e k : Term) : Term :=
  .add (.mul x (betaM (.add x (.succ e)) (.mul e k))) e

theorem true_raw_inverse (x N c e k : Term) :
    Derives (.imp (.and (.eq N (.add x (.succ e))) (.eq c (.mul k (.succ e))))
       (Inverse (betaM x c) (inverseW x e k) (inverseK x e k) (betaM N c))) := by
  let d := Term.succ e
  let N0 := Term.add x d
  let c0 := Term.mul d k
  let D := Form.and (.eq N N0) (.eq c (.mul k d))
  let w := inverseW x e k
  let h := inverseK x e k
  have ce : Derives (.imp D (.eq c c0)) :=
    imp_syl (and_right _ _) (eq_tr_right _ (mul_comm_explicit k d))
  have old : Derives (.imp D (.eq (betaM x c) (betaM x c0))) :=
    imp_syl ce (imp_syl (mul_cong_right_imp _ _ _) (succ_eq_imp _ _))
  have later : Derives (.imp D (.eq (betaM N c) (betaM N0 c0))) := by
    have nfix : Derives (.imp D (.eq (.mul N c) (.mul N0 c))) :=
      imp_syl (and_left _ _) (mul_cong_left_imp _ _ _)
    have cfix : Derives (.imp D (.eq (.mul N0 c) (.mul N0 c0))) :=
      imp_syl ce (mul_cong_right_imp _ _ _)
    exact imp_syl (imp_mp_ctx (imp_syl nfix (eq_trans_imp _ _ _)) cfix) (succ_eq_imp _ _)
  have lif : Derives (.imp D (.eq (.mul (betaM x c) w) (.mul (betaM x c0) w))) :=
    imp_syl old (mul_cong_left_imp _ _ _)
  have exact_eq : Derives (.eq (.mul (betaM x c0) w) (.succ (.mul h (betaM N0 c0)))) :=
    fixed_beta_inverse x e k
  have H : Derives (.imp D (.eq (.mul (betaM x c) w) (.succ (.mul h (betaM N0 c0))))) :=
    imp_syl lif (eq_tr_right _ exact_eq)
  have Rhs : Derives (.imp D (.eq (.succ (.mul h (betaM N0 c0))) (.succ (.mul h (betaM N c))))) :=
    imp_syl (imp_syl later (eq_symm_imp _ _))
      (imp_syl (mul_cong_right_imp _ _ _) (succ_eq_imp _ _))
  exact imp_mp_ctx (imp_syl H (eq_trans_imp _ _ _)) Rhs

def hasInverse (iv ih : Nat) (m M : Term) : Form :=
  .ex iv (.ex ih (Inverse m (.var iv) (.var ih) M))

theorem inverse_enter (iv ih : Nat) (m M v h : Term)
    (ne : iv≠ih)
    (vm : iv ∉ m.vars) (vM : iv ∉ M.vars)
    (hm : ih ∉ m.vars) (hM : ih ∉ M.vars) (hv : ih ∉ v.vars) :
    Derives (.imp (Inverse m v h M) (hasInverse iv ih m M)) := by
  let p := Inverse m v (.var ih) M
  have H := ex_enter ih h p (show SafeSubst ih h p from trivial)
  have subH : p.subst ih h = Inverse m v h M := by
    simp [p,Inverse,Form.subst,Term.subst,term_subst_fixed _ _ _ hm,
      term_subst_fixed _ _ _ hM,term_subst_fixed _ _ _ hv]
  rw [subH] at H
  let q := Form.ex ih (Inverse m (.var iv) (.var ih) M)
  have V := ex_enter iv v q (show SafeSubst iv v q from Or.inr ⟨hv,trivial⟩)
  have subV : q.subst iv v = Form.ex ih p := by
    simp [q,p,Inverse,Form.ex,Form.subst,Term.subst,Ne.symm ne,
      term_subst_fixed _ _ _ vm,term_subst_fixed _ _ _ vM]
  rw [subV] at V
  exact imp_syl H V

def c := Term.var 3
def n := Term.var 4
def i := Term.var 11
def e := Term.var 20
def k := Term.var 7
def NN := Term.succ n
def X := Term.succ i
def coeffCovers : Form := .bAll 6 n (Divides 7 (.succ (.var 6)) c)
def gapWitness : Form := .eq (.add X e) n
def prefixInverse : Form := hasInverse 24 25 (betaM X c) (betaM NN c)

theorem raw_gap_carries :
    Derives (.imp gapWitness (.and (.lt e n) (.eq NN (.add X (.succ e))))) := by
  have ge : Derives (.imp gapWitness (.lt e n)) := by
    have Hv := right_le_add i e
    have L : Derives (.lt e (.add X e)) :=
      .mp (lt_rw_right _ (eq_symm (succ_add i e))) Hv
    exact imp_mp_ctx (lt_tr_right_assumption _ _ _) (weaken _ L)
  have eq : Derives (.imp gapWitness (.eq NN (.add X (.succ e)))) :=
    imp_syl (imp_syl (eq_symm_imp _ _) (succ_eq_imp _ _))
      (eq_tr_right _ (eq_symm (.pa4 _ _)))
  exact and_context ge eq

theorem inverse_from_coeff_cover :
    Derives (.imp coeffCovers (.imp (.lt i n) prefixInverse)) := by
  let C := Form.and coeffCovers gapWitness
  let d := Divides 7 (.succ e) c
  have row : Derives (.imp C d) := by
    let p := Form.imp (.lt (.var 6) n) (Divides 7 (.succ (.var 6)) c)
    have AF : SafeSubst 6 e p := ⟨trivial,Or.inr ⟨by decide,trivial⟩⟩
    have T := Derives.allElim 6 e p AF
    have TS : p.subst 6 e = .imp (.lt e n) d := rfl
    rw [TS] at T
    exact imp_mp_ctx (imp_syl (and_left _ _) T)
      (imp_syl (imp_syl (and_right _ _) raw_gap_carries) (and_left _ _))
  have inverse : Derives (.imp (Form.and C (.eq c (.mul k (.succ e)))) prefixInverse) := by
    have rawn : Derives (.imp (Form.and C (.eq c (.mul k (.succ e)))) (.eq NN (.add X (.succ e)))) :=
      imp_syl (imp_syl (imp_syl (and_left _ _) (and_right _ _)) raw_gap_carries) (and_right _ _)
    have T := true_raw_inverse X NN c e k
    have U := inverse_enter 24 25 (betaM X c) (betaM NN c) (inverseW X e k) (inverseK X e k)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    exact imp_syl (imp_syl (and_context rawn (and_right _ _)) T) U
  have dischargeK := from_exists 7
    (show 7 ∉ (Form.imp C prefixInverse).freeVars from by decide)
    (imp_swap (discharge_and inverse))
  have emit : Derives (.imp C prefixInverse) := imp_mp_ctx (imp_syl row dischargeK) (imp_id C)
  have dis := from_exists 20
    (show 20 ∉ (Form.imp coeffCovers prefixInverse).freeVars from by decide)
    (imp_swap (discharge_and emit))
  have gap : Derives (.imp (.lt i n) (Gap 20 X n)) :=
    imp_syl (strictS _ _) (add_difference 20 X n (by decide) (by decide))
  exact imp_swap (imp_syl gap dis)

#print axioms inverse_from_coeff_cover
end TMLibPA.BetaGap

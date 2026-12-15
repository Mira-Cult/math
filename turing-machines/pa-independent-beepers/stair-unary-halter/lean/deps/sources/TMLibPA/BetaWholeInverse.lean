import TMLibPA.BetaGap
import TMLibPA.BoundedObjectInduction

namespace TMLibPA.BetaWholeInverse
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.QuantifierBounds TMLibPA.LeastOrigin TMLibPA.Euclidean TMLibPA.RelationalLet
open TMLibPA.BetaWrite TMLibPA.BetaAppend TMLibPA.BetaInverse TMLibPA.LargeDivisible
set_option autoImplicit false

abbrev n := Term.var 4
abbrev c := Term.var 3
def j := Term.var 26
def m (t : Term) : Term := betaM (.succ t) c
def U := Term.var 14
def V := Term.var 16
def H := Term.var 17
def v := Term.var 24
def h := Term.var 25

def covers (len u : Term) : Form := .bAll 11 len (Divides 15 (m (.var 11)) u)
def triple (len u v h : Term) : Form := .and (covers len u) (Inverse u v h (m n))
def offers (len : Term) : Form := .ex 14 (.ex 16 (.ex 17 (triple len U V H)))

theorem covers_mul_step :
    Derives (.imp (covers j U) (covers (.succ j) (.mul U (m j)))) := by
  let J := Term.var 11
  let a' := Term.mul U (m j)
  let P := covers j U
  let C := Form.and P (.lt J (.succ j))
  let D := Divides 15 (m J) a'
  have openOld : Derives (.imp P (.imp (.lt J j) (Divides 15 (m J) U))) := by
    have H := Derives.allElim 11 J (.imp (.lt J j) (Divides 15 (m J) U)) (safeSubst_var_self _ _)
    simpa [J,P,covers,form_subst_var_self,Form.bAll] using H
  have fromOld : Derives (.imp P (.imp (.lt J j) D)) :=
    imp_syl openOld (postComp _ (divides_mul_right 15 (m J) U (m j)
      (by decide) (by decide) (by decide)))
  have atNew : Derives (Divides 15 (m j) a') :=
    .mp (divides_intro 15 (m j) a' U (by decide) (by decide)) (.eqRefl _)
  have current : Derives (.imp (.eq J j) D) := by
    have r : SafeSubst 11 j D := (safeCheck_exact _ _ _).mp (by decide)
    have raw := Derives.eqSubst 11 j J D r (safeSubst_var_self _ _)
    have s : D.subst 11 j = Divides 15 (m j) a' := rfl
    rw [s,show J=Term.var 11 from rfl,form_subst_var_self] at raw
    exact imp_mp_ctx (imp_syl (eq_symm_imp _ _) raw) (weaken _ atNew)
  have cases := imp_syl (and_right P (Form.lt J (.succ j))) (iff_mp (.ltSucc J j))
  have next := or_ctx cases (imp_syl (and_left _ _) fromOld) (weaken C current)
  exact to_context_all 11 (by decide) (discharge_and next)

def nU : Term := .mul U (m j)
def nV : Term := .mul V v
def nH : Term := mergedHigh H h (m n)

theorem offer_seed : Derives (offers .zero) := by
  let p := triple .zero (.num 1) (.num 1) H
  let q := Form.ex 17 (triple .zero (.num 1) V H)
  let r := Form.ex 16 (.ex 17 (triple .zero U V H))
  have cover : Derives (covers .zero (.num 1)) :=
    .gen 11 (.mp (ex_falso _ _) (.ltZero _))
  have I : Derives (Inverse (.num 1) (.num 1) .zero (m n)) := by
    have e : Derives (.eq (.mul (.num 1) (.num 1)) (.num 1)) :=
      eq_trans (.pa6 _ _) (eq_trans (congr_add_left _ (.pa5 _)) (zero_add _))
    exact eq_trans e (congr_succ (eq_symm (zero_mul _)))
  have atH := ex_enter 17 .zero p (safeSubst_of_vars_nil _ rfl _)
  have atV := ex_enter 16 (.num 1) q (safeSubst_of_vars_nil _ rfl _)
  have atU := ex_enter 14 (.num 1) r (safeSubst_of_vars_nil _ rfl _)
  exact .mp atU (.mp atV (.mp atH (and_intro cover I)))

theorem offer_new (a : Form) (data : Derives (.imp a (triple (.succ j) nU nV nH))) :
    Derives (.imp a (offers (.succ j))) := by
  let p := triple (.succ j) nU nV H
  let q := Form.ex 17 (triple (.succ j) nU V H)
  let r := Form.ex 16 (.ex 17 (triple (.succ j) U V H))
  have safeP : SafeSubst 17 nH p := (safeCheck_exact _ _ _).mp (by decide)
  have safeQ : SafeSubst 16 nV q := (safeCheck_exact _ _ _).mp (by decide)
  have safeR : SafeSubst 14 nU r := (safeCheck_exact _ _ _).mp (by decide)
  have P := ex_enter 17 nH p safeP
  have Q := ex_enter 16 nV q safeQ
  have R := ex_enter 14 nU r safeR
  exact imp_syl data (imp_syl P (imp_syl Q R))

def covered := TMLibPA.BetaGap.coeffCovers
def below := Form.lt j n
def localInv := Inverse (m j) v h (m n)

theorem offer_step : Derives (.imp covered (.imp below (.imp (offers j) (offers (.succ j))))) := by
  let P := triple j U V H
  let C := Form.and P localInv
  let R := offers (.succ j)
  have T : Derives (.imp C (triple (.succ j) nU nV nH)) := by
    have cover : Derives (.imp C (covers (.succ j) nU)) :=
      imp_syl (imp_syl (and_left _ _) (and_left _ _)) covers_mul_step
    have leftI : Derives (.imp C (Inverse U V H (m n))) :=
      imp_syl (and_left _ _) (and_right _ _)
    have I := imp_mp_ctx (imp_syl leftI (merge_inverse (m n) U V H (m j) v h)) (and_right _ _)
    exact and_context cover I
  have build := offer_new C T
  have exposed : Derives (.imp (TMLibPA.BetaGap.hasInverse 24 25 (m j) (m n)) (.imp P R)) :=
    from_exists 24 (by decide) (from_exists 25 (by decide) (imp_swap (discharge_and build)))
  have atJ : Derives (.imp covered (.imp below (TMLibPA.BetaGap.hasInverse 24 25 (m j) (m n)))) := by
    have A := to_context_all 11
      (show 11 ∉ covered.freeVars from by decide) TMLibPA.BetaGap.inverse_from_coeff_cover
    let body := Form.imp (.lt (.var 11) n) TMLibPA.BetaGap.prefixInverse
    have safe : SafeSubst 11 j body := (safeCheck_exact _ _ _).mp (by decide)
    have B := Derives.allElim 11 j body safe
    change Derives (.imp covered (Form.all 11 body)) at A
    exact imp_syl A B
  let G := Form.and covered below
  have Ginv : Derives (.imp G (TMLibPA.BetaGap.hasInverse 24 25 (m j) (m n))) :=
    imp_mp_ctx (imp_syl (and_left _ _) atJ) (and_right _ _)
  have old : Derives (.imp P (.imp G R)) := imp_swap (imp_syl Ginv exposed)
  have closed := from_exists 14 (show 14 ∉ (Form.imp G R).freeVars from by decide)
    (from_exists 16 (show 16 ∉ (Form.imp G R).freeVars from by decide)
      (from_exists 17 (show 17 ∉ (Form.imp G R).freeVars from by decide) old))
  exact discharge_and (imp_swap closed)

/-- In original object PA, a genuine divisible coefficient supplies ONE
common multiplier for all rows before n and ONE inverse at the actual
new n. No independent per-row numeral assumptions remain. -/
theorem common_inverse_exists : Derives (.imp covered (offers n)) := by
  let F := offers j
  let cell : Form := .imp (.lt j (.succ n)) F
  have W : Derives (.imp covered (Form.all 26 cell)) :=
    TMLibPA.BoundedObjectInduction.bounded 26 covered F n
      (by decide) (by decide) (weaken _ offer_seed) offer_step
  have safe : SafeSubst 26 n cell := (safeCheck_exact _ _ _).mp (by decide)
  have read := Derives.allElim 26 n cell safe
  exact imp_mp_ctx (imp_syl W read) (weaken _ (lt_succ_self _))

#print axioms common_inverse_exists
end TMLibPA.BetaWholeInverse

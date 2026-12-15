import TMLibPA.BetaAppend

namespace TMLibPA.BetaInverse
open BeeperPA.Spec.PA BeeperPA.PAControls TMLibPA.CertifiedArithmetic
open TMLibPA.Euclidean TMLibPA.BetaWrite TMLibPA.BetaAppend
set_option autoImplicit false

theorem mul_swap_ends (a b c : Term) :
    Derives (.eq (.mul (.mul a b) c) (.mul (.mul a c) b)) :=
  eq_trans (mul_assoc_explicit _ _ _) (eq_trans
    (congr_mul_right _ (mul_comm_explicit _ _)) (eq_symm (mul_assoc_explicit _ _ _)))

theorem mul_four_exchange (d N e k : Term) :
    Derives (.eq (.mul d (.mul N (.mul e k))) (.mul e (.mul N (.mul d k)))) := by
  have one : Derives (.eq (.mul d (.mul N (.mul e k))) (.mul (.mul d N) (.mul e k))) :=
    eq_symm (mul_assoc_explicit _ _ _)
  have two : Derives (.eq (.mul (.mul d N) (.mul e k))
      (.mul (.mul (.mul d N) e) k)) := eq_symm (mul_assoc_explicit _ _ _)
  have three : Derives (.eq (.mul (.mul d N) e) (.mul (.mul e N) d)) :=
    eq_trans (mul_swap_ends _ _ _) (eq_trans (congr_mul_left _ (mul_comm_explicit _ _))
      (mul_swap_ends _ _ _))
  have four : Derives (.eq (.mul (.mul (.mul e N) d) k) (.mul e (.mul N (.mul d k)))) :=
    eq_trans (mul_assoc_explicit _ _ _) (mul_assoc_explicit _ _ _)
  exact eq_trans one (eq_trans two (eq_trans (congr_mul_left k three) four))

def betaM (x c : Term) : Term := .succ (.mul x c)

theorem old_times_late (x d c : Term) :
    Derives (.eq (.mul (betaM x c) (.add x d))
      (.add (.mul x (betaM (.add x d) c)) d)) := by
  let N := Term.add x d
  have h0 := succ_mul_left (.mul x c) N
  have h1 : Derives (.eq (.mul (.mul x c) N) (.mul x (.mul N c))) :=
    eq_trans (mul_assoc_explicit _ _ _) (congr_mul_right _ (mul_comm_explicit _ _))
  exact eq_trans h0 (eq_trans (congr_add_left N h1) (eq_trans
    (eq_symm (add_assoc_explicit _ _ _)) (congr_add_left d (eq_symm (.pa6 _ _)))))

theorem gap_inverse (N e k : Term) :
    let d := Term.succ e
    let c := Term.mul d k
    let M := betaM N c
    let I := betaM N (.mul e k)
    Derives (.eq (.mul d I) (.succ (.mul e M))) := by
  intro d c M I
  have first := Derives.pa6 d (.mul N (.mul e k))
  have flip := mul_four_exchange d N e k
  have second : Derives (.eq (.add (.mul e (.mul N c)) d) (.succ (.mul e M))) :=
    eq_trans (.pa4 _ _) (congr_succ (eq_symm (.pa6 _ _)))
  exact eq_trans first (eq_trans (congr_add_left d flip) second)

/-- Constructive inverse for two genuine β moduli. x is i+1; x+S e
is n+1; c=(S e)*k. Only the real divisibility of c by n−i is needed.
The witness is subtraction-free. -/
theorem fixed_beta_inverse (x e k : Term) :
    let d := Term.succ e
    let c := Term.mul d k
    let N := Term.add x d
    let I := betaM N (.mul e k)
    Inverse (betaM x c) (.mul N I) (.add (.mul x I) e) (betaM N c)
      |> Derives := by
  intro d c N I
  let m := betaM x c
  let M := betaM N c
  have first : Derives (.eq (.mul m (.mul N I)) (.mul (.add (.mul x M) d) I)) :=
    eq_trans (eq_symm (mul_assoc_explicit _ _ _))
      (congr_mul_left I (old_times_late x d c))
  have second : Derives (.eq (.mul (.add (.mul x M) d) I)
      (.add (.mul (.mul x I) M) (.succ (.mul e M)))) :=
    eq_trans (add_mul_first _ _ _) (congr_add
      (mul_swap_ends x M I) (gap_inverse N e k))
  have third : Derives (.eq (.add (.mul (.mul x I) M) (.succ (.mul e M)))
      (.succ (.mul (.add (.mul x I) e) M))) :=
    eq_trans (.pa4 _ _) (congr_succ (eq_symm (add_mul_first _ _ _)))
  exact eq_trans first (eq_trans second third)

theorem mul_swap_middle (a b c d : Term) :
    Derives (.eq (.mul (.mul a b) (.mul c d)) (.mul (.mul a c) (.mul b d))) :=
  eq_trans (eq_symm (mul_assoc_explicit (.mul a b) c d))
    (eq_trans (congr_mul_left d (mul_swap_ends a b c)) (mul_assoc_explicit (.mul a c) b d))

def mergedHigh (a b m : Term) : Term := .add (.add (.mul (.mul a b) m) b) a

theorem power_one_mul (a b m : Term) :
    Derives (.eq (.mul (.succ (.mul a m)) (.succ (.mul b m)))
      (.succ (.mul (mergedHigh a b m) m))) := by
  let A := Term.mul a m
  let B := Term.mul b m
  let Q := Term.mul (.mul a b) m
  have e1 := Derives.pa6 (.succ A) B
  have e2 : Derives (.eq (.mul (.succ A) B) (.add (.mul Q m) B)) :=
    eq_trans (succ_mul_left _ _) (congr_add_left _
      (eq_trans (mul_swap_middle _ _ _ _) (eq_symm (mul_assoc_explicit _ _ _))))
  have e3 : Derives (.eq (.add (.add (.mul Q m) B) (.succ A)) (.succ (.mul (mergedHigh a b m) m))) :=
    eq_trans (.pa4 _ _) (congr_succ (eq_trans
      (congr_add_left A (eq_symm (add_mul_first _ _ _)))
      (eq_symm (add_mul_first _ _ _))))
  exact eq_trans e1 (eq_trans (congr_add_left _ e2) e3)

theorem merge_inverse (m U V a u v b : Term) :
    Derives (.imp (Inverse U V a m) (.imp (Inverse u v b m)
      (Inverse (.mul U u) (.mul V v) (mergedHigh a b m) m))) := by
  let p := Inverse U V a m
  let q := Inverse u v b m
  let C := Form.and p q
  let L := Term.mul (.mul U u) (.mul V v)
  let U0 := Term.mul U V
  let V0 := Term.mul u v
  let U1 := Term.succ (.mul a m)
  let V1 := Term.succ (.mul b m)
  have one : Derives (.imp C (.eq L (.mul U1 V0))) :=
    imp_syl (imp_syl (and_left _ _) (mul_cong_left_imp _ _ _))
      (eq_tr_left _ (eq_symm (mul_swap_middle _ _ _ _)))
  have two : Derives (.imp C (.eq (.mul U1 V0) (.mul U1 V1))) :=
    imp_syl (and_right _ _) (mul_cong_right_imp _ _ _)
  have three := imp_mp_ctx (imp_syl one (eq_trans_imp _ _ _)) two
  exact discharge_and (imp_syl three (eq_tr_right _ (power_one_mul a b m)))

/-- Concrete authenticated composition: 3·5 and 5·3 are each 1 mod
7, and the retained pair gives 15·15 with quotient-collateral 32. -/
theorem real_inverse_pair : Derives (Inverse (.num 15) (.num 15) (.num 32) (.num 7)) := by
  have e : Derives (Inverse (.num 3) (.num 5) (.num 2) (.num 7)) := by
    exact derives_closed_eq (by decide) (by decide) (by decide)
  have f : Derives (Inverse (.num 5) (.num 3) (.num 2) (.num 7)) := by
    exact derives_closed_eq (by decide) (by decide) (by decide)
  have H := Derives.mp (Derives.mp (merge_inverse (.num 7) (.num 3) (.num 5) (.num 2)
    (.num 5) (.num 3) (.num 2)) e) f
  exact Derives.mp (eq_tr_right _ (derives_closed_eq
    (by decide : (.succ (.mul (mergedHigh (.num 2) (.num 2) (.num 7)) (.num 7)) : Term).vars = [])
    (by decide) (by decide)))
    (Derives.mp (eq_tr_left _ (derives_closed_eq
      (by decide : (Term.mul (.num 3) (.num 5) |> fun x => Term.mul x (Term.mul (.num 5) (.num 3))).vars = [])
      (by decide) (by decide))) H)

#print axioms real_inverse_pair
#print axioms merge_inverse
#print axioms fixed_beta_inverse
end TMLibPA.BetaInverse

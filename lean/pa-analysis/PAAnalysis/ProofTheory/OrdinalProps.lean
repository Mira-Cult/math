import PAAnalysis.Ordinal

/-!
# Ordinal Arithmetic, Norm Bounds, and Fast-Growing Hierarchy Properties (`< ε₀`)

Self-contained ordinal lemmas on `BeeperPA.Ordinal.E0` (`import Init` only) supporting:
1. Cut-elimination in Buchholz's normed infinitary Tait calculus (`ω^μ + β`, `norm` bounds).
2. Strict monotonicity and fundamental-sequence dominance of the Fast-Growing Hierarchy `E0.F`.
3. Witness-bounding ordinal lift `liftOrd deg α = addNat (shiftExp1 α) (deg + 2)`.
-/

set_option autoImplicit false

namespace BeeperPA.CutElim

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0

/-! ## 1. Basic Order, `Nat.max` Bridge, and `maxE0` Helpers -/

theorem nat_max_eq_max (a b : Nat) : Nat.max a b = max a b := rfl

theorem nat_max_le_iff {a b c : Nat} : Nat.max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  change max a b ≤ c ↔ a ≤ c ∧ b ≤ c
  exact Nat.max_le

def maxE0 (a b : E0) : E0 := if a < b then b else a

theorem le_refl_e0 (a : E0) : a ≤ a := le_iff_lt_or_eq.mpr (.inr rfl)

theorem le_of_lt_e0 {a b : E0} (h : a < b) : a ≤ b := le_iff_lt_or_eq.mpr (.inl h)

theorem lt_of_lt_of_le_e0 {a b c : E0} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases le_iff_lt_or_eq.mp h2 with hlt | rfl
  · exact lt_trans h1 hlt
  · exact h1

theorem lt_of_le_of_lt_e0 {a b c : E0} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases le_iff_lt_or_eq.mp h1 with hlt | rfl
  · exact lt_trans hlt h2
  · exact h2

theorem le_trans_e0 {a b c : E0} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases le_iff_lt_or_eq.mp h1 with hlt1 | rfl
  · exact le_of_lt_e0 (lt_of_lt_of_le_e0 hlt1 h2)
  · exact h2

theorem not_lt_iff_le {a b : E0} : ¬ (a < b) ↔ b ≤ a := by
  change ¬ (RawE0.ltb a.val b.val = true) ↔ RawE0.ltb a.val b.val = false
  cases RawE0.ltb a.val b.val <;> simp

theorem le_maxE0_left (a b : E0) : a ≤ maxE0 a b := by
  unfold maxE0; split
  · next h => exact le_of_lt_e0 h
  · exact le_refl_e0 a

theorem le_maxE0_right (a b : E0) : b ≤ maxE0 a b := by
  unfold maxE0; split
  · exact le_refl_e0 b
  · next h => exact not_lt_iff_le.mp h

theorem maxE0_lt {a b c : E0} (ha : a < c) (hb : b < c) : maxE0 a b < c := by
  unfold maxE0; split <;> assumption

theorem norm_maxE0_le {a b : E0} {k : Nat} (ha : norm a ≤ k) (hb : norm b ≤ k) :
    norm (maxE0 a b) ≤ k := by
  unfold maxE0; split <;> assumption

/-! ## 2. Raw CNF Structural Helpers (`norm`, `rawAdd`, `omegaPow`, `ofNat`, `addNat`) -/

@[simp] theorem rawNorm_zero : rawNorm .zero = 0 := by
  rw [rawNorm]

theorem rawNorm_cons (e r : RawE0) :
    rawNorm (.cons e r) =
      max (max ((countRun e r).1 + 1) (rawNorm e)) (rawNorm (countRun e r).2) := by
  rw [rawNorm]

theorem rawNorm_exp_le (e r : RawE0) : rawNorm e ≤ rawNorm (.cons e r) := by
  rw [rawNorm_cons]
  omega

private theorem countRun_cons (e e' r' : RawE0) :
    countRun e (.cons e' r') =
      if e' == e then ((countRun e r').1 + 1, (countRun e r').2) else (0, .cons e' r') := rfl

theorem rawNorm_tail_le : (e r : RawE0) → rawNorm r ≤ rawNorm (.cons e r)
  | _, .zero => by rw [rawNorm_zero]; exact Nat.zero_le _
  | e, .cons e' r' => by
    rw [rawNorm_cons e (.cons e' r'), countRun_cons]
    by_cases h : (e' == e) = true
    · simp only [h, ↓reduceIte]
      have heq : e' = e := eq_of_beq h
      subst heq
      rw [rawNorm_cons]
      omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      omega

theorem countRun_le_rawNorm (e r : RawE0) :
    (countRun e (.cons e r)).1 ≤ rawNorm (.cons e r) := by
  rw [rawNorm_cons]
  simp only [countRun, beq_self_eq_true, ↓reduceIte]
  omega

theorem countRun_isCNF (target : RawE0) : (w : RawE0) →
    RawE0.isCNF w = true → RawE0.isCNF (countRun target w).2 = true
  | .zero, _ => rfl
  | .cons e' r', hw => by
    simp only [countRun]
    by_cases h : (e' == target) = true
    · simp only [h, ↓reduceIte]
      exact countRun_isCNF target r' (isCNF_tail hw).2
    · simp [h, hw]

theorem norm_zero_eq : norm (0 : E0) = 0 := by
  change rawNorm .zero = 0
  rw [rawNorm_zero]

theorem norm_one_eq : norm (1 : E0) = 1 := by
  change rawNorm (.cons .zero .zero) = 1
  rw [rawNorm_cons]; simp [countRun]

theorem norm_omega_eq : norm E0.omega = 1 := by
  change rawNorm (.cons (.cons .zero .zero) .zero) = 1
  rw [rawNorm_cons, rawNorm_cons]; simp [countRun]

theorem norm_omegaPow (a : E0) : norm (omegaPow a) = max 1 (norm a) := by
  change rawNorm (.cons a.val .zero) = max 1 (rawNorm a.val)
  rw [rawNorm_cons]; simp [countRun]

theorem omegaPow_lt_omegaPow {a b : E0} (h : a < b) : omegaPow a < omegaPow b := by
  change RawE0.ltb (.cons a.val .zero) (.cons b.val .zero) = true
  change RawE0.ltb a.val b.val = true at h
  simp only [RawE0.ltb]
  have hne : a.val ≠ b.val := by
    intro heq; rw [heq, RawE0.ltb_irrefl] at h; exact nomatch h
  rw [beq_false_of_ne hne]
  exact h

theorem omegaPow_le_omegaPow {a b : E0} (h : a ≤ b) : omegaPow a ≤ omegaPow b := by
  rcases le_iff_lt_or_eq.mp h with hlt | rfl
  · exact le_of_lt_e0 (omegaPow_lt_omegaPow hlt)
  · exact le_refl_e0 _

theorem one_le_omegaPow (a : E0) : (1 : E0) ≤ omegaPow a :=
  omegaPow_le_omegaPow (zero_le a)

def iterOmegaPow : Nat → E0 → E0
  | 0,     a => a
  | r + 1, a => iterOmegaPow r (omegaPow a)

private theorem raw_lt_cons_any : (x r : RawE0) → RawE0.ltb x (.cons x r) = true
  | .zero, _ => rfl
  | .cons e re, _ => by
    simp only [RawE0.ltb]
    have hne : e ≠ .cons e re := by
      intro h
      have hsz := congrArg sizeOf h
      simp only [RawE0.cons.sizeOf_spec] at hsz
      omega
    rw [beq_false_of_ne hne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact raw_lt_cons_any e re

theorem lt_omegaPow_self (a : E0) : a < omegaPow a :=
  raw_lt_cons_any a.val .zero

theorem rawAdd_zero_right : (x : RawE0) → rawAdd x .zero = x
  | .zero => rfl
  | .cons _ _ => rfl

theorem add_zero_e0 (a : E0) : a + 0 = a :=
  Subtype.ext (rawAdd_zero_right a.val)

theorem zero_add_e0 (a : E0) : 0 + a = a := rfl

theorem raw_lt_add_one : (x : RawE0) → RawE0.ltb x (rawAdd x (.cons .zero .zero)) = true
  | .zero => rfl
  | .cons e r => by
    simp only [rawAdd]
    have hnl : RawE0.ltb e .zero = false := by cases e <;> rfl
    rw [hnl]
    simp only [Bool.false_eq_true, ↓reduceIte, RawE0.ltb, beq_self_eq_true]
    exact raw_lt_add_one r

theorem lt_add_one (a : E0) : a < a + 1 :=
  raw_lt_add_one a.val

theorem add_one_ne_zero (a : E0) : a + 1 ≠ 0 := by
  intro h
  exact not_lt_zero a (h ▸ lt_add_one a)

theorem one_le_add_one (a : E0) : (1 : E0) ≤ a + 1 := by
  change RawE0.ltb (rawAdd a.val (.cons .zero .zero)) (.cons .zero .zero) = false
  cases hav : a.val with
  | zero => rfl
  | cons ea ra =>
    have hnl : RawE0.ltb ea .zero = false := by cases ea <;> rfl
    simp [rawAdd, hnl, RawE0.ltb]

theorem raw_lt_of_lt_add_one : (x y : RawE0) →
    RawE0.isCNF x = true →
    RawE0.ltb y (rawAdd x (.cons .zero .zero)) = true →
    y = x ∨ RawE0.ltb y x = true
  | .zero, y, _, hy => by
    simp only [rawAdd] at hy
    cases y with
    | zero => exact .inl rfl
    | cons ey ry =>
      simp only [RawE0.ltb] at hy
      cases ey with
      | zero =>
        simp only [beq_self_eq_true, ↓reduceIte] at hy
        cases ry <;> cases hy
      | cons eey rey =>
        have hne : (RawE0.cons eey rey == RawE0.zero) = false := rfl
        rw [hne] at hy; simp at hy
  | .cons _ _, .zero, _, _ => .inr rfl
  | .cons ex rx, .cons ey ry, hx, hy => by
    have ⟨_, hrx⟩ := isCNF_tail hx
    simp only [rawAdd] at hy
    have hnl : RawE0.ltb ex .zero = false := by cases ex <;> rfl
    rw [hnl] at hy
    simp only [Bool.false_eq_true, ↓reduceIte, RawE0.ltb] at hy ⊢
    by_cases he : ey = ex
    · subst he
      simp only [beq_self_eq_true, ↓reduceIte] at hy ⊢
      rcases raw_lt_of_lt_add_one rx ry hrx hy with rfl | hlt
      · exact .inl rfl
      · exact .inr hlt
    · rw [beq_false_of_ne he] at hy ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at hy ⊢
      exact .inr hy

theorem lt_add_one_iff {a b : E0} : a < b + 1 ↔ a = b ∨ a < b := by
  constructor
  · intro h
    rcases raw_lt_of_lt_add_one b.val a.val b.property h with heq | hlt
    · exact .inl (Subtype.ext heq)
    · exact .inr hlt
  · rintro (rfl | hlt)
    · exact lt_add_one a
    · exact lt_trans hlt (lt_add_one b)

theorem add_one_le_of_lt {a b : E0} (h : a < b) : a + 1 ≤ b := by
  rw [← not_lt_iff_le]
  intro hbad
  rcases lt_add_one_iff.mp hbad with heq | hlt
  · subst heq; exact lt_irrefl _ h
  · exact lt_asymm h hlt

theorem ofNat_val : (n : Nat) → (ofNat n).val = repeatOmega .zero n
  | 0 => rfl
  | n + 1 => by
    change rawAdd (ofNat n).val (.cons .zero .zero) = .cons .zero (repeatOmega .zero n)
    rw [ofNat_val n]
    induction n with
    | zero => rfl
    | succ m ih =>
      change rawAdd (.cons .zero (repeatOmega .zero m)) (.cons .zero .zero) =
        .cons .zero (.cons .zero (repeatOmega .zero m))
      simp only [rawAdd, RawE0.ltb, Bool.false_eq_true, ↓reduceIte]
      rw [ih]

theorem countRun_repeatOmega (e : RawE0) : (n : Nat) →
    countRun e (repeatOmega e n) = (n, .zero)
  | 0 => rfl
  | n + 1 => by
    simp only [repeatOmega, countRun, beq_self_eq_true, ↓reduceIte, countRun_repeatOmega e n]

theorem rawNorm_repeatOmega (e : RawE0) (n : Nat) :
    rawNorm (repeatOmega e (n + 1)) = max (n + 1) (rawNorm e) := by
  change rawNorm (.cons e (repeatOmega e n)) = max (n + 1) (rawNorm e)
  rw [rawNorm_cons, countRun_repeatOmega e n]
  simp

theorem norm_ofNat : (n : Nat) → norm (ofNat n) = n
  | 0 => norm_zero_eq
  | n + 1 => by
    change rawNorm (ofNat (n + 1)).val = n + 1
    rw [ofNat_val (n + 1), rawNorm_repeatOmega .zero n]
    simp

theorem ofNat_strictMono {m n : Nat} (h : m < n) : ofNat m < ofNat n := by
  change RawE0.ltb (ofNat m).val (ofNat n).val = true
  rw [ofNat_val m, ofNat_val n]
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => omega
    | succ _ => rfl
  | succ m' ih =>
    cases n with
    | zero => omega
    | succ n' =>
      simp only [repeatOmega, RawE0.ltb, beq_self_eq_true, ↓reduceIte]
      exact ih (by omega)

theorem ofNat_lt_omega (n : Nat) : ofNat n < E0.omega := by
  change RawE0.ltb (ofNat n).val (.cons (.cons .zero .zero) .zero) = true
  rw [ofNat_val n]
  cases n <;> rfl

private theorem cnf_zero_head_eq_repeat : (r : RawE0) →
    RawE0.isCNF (.cons .zero r) = true → ∃ m : Nat, r = repeatOmega .zero m
  | .zero, _ => ⟨0, rfl⟩
  | .cons e2 r2, h => by
    simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at h
    cases e2 with
    | zero =>
      obtain ⟨m, rfl⟩ := cnf_zero_head_eq_repeat r2 h.2
      exact ⟨m + 1, rfl⟩
    | cons _ _ => exact nomatch h.1.1

private theorem countRun_rawAdd_one_ne_zero {e : RawE0} (he : e ≠ .zero) :
    (w : RawE0) →
    countRun e (rawAdd w (.cons .zero .zero)) =
      ((countRun e w).1, rawAdd (countRun e w).2 (.cons .zero .zero))
  | .zero => by
    simp [rawAdd, countRun, beq_false_of_ne (Ne.symm he)]
  | .cons e' r' => by
    have hnl : RawE0.ltb e' .zero = false := by cases e' <;> rfl
    simp only [rawAdd, hnl, Bool.false_eq_true, ↓reduceIte, countRun]
    by_cases h : (e' == e) = true
    · simp [h, countRun_rawAdd_one_ne_zero he r']
    · simp [h, rawAdd, hnl]

private theorem rawAdd_repeatOmega_zero : (m : Nat) →
    rawAdd (repeatOmega .zero m) (.cons .zero .zero) = repeatOmega .zero (m + 1)
  | 0 => rfl
  | m + 1 => by
    change rawAdd (.cons .zero (repeatOmega .zero m)) (.cons .zero .zero) =
      .cons .zero (repeatOmega .zero (m + 1))
    simp only [rawAdd, RawE0.ltb, Bool.false_eq_true, ↓reduceIte]
    rw [rawAdd_repeatOmega_zero m]

private theorem rawNorm_add_one_le_aux : (n : Nat) → (x : RawE0) →
    sizeOf x ≤ n → RawE0.isCNF x = true →
    rawNorm (rawAdd x (.cons .zero .zero)) ≤ rawNorm x + 1
  | _, .zero, _, _ => by rw [rawAdd, rawNorm_cons, rawNorm_zero]; simp [countRun]
  | n, .cons e r, hsz, hx => by
    cases n with
    | zero => simp only [RawE0.cons.sizeOf_spec] at hsz; omega
    | succ n' =>
      by_cases he : e = .zero
      · subst he
        obtain ⟨m, rfl⟩ := cnf_zero_head_eq_repeat r hx
        have hadd : rawAdd (.cons .zero (repeatOmega .zero m)) (.cons .zero .zero) =
            repeatOmega .zero (m + 2) :=
          rawAdd_repeatOmega_zero (m + 1)
        rw [hadd]
        change rawNorm (repeatOmega .zero (m + 2)) ≤ rawNorm (repeatOmega .zero (m + 1)) + 1
        rw [rawNorm_repeatOmega .zero (m + 1), rawNorm_repeatOmega .zero m]
        simp
      · have hnl : RawE0.ltb e .zero = false := by cases e <;> rfl
        simp only [rawAdd, hnl, Bool.false_eq_true, ↓reduceIte]
        rw [rawNorm_cons, countRun_rawAdd_one_ne_zero he r]
        dsimp only
        have ⟨_, hr⟩ := isCNF_tail hx
        have hcr_cnf : RawE0.isCNF (countRun e r).2 = true := countRun_isCNF e r hr
        have hcr_sz : sizeOf (countRun e r).2 ≤ n' := by
          have hc := countRun_size e r
          simp only [RawE0.cons.sizeOf_spec] at hsz
          omega
        have ihtail := rawNorm_add_one_le_aux n' (countRun e r).2 hcr_sz hcr_cnf
        rw [rawNorm_cons e r]
        omega

theorem norm_add_one_le (a : E0) : norm (a + 1) ≤ norm a + 1 :=
  rawNorm_add_one_le_aux (sizeOf a.val) a.val (Nat.le_refl _) a.property

def addNat (a : E0) : Nat → E0
  | 0     => a
  | n + 1 => addNat a n + 1

@[simp] theorem addNat_zero (a : E0) : addNat a 0 = a := rfl
@[simp] theorem addNat_succ (a : E0) (n : Nat) : addNat a (n + 1) = addNat a n + 1 := rfl

theorem addNat_zero_left : (n : Nat) → addNat 0 n = ofNat n
  | 0     => rfl
  | n + 1 => by simp [addNat_zero_left n, ofNat]

theorem le_addNat (a : E0) : (n : Nat) → a ≤ addNat a n
  | 0     => le_refl_e0 a
  | n + 1 => le_trans_e0 (le_addNat a n) (le_of_lt_e0 (lt_add_one _))

theorem one_le_addNat_of_one_le {a : E0} (ha : (1 : E0) ≤ a) (n : Nat) :
    (1 : E0) ≤ addNat a n :=
  le_trans_e0 ha (le_addNat a n)

theorem addNat_lt_addNat {a : E0} {m n : Nat} (h : m < n) : addNat a m < addNat a n := by
  induction n with
  | zero => omega
  | succ n' ih =>
    by_cases heq : m = n'
    · subst heq; exact lt_add_one _
    · exact lt_trans (ih (by omega)) (lt_add_one _)

theorem norm_addNat_le (a : E0) : (n : Nat) → norm (addNat a n) ≤ norm a + n
  | 0     => Nat.le_refl _
  | n + 1 => Nat.le_trans (norm_add_one_le _) (by have := norm_addNat_le a n; omega)

/-! ### `ω^μ + β` Operations for Cut-Elimination -/

theorem rawAdd_omegaPow_of_lt {μ b : E0} (hb : b < omegaPow μ) :
    (omegaPow μ + b).val = .cons μ.val b.val := by
  change rawAdd (.cons μ.val .zero) b.val = .cons μ.val b.val
  cases hbv : b.val with
  | zero => rfl
  | cons eb rb =>
    change RawE0.ltb b.val (.cons μ.val .zero) = true at hb
    rw [hbv] at hb
    simp only [RawE0.ltb] at hb
    by_cases heq : eb = μ.val
    · subst heq; simp at hb
    · rw [beq_false_of_ne heq] at hb
      simp only [Bool.false_eq_true, ↓reduceIte] at hb
      have hnot : RawE0.ltb μ.val eb = false := RawE0.ltb_asym eb μ.val hb
      simp [rawAdd, hnot]

theorem omegaPow_add_lt_right {μ b1 b2 : E0}
    (hb1 : b1 < omegaPow μ) (hb2 : b2 ≤ omegaPow μ) (hlt : b1 < b2) :
    omegaPow μ + b1 < omegaPow μ + b2 := by
  change RawE0.ltb (omegaPow μ + b1).val (omegaPow μ + b2).val = true
  rw [rawAdd_omegaPow_of_lt hb1]
  rcases le_iff_lt_or_eq.mp hb2 with hb2lt | rfl
  · rw [rawAdd_omegaPow_of_lt hb2lt]
    simp only [RawE0.ltb, beq_self_eq_true, ↓reduceIte]
    exact hlt
  · change RawE0.ltb (.cons μ.val b1.val) (rawAdd (.cons μ.val .zero) (.cons μ.val .zero)) = true
    simp only [rawAdd, RawE0.ltb_irrefl, Bool.false_eq_true, ↓reduceIte, RawE0.ltb,
      beq_self_eq_true]
    exact hb1

theorem omegaPow_lt_add_pos {μ b : E0} (hble : b ≤ omegaPow μ) (hbpos : 0 < b) :
    omegaPow μ < omegaPow μ + b := by
  have h0 : omegaPow μ + 0 = omegaPow μ := add_zero_e0 _
  have h0lt : (0 : E0) < omegaPow μ := lt_of_lt_of_le_e0 hbpos hble
  have := omegaPow_add_lt_right h0lt hble hbpos
  rwa [h0] at this

theorem norm_omegaPow_add_of_lt {μ b : E0} {k : Nat}
    (hk : 1 ≤ k) (hb : b < omegaPow μ) (hμ : norm μ ≤ k) (hbn : norm b ≤ k) :
    norm (omegaPow μ + b) ≤ k := by
  change rawNorm (omegaPow μ + b).val ≤ k
  rw [rawAdd_omegaPow_of_lt hb, rawNorm_cons]
  have hcr : countRun μ.val b.val = (0, b.val) := by
    cases hbv : b.val with
    | zero => rfl
    | cons eb rb =>
      change RawE0.ltb b.val (.cons μ.val .zero) = true at hb
      rw [hbv] at hb
      simp only [RawE0.ltb] at hb
      have hne : eb ≠ μ.val := by
        intro heq; subst heq; simp at hb
      simp [countRun, beq_false_of_ne hne]
  rw [hcr]
  change max (max 1 (norm μ)) (norm b) ≤ k
  omega

theorem norm_omegaPow_double {μ : E0} {k : Nat} (hk : 2 ≤ k) (hμ : norm μ ≤ k) :
    norm (omegaPow μ + omegaPow μ) ≤ k := by
  change rawNorm (rawAdd (.cons μ.val .zero) (.cons μ.val .zero)) ≤ k
  simp only [rawAdd, RawE0.ltb_irrefl, Bool.false_eq_true, ↓reduceIte]
  change rawNorm (repeatOmega μ.val 2) ≤ k
  rw [rawNorm_repeatOmega μ.val 1]
  change max 2 (norm μ) ≤ k
  omega

theorem omegaPow_double_lt {μ δ : E0} (h : μ < δ) :
    omegaPow μ + omegaPow μ < omegaPow δ := by
  change RawE0.ltb (rawAdd (.cons μ.val .zero) (.cons μ.val .zero)) (.cons δ.val .zero) = true
  change RawE0.ltb μ.val δ.val = true at h
  simp only [rawAdd, RawE0.ltb_irrefl, Bool.false_eq_true, ↓reduceIte, RawE0.ltb]
  have hne : μ.val ≠ δ.val := by
    intro heq; rw [heq, RawE0.ltb_irrefl] at h; exact nomatch h
  rw [beq_false_of_ne hne]
  exact h

theorem omegaPow_add_one_lt {μ δ : E0} (h : μ < δ) :
    omegaPow μ + 1 < omegaPow δ := by
  have h1le : (1 : E0) ≤ omegaPow μ := one_le_omegaPow μ
  rcases le_iff_lt_or_eq.mp h1le with hlt | heq
  · exact lt_trans (omegaPow_add_lt_right hlt (le_refl_e0 _) hlt) (omegaPow_double_lt h)
  · have h2 : omegaPow μ + 1 = omegaPow μ + omegaPow μ := congrArg (omegaPow μ + ·) heq
    rw [h2]
    exact omegaPow_double_lt h

theorem norm_omegaPow_add_one {μ : E0} {k : Nat} (hk : 2 ≤ k) (hμ : norm μ ≤ k) :
    norm (omegaPow μ + 1) ≤ k := by
  have h1le : (1 : E0) ≤ omegaPow μ := one_le_omegaPow μ
  rcases le_iff_lt_or_eq.mp h1le with hlt | heq
  · exact norm_omegaPow_add_of_lt (by omega) hlt hμ (by rw [norm_one_eq]; omega)
  · have h2 : omegaPow μ + 1 = omegaPow μ + omegaPow μ := congrArg (omegaPow μ + ·) heq
    rw [h2]
    exact norm_omegaPow_double hk hμ

theorem one_le_omegaPow_add (μ b : E0) : (1 : E0) ≤ omegaPow μ + b := by
  by_cases hb : b = 0
  · subst hb; rw [add_zero_e0]; exact one_le_omegaPow μ
  · change RawE0.ltb (rawAdd (.cons μ.val .zero) b.val) (.cons .zero .zero) = false
    cases hbv : b.val with
    | zero => exact absurd (Subtype.ext hbv) hb
    | cons eb rb =>
      simp only [rawAdd]
      split <;> simp [RawE0.ltb]

/-! ## 3. Successor / Limit Structure and `fund` Characterization -/

@[simp] private theorem isSuccRaw_cons_cons (e e2 r2 : RawE0) :
    isSuccRaw (.cons e (.cons e2 r2)) = isSuccRaw (.cons e2 r2) := by
  cases e <;> rfl

private theorem rawAdd_one_nonempty : (x : RawE0) →
    ∃ e r, rawAdd x (.cons .zero .zero) = .cons e r
  | .zero => ⟨.zero, .zero, rfl⟩
  | .cons e r => by
    have hnl : RawE0.ltb e .zero = false := by cases e <;> rfl
    exact ⟨e, rawAdd r (.cons .zero .zero), by simp [rawAdd, hnl]⟩

theorem isSucc_add_one (a : E0) : (a + 1).isSucc = true := by
  change isSuccRaw (rawAdd a.val (.cons .zero .zero)) = true
  suffices ∀ x : RawE0, isSuccRaw (rawAdd x (.cons .zero .zero)) = true from this a.val
  intro x
  induction x with
  | zero => rfl
  | cons e r _ ihr =>
    have hnl : RawE0.ltb e .zero = false := by cases e <;> rfl
    simp only [rawAdd, hnl, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨eh, rh, hne⟩ := rawAdd_one_nonempty r
    rw [hne] at ihr ⊢
    rw [isSuccRaw_cons_cons]
    exact ihr

theorem fund_add_one (a : E0) (n : Nat) : fund (a + 1) n = a := by
  apply Subtype.ext
  change (fund (a + 1) n).val = a.val
  simp only [fund, dite_eq_right (add_one_ne_zero a)]
  suffices ∀ x : RawE0, rawFund n (rawAdd x (.cons .zero .zero)) = x from this a.val
  intro x
  induction x with
  | zero => rfl
  | cons e r _ ihr =>
    have hnl : RawE0.ltb e .zero = false := by cases e <;> rfl
    simp only [rawAdd, hnl, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨eh, rh, hne⟩ := rawAdd_one_nonempty r
    rw [hne] at ihr ⊢
    change RawE0.cons e (rawFund n (RawE0.cons eh rh)) = RawE0.cons e r
    rw [ihr]

private theorem isSuccRaw_eq_add_one : (x : RawE0) → isSuccRaw x = true →
    rawAdd (rawFund 0 x) (.cons .zero .zero) = x ∧ (∀ n, rawFund n x = rawFund 0 x)
  | .zero, h => nomatch h
  | .cons .zero .zero, _ => ⟨rfl, fun _ => rfl⟩
  | .cons (.cons _ _) .zero, h => nomatch h
  | .cons e (.cons e2 r2), h => by
    rw [isSuccRaw_cons_cons] at h
    obtain ⟨hadd, hfn⟩ := isSuccRaw_eq_add_one (.cons e2 r2) h
    have hnl : RawE0.ltb e .zero = false := by cases e <;> rfl
    refine ⟨?_, fun n => ?_⟩
    · change rawAdd (RawE0.cons e (rawFund 0 (RawE0.cons e2 r2))) (RawE0.cons .zero .zero) =
        RawE0.cons e (RawE0.cons e2 r2)
      simp only [rawAdd, hnl, Bool.false_eq_true, ↓reduceIte, hadd]
    · change RawE0.cons e (rawFund n (RawE0.cons e2 r2)) =
        RawE0.cons e (rawFund 0 (RawE0.cons e2 r2))
      rw [hfn n]

theorem eq_fund_add_one_of_isSucc {a : E0} (hs : a.isSucc = true) :
    fund a 0 + 1 = a := by
  have hne : a ≠ 0 := by intro h; subst h; exact nomatch hs
  apply Subtype.ext
  change rawAdd (fund a 0).val (.cons .zero .zero) = a.val
  simp only [fund, dite_eq_right hne]
  exact (isSuccRaw_eq_add_one a.val hs).1

theorem fund_eq_fund_zero_of_isSucc {a : E0} (hs : a.isSucc = true) (n : Nat) :
    fund a n = fund a 0 := by
  have hne : a ≠ 0 := by intro h; subst h; exact nomatch hs
  apply Subtype.ext
  simp only [fund, dite_eq_right hne]
  exact (isSuccRaw_eq_add_one a.val hs).2 n

private theorem predSuccRaw_of_isSuccRaw : (x : RawE0) → isSuccRaw x = true →
    predSuccRaw x = some (rawFund 0 x)
  | .zero, h => nomatch h
  | .cons .zero .zero, _ => rfl
  | .cons (.cons _ _) .zero, h => nomatch h
  | .cons _ (.cons e2 r2), hs => by
    rw [isSuccRaw_cons_cons] at hs
    have ih := predSuccRaw_of_isSuccRaw (.cons e2 r2) hs
    simp only [predSuccRaw, rawFund, ih]

private theorem predSuccRaw_of_not_isSuccRaw : (x : RawE0) → isSuccRaw x = false →
    predSuccRaw x = none
  | .zero, _ => rfl
  | .cons .zero .zero, h => nomatch h
  | .cons (.cons _ _) .zero, _ => rfl
  | .cons _ (.cons e2 r2), hf => by
    rw [isSuccRaw_cons_cons] at hf
    have ih := predSuccRaw_of_not_isSuccRaw (.cons e2 r2) hf
    simp only [predSuccRaw, ih]

/-! ## 4. Fundamental Sequence Step Relation `<_[k]` and Monotonicity of `F` -/

inductive Step (k : Nat) : E0 → E0 → Prop
  | single {a : E0} (ha : a ≠ 0) : Step k (fund a k) a
  | trans  {a b c : E0} : Step k a b → Step k b c → Step k a c

def StepEq (k : Nat) (a b : E0) : Prop := a = b ∨ Step k a b

theorem zero_step_of_ne_zero (k : Nat) (a : E0) : a ≠ 0 → Step k 0 a := by
  refine WellFounded.induction wf_lt a (C := fun x => x ≠ 0 → Step k 0 x) ?_
  intro x ih hx
  by_cases hf : fund x k = 0
  · have hs : Step k (fund x k) x := .single hx
    rwa [hf] at hs
  · exact .trans (ih (fund x k) (fund_lt hx k) hf) (.single hx)

def rawAppend : RawE0 → RawE0 → RawE0
  | .zero, b     => b
  | .cons e r, b => .cons e (rawAppend r b)

private theorem rawAppend_zero_right : (ρ : RawE0) → rawAppend ρ .zero = ρ
  | .zero     => rfl
  | .cons e r => congrArg (RawE0.cons e) (rawAppend_zero_right r)

private theorem rawAppend_nonempty (ρ : RawE0) (eb rb : RawE0) :
    ∃ eh rh, rawAppend ρ (.cons eb rb) = .cons eh rh := by
  cases ρ with
  | zero => exact ⟨eb, rb, rfl⟩
  | cons e r => exact ⟨e, rawAppend r (.cons eb rb), rfl⟩

private theorem rawFund_rawAppend (n : Nat) : (ρ : RawE0) → {b : RawE0} → b ≠ .zero →
    rawFund n (rawAppend ρ b) = rawAppend ρ (rawFund n b)
  | .zero, _, _ => rfl
  | .cons _ _, .zero, hb => absurd rfl hb
  | .cons e r, .cons eb rb, _ => by
    obtain ⟨eh, rh, hne⟩ := rawAppend_nonempty r eb rb
    have ih := rawFund_rawAppend n r (b := .cons eb rb) (fun h => nomatch h)
    change rawFund n (RawE0.cons e (rawAppend r (RawE0.cons eb rb))) =
      RawE0.cons e (rawAppend r (rawFund n (RawE0.cons eb rb)))
    rw [hne] at ih ⊢
    change RawE0.cons e (rawFund n (RawE0.cons eh rh)) = _
    rw [ih]

private theorem append_step_lift {k : Nat} {x y : E0} (hs : Step k x y) :
    ∀ (ρ : RawE0) (hy : RawE0.isCNF (rawAppend ρ y.val) = true),
    ∃ (hx : RawE0.isCNF (rawAppend ρ x.val) = true),
      Step k ⟨rawAppend ρ x.val, hx⟩ ⟨rawAppend ρ y.val, hy⟩ := by
  induction hs with
  | @single a ha =>
    intro ρ hay
    have hav : a.val ≠ .zero := fun hv => ha (Subtype.ext hv)
    let big : E0 := ⟨rawAppend ρ a.val, hay⟩
    have hbig : big ≠ 0 := by
      intro h0
      have hv : rawAppend ρ a.val = .zero := congrArg Subtype.val h0
      cases h : a.val with
      | zero => exact hav h
      | cons eb rb =>
        rw [h] at hv
        obtain ⟨eh, rh, hne⟩ := rawAppend_nonempty ρ eb rb
        rw [hne] at hv; cases hv
    have hval : (fund big k).val = rawAppend ρ (fund a k).val := by
      simp only [fund, dite_eq_right hbig, dite_eq_right ha]
      exact rawFund_rawAppend k ρ hav
    refine ⟨hval ▸ (fund big k).property, ?_⟩
    have hst : Step k (fund big k) big := .single hbig
    have heq : fund big k = ⟨rawAppend ρ (fund a k).val, hval ▸ (fund big k).property⟩ :=
      Subtype.ext hval
    rwa [heq] at hst
  | trans _ _ ih1 ih2 =>
    intro ρ hcz
    obtain ⟨hcy, s2⟩ := ih2 ρ hcz
    obtain ⟨hcx, s1⟩ := ih1 ρ hcy
    exact ⟨hcx, .trans s1 s2⟩

private theorem repeatOmega_append_one (γ : RawE0) : (m : Nat) →
    repeatOmega γ (m + 1) = rawAppend (repeatOmega γ m) (.cons γ .zero)
  | 0 => rfl
  | m + 1 => congrArg (RawE0.cons γ) (repeatOmega_append_one γ m)

private theorem step_congr {k : Nat} {a a' b b' : E0}
    (ha : a.val = a'.val) (hb : b.val = b'.val) (hs : Step k a b) : Step k a' b' := by
  have heqa : a = a' := Subtype.ext ha
  have heqb : b = b' := Subtype.ext hb
  rwa [← heqa, ← heqb]

private theorem omegaPow_step {k : Nat} {a b : E0} (hs : Step k a b) :
    Step k (omegaPow a) (omegaPow b) := by
  induction hs with
  | @single d hd =>
    have hwne : omegaPow d ≠ 0 := fun h => nomatch (congrArg Subtype.val h)
    cases hdv : d.val with
    | zero => exact absurd (Subtype.ext hdv) hd
    | cons ee er =>
      by_cases hsucc : d.isSucc = true
      · have hsucc_raw : isSuccRaw (.cons ee er) = true := hdv ▸ hsucc
        have hpred : predSuccRaw (.cons ee er) = some (rawFund 0 (.cons ee er)) :=
          predSuccRaw_of_isSuccRaw (.cons ee er) hsucc_raw
        have hfund0_val : (fund d 0).val = rawFund 0 (.cons ee er) := by
          simp only [fund, dite_eq_right hd, hdv]
        have hfk : fund d k = fund d 0 := fund_eq_fund_zero_of_isSucc hsucc k
        rw [hfk]
        have hwf : (fund (omegaPow d) k).val = repeatOmega (fund d 0).val (k + 1) := by
          simp only [fund, dite_eq_right hwne]
          change rawFund k (.cons d.val .zero) = repeatOmega (fund d 0).val (k + 1)
          rw [hfund0_val, hdv]
          simp only [rawFund, hpred]
        cases k with
        | zero =>
          have heq : fund (omegaPow d) 0 = omegaPow (fund d 0) := Subtype.ext hwf
          exact heq ▸ Step.single hwne
        | succ k' =>
          let γ := fund d 0
          let tail : E0 := ⟨repeatOmega γ.val (k' + 1), repeatOmega_isCNF γ.val γ.property (k' + 1)⟩
          have htail_ne : tail ≠ 0 := fun h => nomatch (congrArg Subtype.val h)
          have h0step : Step (k' + 1) 0 tail := zero_step_of_ne_zero (k' + 1) tail htail_ne
          have happ : rawAppend (.cons γ.val .zero) tail.val = (fund (omegaPow d) (k' + 1)).val := by
            change RawE0.cons γ.val (repeatOmega γ.val (k' + 1)) = (fund (omegaPow d) (k' + 1)).val
            exact hwf.symm
          obtain ⟨hx, hstep1⟩ := append_step_lift h0step (.cons γ.val .zero)
            (happ ▸ (fund (omegaPow d) (k' + 1)).property)
          have hstep1' : Step (k' + 1) (omegaPow γ) (fund (omegaPow d) (k' + 1)) :=
            step_congr rfl happ hstep1
          exact .trans hstep1' (.single hwne)
      · have hnsucc : isSuccRaw (.cons ee er) = false := by
          cases h : d.isSucc with
          | false => exact hdv ▸ h
          | true => exact absurd h hsucc
        have hpred : predSuccRaw (.cons ee er) = none :=
          predSuccRaw_of_not_isSuccRaw (.cons ee er) hnsucc
        have hwf : fund (omegaPow d) k = omegaPow (fund d k) := by
          apply Subtype.ext
          simp only [fund, dite_eq_right hwne, dite_eq_right hd]
          change rawFund k (.cons d.val .zero) = .cons (rawFund k d.val) .zero
          rw [hdv]
          simp only [rawFund, hpred]
        exact hwf ▸ Step.single hwne
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

private theorem fund_mono_step_raw (m : Nat) :
    (xv : RawE0) → (hxcnf : RawE0.isCNF xv = true) → (hxne : xv ≠ .zero) →
    StepEq (m + 1) (fund ⟨xv, hxcnf⟩ m) (fund ⟨xv, hxcnf⟩ (m + 1))
  | .zero, _, hxne => absurd rfl hxne
  | .cons .zero .zero, _, _ => .inl rfl
  | .cons (.cons ee er) .zero, hxcnf, hxne => by
    have hx : (⟨.cons (.cons ee er) .zero, hxcnf⟩ : E0) ≠ 0 :=
      fun h => hxne (congrArg Subtype.val h)
    have hecnf : RawE0.isCNF (.cons ee er) = true := hxcnf
    let e : E0 := ⟨.cons ee er, hecnf⟩
    by_cases hsucc : e.isSucc = true
    · have hp := predSuccRaw_of_isSuccRaw (.cons ee er) hsucc
      let γ : E0 := ⟨rawFund 0 (.cons ee er),
        (rawFund_props 0 (.cons ee er) hecnf (fun h => nomatch h)).1⟩
      have hfm : (fund ⟨.cons (.cons ee er) .zero, hxcnf⟩ m).val = repeatOmega γ.val (m + 1) := by
        simp only [fund, dite_eq_right hx, rawFund, hp]
        rfl
      have hfm1 : (fund ⟨.cons (.cons ee er) .zero, hxcnf⟩ (m + 1)).val =
          rawAppend (repeatOmega γ.val (m + 1)) (omegaPow γ).val := by
        simp only [fund, dite_eq_right hx, rawFund, hp]
        exact repeatOmega_append_one γ.val (m + 1)
      have h1step : Step (m + 1) 0 (omegaPow γ) :=
        zero_step_of_ne_zero (m + 1) (omegaPow γ) (fun h => nomatch (congrArg Subtype.val h))
      obtain ⟨_, hs⟩ := append_step_lift h1step (repeatOmega γ.val (m + 1))
        (hfm1 ▸ (fund ⟨.cons (.cons ee er) .zero, hxcnf⟩ (m + 1)).property)
      refine .inr (step_congr ?_ hfm1.symm hs)
      change rawAppend (repeatOmega γ.val (m + 1)) .zero = _
      rw [rawAppend_zero_right, hfm]
    · have hnsucc : isSuccRaw (.cons ee er) = false := by
        cases h : e.isSucc with
        | false => exact h
        | true => exact absurd h hsucc
      have hp := predSuccRaw_of_not_isSuccRaw (.cons ee er) hnsucc
      have he_ne : e ≠ 0 := fun h => nomatch (congrArg Subtype.val h)
      have hfm : fund ⟨.cons (.cons ee er) .zero, hxcnf⟩ m = omegaPow (fund e m) := by
        apply Subtype.ext
        simp only [fund, dite_eq_right hx, dite_eq_right he_ne, rawFund, hp]
        rfl
      have hfm1 : fund ⟨.cons (.cons ee er) .zero, hxcnf⟩ (m + 1) = omegaPow (fund e (m + 1)) := by
        apply Subtype.ext
        simp only [fund, dite_eq_right hx, dite_eq_right he_ne, rawFund, hp]
        rfl
      rw [hfm, hfm1]
      rcases fund_mono_step_raw m (.cons ee er) hecnf (fun h => nomatch h) with heq | hst
      · exact .inl (congrArg omegaPow heq)
      · exact .inr (omegaPow_step hst)
  | .cons e (.cons e2 r2), hxcnf, hxne => by
    have hx : (⟨.cons e (.cons e2 r2), hxcnf⟩ : E0) ≠ 0 :=
      fun h => hxne (congrArg Subtype.val h)
    have ⟨_, hrcnf⟩ := isCNF_tail hxcnf
    let tail : E0 := ⟨.cons e2 r2, hrcnf⟩
    have htail_ne : tail ≠ 0 := fun h => nomatch (congrArg Subtype.val h)
    have hfm : (fund ⟨.cons e (.cons e2 r2), hxcnf⟩ m).val =
        rawAppend (.cons e .zero) (fund tail m).val := by
      simp only [fund, dite_eq_right hx, dite_eq_right htail_ne, rawFund, rawAppend]
      rfl
    have hfm1 : (fund ⟨.cons e (.cons e2 r2), hxcnf⟩ (m + 1)).val =
        rawAppend (.cons e .zero) (fund tail (m + 1)).val := by
      simp only [fund, dite_eq_right hx, dite_eq_right htail_ne, rawFund, rawAppend]
      rfl
    rcases fund_mono_step_raw m (.cons e2 r2) hrcnf (fun h => nomatch h) with heq | hst
    · refine .inl (Subtype.ext ?_)
      rw [hfm, hfm1, heq]
    · obtain ⟨_, hs⟩ := append_step_lift hst (.cons e .zero)
        (hfm1 ▸ (fund ⟨.cons e (.cons e2 r2), hxcnf⟩ (m + 1)).property)
      exact .inr (step_congr hfm.symm hfm1.symm hs)

theorem fund_mono_step (m : Nat) {a : E0} (ha : a ≠ 0) :
    StepEq (m + 1) (fund a m) (fund a (m + 1)) :=
  fund_mono_step_raw m a.val a.property (fun hv => ha (Subtype.ext hv))

/-! ## 5. Unfolding & Monotonicity of `E0.F` -/

theorem F_zero_eq (x : Nat) : F 0 x = x + 1 := by
  rw [F]; simp

theorem F_isSucc_eq {a : E0} (hs : a.isSucc = true) (x : Nat) :
    F a x = iterNat (F (fund a 0)) (x + 1) x := by
  have hne : a ≠ 0 := by intro h; subst h; exact nomatch hs
  rw [F]; simp [hne, hs]

theorem F_succ_eq (a : E0) (x : Nat) : F (a + 1) x = iterNat (F a) (x + 1) x := by
  rw [F_isSucc_eq (isSucc_add_one a) x, fund_add_one]

theorem F_limit_eq {a : E0} (hne : a ≠ 0) (hns : a.isSucc = false) (x : Nat) :
    F a x = F (fund a x) x := by
  rw [F]; simp [hne, hns]

theorem F_zero_eq_one (a : E0) : F a 0 = 1 := by
  refine WellFounded.induction wf_lt a (C := fun x => F x 0 = 1) ?_
  intro x ih
  by_cases h0 : x = 0
  · subst h0; exact F_zero_eq 0
  · cases hs : x.isSucc with
    | true =>
      rw [F_isSucc_eq hs 0]
      exact ih (fund x 0) (fund_lt h0 0)
    | false =>
      rw [F_limit_eq h0 hs 0]
      exact ih (fund x 0) (fund_lt h0 0)

theorem iterNat_ge_of_gt {f : Nat → Nat} (hf : ∀ z, z < f z) :
    (n x : Nat) → x + n ≤ iterNat f n x
  | 0,     _ => Nat.le_refl _
  | n + 1, x => by
    have ih := iterNat_ge_of_gt hf n x
    have hstep := hf (iterNat f n x)
    change x + (n + 1) ≤ f (iterNat f n x)
    omega

theorem F_gt_self (a : E0) : ∀ x : Nat, x < F a x := by
  refine WellFounded.induction wf_lt a (C := fun α => ∀ x : Nat, x < F α x) ?_
  intro α ih x
  by_cases h0 : α = 0
  · subst h0; rw [F_zero_eq]; omega
  · cases hs : α.isSucc with
    | true =>
      rw [F_isSucc_eq hs x]
      have hge := iterNat_ge_of_gt (ih (fund α 0) (fund_lt h0 0)) (x + 1) x
      omega
    | false =>
      rw [F_limit_eq h0 hs x]
      exact ih (fund α x) (fund_lt h0 x) x

theorem iterNat_F_ge_F (a : E0) (k : Nat) :
    F a k ≤ iterNat (F a) (k + 1) k := by
  suffices ∀ m : Nat, F a k ≤ iterNat (F a) (m + 1) k from this k
  intro m
  induction m with
  | zero => exact Nat.le_refl _
  | succ m' ih =>
    have hgt := F_gt_self a (iterNat (F a) (m' + 1) k)
    change F a k ≤ F a (iterNat (F a) (m' + 1) k)
    omega

theorem F_le_of_step {x : Nat} {a b : E0} (hs : Step x a b) : F a x ≤ F b x := by
  induction hs with
  | @single γ hγ =>
    cases hsucc : γ.isSucc with
    | true =>
      rw [F_isSucc_eq hsucc x, fund_eq_fund_zero_of_isSucc hsucc x]
      exact iterNat_F_ge_F (fund γ 0) x
    | false =>
      rw [F_limit_eq hγ hsucc x]
      exact Nat.le_refl _
  | trans _ _ ih1 ih2 => exact Nat.le_trans ih1 ih2

theorem F_le_of_stepEq {x : Nat} {a b : E0} (hs : StepEq x a b) : F a x ≤ F b x := by
  rcases hs with rfl | h
  · exact Nat.le_refl _
  · exact F_le_of_step h

private theorem iterNat_strictMono {f : Nat → Nat} (hf_gt : ∀ z, z < f z)
    (hf_mono : ∀ {u v}, u < v → f u < f v) :
    (n : Nat) → {u v : Nat} → u < v → iterNat f n u < iterNat f n v
  | 0,     _, _, huv => huv
  | n + 1, _, _, huv => hf_mono (iterNat_strictMono hf_gt hf_mono n huv)

theorem F_strictMono_step (a : E0) : ∀ x : Nat, F a x < F a (x + 1) := by
  refine WellFounded.induction wf_lt a (C := fun α => ∀ x : Nat, F α x < F α (x + 1)) ?_
  intro α ih x
  by_cases h0 : α = 0
  · subst h0; rw [F_zero_eq, F_zero_eq]; omega
  · cases hs : α.isSucc with
    | true =>
      rw [F_isSucc_eq hs x, F_isSucc_eq hs (x + 1)]
      let pred := fund α 0
      have hp_lt : pred < α := fund_lt h0 0
      have hp_mono : ∀ {u v : Nat}, u < v → F pred u < F pred v := by
        intro u v huv
        induction v with
        | zero => omega
        | succ v' ihv =>
          by_cases heq : u = v'
          · subst heq; exact ih pred hp_lt u
          · exact Nat.lt_trans (ihv (by omega)) (ih pred hp_lt v')
      have h1 : iterNat (F pred) (x + 1) x < iterNat (F pred) (x + 1) (x + 1) :=
        iterNat_strictMono (F_gt_self pred) hp_mono (x + 1) (by omega)
      have h2 : iterNat (F pred) (x + 1) (x + 1) < F pred (iterNat (F pred) (x + 1) (x + 1)) :=
        F_gt_self pred _
      exact Nat.lt_trans h1 h2
    | false =>
      rw [F_limit_eq h0 hs x, F_limit_eq h0 hs (x + 1)]
      have h1 : F (fund α x) x < F (fund α x) (x + 1) :=
        ih (fund α x) (fund_lt h0 x) x
      have h2 : F (fund α x) (x + 1) ≤ F (fund α (x + 1)) (x + 1) :=
        F_le_of_stepEq (fund_mono_step x h0)
      exact Nat.lt_of_lt_of_le h1 h2

theorem F_mono_right {a : E0} {x y : Nat} (h : x ≤ y) : F a x ≤ F a y := by
  induction y with
  | zero =>
    have hx0 : x = 0 := by omega
    rw [hx0]
    exact Nat.le_refl _
  | succ y' ih =>
    by_cases heq : x = y' + 1
    · rw [heq]; exact Nat.le_refl _
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt (ih (by omega)) (F_strictMono_step a y'))

/-! ## 6. Norm-Limit Theorem (`lt_fund_of_not_isSucc`) and `F_step_iter` -/

private theorem lt_repeatOmega_of_head_bound (γ : RawE0) :
    (m : Nat) → (w : RawE0) →
    (∀ ew rw, w = .cons ew rw → ew = γ ∨ RawE0.ltb ew γ = true) →
    RawE0.isCNF w = true →
    (countRun γ w).1 ≤ m →
    RawE0.ltb w (repeatOmega γ (m + 1)) = true
  | _, .zero, _, _, _ => rfl
  | 0, .cons ew rw, hhd, _, hcr => by
    simp only [countRun] at hcr
    by_cases heq : ew = γ
    · subst heq; simp at hcr
    · simp only [repeatOmega, RawE0.ltb, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      rcases hhd ew rw rfl with rfl | hlt
      · exact absurd rfl heq
      · exact hlt
  | m + 1, .cons ew rw, hhd, hw, hcr => by
    by_cases heq : ew = γ
    · subst heq
      simp only [repeatOmega, RawE0.ltb, beq_self_eq_true, ↓reduceIte]
      have hcr' : (countRun ew rw).1 ≤ m := by
        simp only [countRun, beq_self_eq_true, ↓reduceIte] at hcr
        omega
      have hhd' : ∀ ew2 rw2, rw = .cons ew2 rw2 → ew2 = ew ∨ RawE0.ltb ew2 ew = true := by
        intro ew2 rw2 hrw
        rw [hrw] at hw
        simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hw
        by_cases h2 : ew2 = ew
        · exact .inl h2
        · cases hlt : RawE0.ltb ew2 ew with
          | true => exact .inr rfl
          | false => exact absurd (RawE0.ltb_total ew ew2 hw.1.1 hlt) (Ne.symm h2)
      exact lt_repeatOmega_of_head_bound ew m rw hhd' (isCNF_tail hw).2 hcr'
    · simp only [repeatOmega, RawE0.ltb, beq_false_of_ne heq, Bool.false_eq_true, ↓reduceIte]
      rcases hhd ew rw rfl with rfl | hlt
      · exact absurd rfl heq
      · exact hlt

private theorem raw_lt_fund_of_limit (k : Nat) :
    (xv : RawE0) → RawE0.isCNF xv = true → xv ≠ .zero → isSuccRaw xv = false →
    (yv : RawE0) → RawE0.isCNF yv = true → RawE0.ltb yv xv = true → rawNorm yv ≤ k →
    RawE0.ltb yv (rawFund k xv) = true
  | .zero, _, hxne, _, _, _, _, _ => absurd rfl hxne
  | .cons .zero .zero, _, _, hns, _, _, _, _ => nomatch hns
  | .cons (.cons ee er) .zero, hxcnf, _, _, yv, hycnf, hlt, hnorm => by
    have hdcnf : RawE0.isCNF (.cons ee er) = true := hxcnf
    simp only [rawFund]
    by_cases hds : isSuccRaw (.cons ee er) = true
    · have hp := predSuccRaw_of_isSuccRaw (.cons ee er) hds
      rw [hp]
      let γ := rawFund 0 (.cons ee er)
      have hγcnf : RawE0.isCNF γ = true :=
        (rawFund_props 0 (.cons ee er) hdcnf (fun h => nomatch h)).1
      have hd_eq : rawAdd γ (.cons .zero .zero) = .cons ee er :=
        (isSuccRaw_eq_add_one (.cons ee er) hds).1
      have hhd : ∀ ew rw, yv = .cons ew rw → ew = γ ∨ RawE0.ltb ew γ = true := by
        intro ew rw hyv
        rw [hyv] at hlt
        simp only [RawE0.ltb] at hlt
        by_cases heq : ew = .cons ee er
        · subst heq; simp at hlt
        · rw [beq_false_of_ne heq] at hlt
          simp only [Bool.false_eq_true, ↓reduceIte] at hlt
          rw [← hd_eq] at hlt
          exact raw_lt_of_lt_add_one γ ew hγcnf hlt
      have hcr : (countRun γ yv).1 ≤ k := by
        cases yv with
        | zero => exact Nat.zero_le _
        | cons ew rw =>
          by_cases heq : ew = γ
          · rw [← heq]
            exact Nat.le_trans (countRun_le_rawNorm ew rw) hnorm
          · simp [countRun, beq_false_of_ne heq]
      exact lt_repeatOmega_of_head_bound γ k yv hhd hycnf hcr
    · have hdns : isSuccRaw (.cons ee er) = false := by
        cases h : isSuccRaw (.cons ee er) with
        | false => rfl
        | true => exact absurd h hds
      have hp := predSuccRaw_of_not_isSuccRaw (.cons ee er) hdns
      rw [hp]
      cases yv with
      | zero => rfl
      | cons ew rw =>
        simp only [RawE0.ltb] at hlt ⊢
        by_cases heq : ew = .cons ee er
        · subst heq; simp at hlt
        · rw [beq_false_of_ne heq] at hlt
          simp only [Bool.false_eq_true, ↓reduceIte] at hlt
          have hew_lt := raw_lt_fund_of_limit k (.cons ee er) hdcnf (fun h => nomatch h) hdns
            ew (isCNF_tail hycnf).1 hlt (Nat.le_trans (rawNorm_exp_le ew rw) hnorm)
          have hne' : ew ≠ rawFund k (.cons ee er) := by
            intro hh; rw [hh, RawE0.ltb_irrefl] at hew_lt; exact nomatch hew_lt
          rw [beq_false_of_ne hne']
          exact hew_lt
  | .cons e (.cons e2 r2), hxcnf, _, hns, yv, hycnf, hlt, hnorm => by
    rw [isSuccRaw_cons_cons] at hns
    simp only [rawFund]
    cases yv with
    | zero => rfl
    | cons ey ry =>
      simp only [RawE0.ltb] at hlt ⊢
      by_cases heq : ey = e
      · subst heq
        simp only [beq_self_eq_true, ↓reduceIte] at hlt ⊢
        exact raw_lt_fund_of_limit k (.cons e2 r2) (isCNF_tail hxcnf).2 (fun h => nomatch h) hns
          ry (isCNF_tail hycnf).2 hlt (Nat.le_trans (rawNorm_tail_le ey ry) hnorm)
      · rw [beq_false_of_ne heq] at hlt ⊢
        exact hlt

theorem lt_fund_of_not_isSucc {a b : E0} {k : Nat}
    (hne : a ≠ 0) (hns : a.isSucc = false) (hlt : b < a) (hnorm : norm b ≤ k) :
    b < fund a k := by
  change RawE0.ltb b.val (fund a k).val = true
  simp only [fund, dite_eq_right hne]
  exact raw_lt_fund_of_limit k a.val a.property (fun hv => hne (Subtype.ext hv)) hns
    b.val b.property hlt hnorm

theorem F_step_iter {a b : E0} {k : Nat} (hlt : b < a) (hnorm : norm b ≤ k) :
    iterNat (F b) (k + 1) k ≤ F a k := by
  revert b
  refine WellFounded.induction wf_lt a
    (C := fun α => ∀ {b : E0}, b < α → norm b ≤ k → iterNat (F b) (k + 1) k ≤ F α k) ?_
  intro α ih b hlt hnorm
  have hne : α ≠ 0 := by intro h; subst h; exact not_lt_zero b hlt
  cases hs : α.isSucc with
  | true =>
    rw [F_isSucc_eq hs k]
    have heq : fund α 0 + 1 = α := eq_fund_add_one_of_isSucc hs
    rw [← heq] at hlt
    rcases lt_add_one_iff.mp hlt with rfl | hlt_pred
    · exact Nat.le_refl _
    · exact Nat.le_trans (ih (fund α 0) (fund_lt hne 0) hlt_pred hnorm)
        (iterNat_F_ge_F (fund α 0) k)
  | false =>
    rw [F_limit_eq hne hs k]
    have hlt_f : b < fund α k := lt_fund_of_not_isSucc hne hs hlt hnorm
    exact ih (fund α k) (fund_lt hne k) hlt_f hnorm

theorem F_le_of_lt_norm {a b : E0} {k : Nat} (hlt : b < a) (hnorm : norm b ≤ k) :
    F b k ≤ F a k :=
  Nat.le_trans (iterNat_F_ge_F b k) (F_step_iter hlt hnorm)

/-! ## 7. Parameter Growth `stepParam`, `bump` Soundness, and `liftOrd` -/

def stepParam (k : Nat) : Nat := k * k + 2 * k

def iterStepParam : Nat → Nat → Nat
  | 0,     k => k
  | d + 1, k => stepParam (iterStepParam d k)

theorem le_stepParam (k : Nat) : k ≤ stepParam k := by
  unfold stepParam; omega

theorem stepParam_pos {k : Nat} (hk : 1 ≤ k) : 1 ≤ stepParam k := by
  unfold stepParam; omega

theorem stepParam_mono {k1 k2 : Nat} (h : k1 ≤ k2) : stepParam k1 ≤ stepParam k2 := by
  unfold stepParam
  exact Nat.add_le_add (Nat.mul_le_mul h h) (Nat.mul_le_mul_left 2 h)

theorem max_stepParam_le {k m : Nat} :
    max (stepParam k) m ≤ stepParam (max k m) := by
  by_cases h : m ≤ k
  · rw [Nat.max_eq_left h, Nat.max_eq_left (Nat.le_trans h (le_stepParam k))]
    exact Nat.le_refl _
  · have hlt : k ≤ m := by omega
    rw [Nat.max_eq_right hlt]
    exact Nat.max_le.mpr ⟨stepParam_mono hlt, le_stepParam m⟩

theorem le_iterStepParam : (d k : Nat) → k ≤ iterStepParam d k
  | 0,     _ => Nat.le_refl _
  | d + 1, k => Nat.le_trans (le_iterStepParam d k) (le_stepParam _)

theorem iterStepParam_mono (d : Nat) {k1 k2 : Nat} (h : k1 ≤ k2) :
    iterStepParam d k1 ≤ iterStepParam d k2 := by
  induction d with
  | zero => exact h
  | succ d' ih => exact stepParam_mono ih

theorem iterStepParam_mono_depth {d1 d2 : Nat} (h : d1 ≤ d2) (k : Nat) :
    iterStepParam d1 k ≤ iterStepParam d2 k := by
  induction d2 with
  | zero =>
    have hd0 : d1 = 0 := by omega
    rw [hd0]
    exact Nat.le_refl _
  | succ d2' ih =>
    by_cases heq : d1 = d2' + 1
    · rw [heq]; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (le_stepParam _)

theorem iterStepParam_succ_right : (d k : Nat) →
    iterStepParam (d + 1) k = iterStepParam d (stepParam k)
  | 0,     _ => rfl
  | d + 1, k => congrArg stepParam (iterStepParam_succ_right d k)

theorem F_one_eq (x : Nat) : F 1 x = 2 * x + 1 := by
  have h1 : (0 : E0) + 1 = 1 := rfl
  rw [← h1, F_succ_eq 0 x]
  suffices ∀ m : Nat, iterNat (F 0) m x = x + m by
    have := this (x + 1); omega
  intro m
  induction m with
  | zero => rfl
  | succ m' ih =>
    change F 0 (iterNat (F 0) m' x) = x + (m' + 1)
    rw [ih, F_zero_eq]; omega

theorem F_ge_two_mul_add_one {a : E0} {x : Nat} (ha : (1 : E0) ≤ a) (hx : 1 ≤ x) :
    2 * x + 1 ≤ F a x := by
  rw [← F_one_eq x]
  rcases le_iff_lt_or_eq.mp ha with hlt | rfl
  · exact F_le_of_lt_norm hlt (by rw [norm_one_eq]; exact hx)
  · exact Nat.le_refl _

theorem iterNat_F_ge_stepParam {b : E0} {k : Nat} (hb : (1 : E0) ≤ b) (hk : 1 ≤ k) :
    stepParam k ≤ iterNat (F b) k k := by
  suffices ∀ i : Nat, k + i * (k + 1) ≤ iterNat (F b) i k by
    have h := this k
    unfold stepParam
    have hmul : k + k * (k + 1) = k * k + 2 * k := by
      rw [Nat.mul_add, Nat.mul_one]; omega
    omega
  intro i
  induction i with
  | zero => simp [iterNat]
  | succ i' ih =>
    let z := iterNat (F b) i' k
    have hz_ge : k ≤ z := by
      have : k + 0 ≤ k + i' * (k + 1) := Nat.add_le_add_left (Nat.zero_le _) k
      omega
    have h2z : 2 * z + 1 ≤ F b z := F_ge_two_mul_add_one hb (by omega)
    change k + (i' + 1) * (k + 1) ≤ F b z
    have hexp : (i' + 1) * (k + 1) = i' * (k + 1) + k + 1 := by
      rw [Nat.succ_mul]; omega
    omega

theorem F_bump_step {a b : E0} {k : Nat}
    (hk : 1 ≤ k) (hb : (1 : E0) ≤ b) (hlt : b < a) (hnorm : norm b ≤ k) :
    F b (stepParam k) ≤ F a k := by
  have h1 : stepParam k ≤ iterNat (F b) k k := iterNat_F_ge_stepParam hb hk
  have h2 : F b (stepParam k) ≤ F b (iterNat (F b) k k) := F_mono_right h1
  have h3 : iterNat (F b) (k + 1) k ≤ F a k := F_step_iter hlt hnorm
  exact Nat.le_trans h2 h3

theorem F_succ_stepParam {b : E0} {k : Nat} (hk : 1 ≤ k) (hb : (1 : E0) ≤ b) :
    F b (stepParam k) ≤ F (b + 1) k := by
  rw [F_succ_eq b k]
  exact F_mono_right (iterNat_F_ge_stepParam hb hk)

theorem F_addNat_iterStepParam {b : E0} (hb : (1 : E0) ≤ b) :
    (d : Nat) → {k : Nat} → 1 ≤ k →
    F b (iterStepParam d k) ≤ F (addNat b d) k
  | 0,     _, _  => Nat.le_refl _
  | d + 1, k, hk => by
    have ih := F_addNat_iterStepParam hb d (k := k) hk
    have hstep := F_succ_stepParam (b := addNat b d) (k := k) hk (one_le_addNat_of_one_le hb d)
    -- Wait: ih has F b (iterStepParam d k) ≤ F (addNat b d) k; we want iterStepParam (d + 1) k!
    -- Use iterStepParam_succ_right: iterStepParam (d + 1) k = iterStepParam d (stepParam k)!
    have ih2 := F_addNat_iterStepParam hb d (k := stepParam k) (stepParam_pos hk)
    rw [← iterStepParam_succ_right d k] at ih2
    exact Nat.le_trans ih2 hstep

theorem F_addNat_pos (a : E0) : (m : Nat) → {x : Nat} → 1 ≤ x →
    F a x + m ≤ F (addNat a m) x
  | 0,     _, _  => Nat.le_refl _
  | m + 1, x, hx => by
    have ih := F_addNat_pos a m hx
    rw [addNat_succ, F_succ_eq]
    cases x with
    | zero => omega
    | succ x' =>
      have hge1 : F (addNat a m) (x' + 1) ≤
          iterNat (F (addNat a m)) (x' + 1) (x' + 1) := by
        have h := iterNat_ge_of_gt (F_gt_self (addNat a m)) x' (x' + 1)
        exact F_mono_right (by omega)
      have hgt : iterNat (F (addNat a m)) (x' + 1) (x' + 1) <
          F (addNat a m) (iterNat (F (addNat a m)) (x' + 1) (x' + 1)) :=
        F_gt_self (addNat a m) _
      change F a (x' + 1) + (m + 1) ≤
        F (addNat a m) (iterNat (F (addNat a m)) (x' + 1) (x' + 1))
      omega

/-! ### Left-multiplication by `ω` (`shiftExp1`) and `liftOrd` -/

def rawOneAdd (e : RawE0) : RawE0 := rawAdd (.cons .zero .zero) e

private theorem rawOneAdd_isCNF (e : RawE0) (he : RawE0.isCNF e = true) :
    RawE0.isCNF (rawOneAdd e) = true :=
  rawAdd_isCNF (.cons .zero .zero) e rfl he

private theorem rawOneAdd_strictMono : (e1 e2 : RawE0) →
    RawE0.ltb e1 e2 = true → RawE0.ltb (rawOneAdd e1) (rawOneAdd e2) = true
  | .zero, .zero, h => nomatch h
  | .zero, .cons ee2 _, _ => by
    unfold rawOneAdd
    cases ee2 <;> simp [rawAdd, RawE0.ltb]
  | .cons _ _, .zero, h => nomatch h
  | .cons ee1 re1, .cons ee2 re2, h => by
    unfold rawOneAdd
    cases ee1 with
    | zero =>
      cases ee2 with
      | zero =>
        simp only [RawE0.ltb, beq_self_eq_true, ↓reduceIte] at h
        simp [rawAdd, RawE0.ltb, h]
      | cons _ _ =>
        simp [rawAdd, RawE0.ltb]
    | cons eee1 ree1 =>
      cases ee2 with
      | zero => simp [RawE0.ltb] at h
      | cons eee2 ree2 =>
        have h1 : RawE0.ltb .zero (.cons eee1 ree1) = true := rfl
        have h2 : RawE0.ltb .zero (.cons eee2 ree2) = true := rfl
        simp only [rawAdd, h1, h2, ↓reduceIte]
        exact h

private theorem rawOneAdd_inj {e1 e2 : RawE0} (heq : rawOneAdd e1 = rawOneAdd e2) : e1 = e2 := by
  cases h12 : RawE0.ltb e1 e2 with
  | true =>
    have := rawOneAdd_strictMono e1 e2 h12
    rw [heq, RawE0.ltb_irrefl] at this; exact nomatch this
  | false =>
    cases h21 : RawE0.ltb e2 e1 with
    | true =>
      have := rawOneAdd_strictMono e2 e1 h21
      rw [heq, RawE0.ltb_irrefl] at this; exact nomatch this
    | false => exact RawE0.ltb_total e1 e2 h12 h21

private theorem rawNorm_oneAdd_le (e : RawE0) : rawNorm (rawOneAdd e) ≤ rawNorm e + 1 := by
  unfold rawOneAdd
  cases e with
  | zero =>
    change rawNorm (.cons .zero .zero) ≤ rawNorm .zero + 1
    rw [rawNorm_cons, rawNorm_zero]; simp [countRun]
  | cons ee re =>
    cases ee with
    | zero =>
      simp only [rawAdd, RawE0.ltb, Bool.false_eq_true, ↓reduceIte]
      change rawNorm (.cons .zero (.cons .zero re)) ≤ rawNorm (.cons .zero re) + 1
      rw [rawNorm_cons, rawNorm_cons]
      simp only [countRun, beq_self_eq_true, ↓reduceIte]
      omega
    | cons eee ree =>
      have h1 : RawE0.ltb .zero (.cons eee ree) = true := rfl
      simp only [rawAdd, h1, ↓reduceIte]
      omega

def rawShiftExp1 : RawE0 → RawE0
  | .zero     => .zero
  | .cons e r => .cons (rawOneAdd e) (rawShiftExp1 r)

private theorem rawShiftExp1_isCNF : (x : RawE0) → RawE0.isCNF x = true →
    RawE0.isCNF (rawShiftExp1 x) = true
  | .zero, _ => rfl
  | .cons e .zero, hx => rawOneAdd_isCNF e hx
  | .cons e1 (.cons e2 r), hx => by
    simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hx
    rcases hx with ⟨⟨hle, he1⟩, hr⟩
    have ih := rawShiftExp1_isCNF (.cons e2 r) hr
    change (!RawE0.ltb (rawOneAdd e1) (rawOneAdd e2) &&
      RawE0.isCNF (rawOneAdd e1) && RawE0.isCNF (rawShiftExp1 (.cons e2 r))) = true
    have hle' : RawE0.ltb (rawOneAdd e1) (rawOneAdd e2) = false := by
      cases hbad : RawE0.ltb (rawOneAdd e1) (rawOneAdd e2) with
      | false => rfl
      | true =>
        by_cases heq : e1 = e2
        · subst heq; rw [RawE0.ltb_irrefl] at hbad; exact nomatch hbad
        · have h21 : RawE0.ltb e2 e1 = true := by
            cases h : RawE0.ltb e2 e1 with
            | true => rfl
            | false => exact absurd (RawE0.ltb_total e1 e2 hle h) heq
          have h21' := rawOneAdd_strictMono e2 e1 h21
          rw [RawE0.ltb_asym _ _ h21'] at hbad; exact nomatch hbad
    simp [hle', rawOneAdd_isCNF e1 he1, ih]

def shiftExp1 (a : E0) : E0 := ⟨rawShiftExp1 a.val, rawShiftExp1_isCNF a.val a.property⟩

theorem one_le_shiftExp1_of_ne_zero {a : E0} (ha : a ≠ 0) : (1 : E0) ≤ shiftExp1 a := by
  change RawE0.ltb (rawShiftExp1 a.val) (.cons .zero .zero) = false
  cases hav : a.val with
  | zero => exact absurd (Subtype.ext hav) ha
  | cons ea ra =>
    simp [rawShiftExp1, RawE0.ltb]

private theorem countRun_rawShiftExp1 (e : RawE0) : (r : RawE0) →
    countRun (rawOneAdd e) (rawShiftExp1 r) =
      ((countRun e r).1, rawShiftExp1 (countRun e r).2)
  | .zero => rfl
  | .cons e' r' => by
    simp only [rawShiftExp1, countRun]
    by_cases heq : e' = e
    · subst heq
      simp [countRun_rawShiftExp1 e' r']
    · have hne' : rawOneAdd e' ≠ rawOneAdd e := fun h => heq (rawOneAdd_inj h)
      simp [beq_false_of_ne heq, beq_false_of_ne hne', rawShiftExp1]

private theorem rawNorm_shiftExp1_le_aux : (n : Nat) → (x : RawE0) → sizeOf x ≤ n →
    rawNorm (rawShiftExp1 x) ≤ rawNorm x + 1
  | _, .zero, _ => by simp [rawShiftExp1]
  | n, .cons e r, hsz => by
    cases n with
    | zero => simp only [RawE0.cons.sizeOf_spec] at hsz; omega
    | succ n' =>
      simp only [rawShiftExp1]
      rw [rawNorm_cons, countRun_rawShiftExp1 e r]
      dsimp only
      have hcr_sz : sizeOf (countRun e r).2 ≤ n' := by
        have hc := countRun_size e r
        simp only [RawE0.cons.sizeOf_spec] at hsz
        omega
      have ihtail := rawNorm_shiftExp1_le_aux n' (countRun e r).2 hcr_sz
      have he := rawNorm_oneAdd_le e
      rw [rawNorm_cons e r]
      omega

theorem norm_shiftExp1_le (a : E0) : norm (shiftExp1 a) ≤ norm a + 1 :=
  rawNorm_shiftExp1_le_aux (sizeOf a.val) a.val (Nat.le_refl _)

private theorem rawShiftExp1_strictMono : (x y : RawE0) →
    RawE0.ltb x y = true → RawE0.ltb (rawShiftExp1 x) (rawShiftExp1 y) = true
  | .zero, .zero, h => nomatch h
  | .cons _ _, .zero, h => nomatch h
  | .zero, .cons _ _, _ => rfl
  | .cons ex rx, .cons ey ry, h => by
    simp only [RawE0.ltb] at h
    simp only [rawShiftExp1, RawE0.ltb]
    by_cases heq : ex = ey
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      exact rawShiftExp1_strictMono rx ry h
    · rw [beq_false_of_ne heq] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hne' : rawOneAdd ex ≠ rawOneAdd ey := fun hh => heq (rawOneAdd_inj hh)
      rw [beq_false_of_ne hne']
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact rawOneAdd_strictMono ex ey h

theorem shiftExp1_strictMono {b a : E0} (h : b < a) : shiftExp1 b < shiftExp1 a :=
  rawShiftExp1_strictMono b.val a.val h

private theorem raw_add_one_lt_shiftExp1 : (x a : RawE0) →
    RawE0.ltb x (rawShiftExp1 a) = true →
    RawE0.ltb (rawAdd x (.cons .zero .zero)) (rawShiftExp1 a) = true
  | .zero, .zero, h => nomatch h
  | .cons _ _, .zero, h => nomatch h
  | .zero, .cons ea _, _ => by
    have hpos : RawE0.ltb .zero (rawOneAdd ea) = true := by
      unfold rawOneAdd; cases ea with | zero => rfl | cons ee _ => cases ee <;> rfl
    have hne : (.zero : RawE0) ≠ rawOneAdd ea := by
      intro hh; rw [← hh] at hpos; exact nomatch hpos
    simp only [rawAdd, rawShiftExp1, RawE0.ltb, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
    exact hpos
  | .cons ex rx, .cons ea ra, h => by
    have hnl : RawE0.ltb ex .zero = false := by cases ex <;> rfl
    simp only [rawAdd, hnl, Bool.false_eq_true, ↓reduceIte, rawShiftExp1, RawE0.ltb] at h ⊢
    by_cases heq : ex = rawOneAdd ea
    · subst heq
      simp only [beq_self_eq_true, ↓reduceIte] at h ⊢
      exact raw_add_one_lt_shiftExp1 rx ra h
    · rw [beq_false_of_ne heq] at h ⊢
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact h

theorem addNat_shiftExp1_lt {b a : E0} (h : b < a) :
    (m : Nat) → addNat (shiftExp1 b) m < shiftExp1 a
  | 0     => shiftExp1_strictMono h
  | m + 1 => raw_add_one_lt_shiftExp1 (addNat (shiftExp1 b) m).val a.val (addNat_shiftExp1_lt h m)

def liftOrd (deg : Nat) (a : E0) : E0 := addNat (shiftExp1 a) (deg + 2)

theorem F_liftOrd_step {deg k : Nat} {a b : E0}
    (hk : deg + 2 ≤ k)
    (hlt : b < a)
    (hnorm : norm b ≤ iterStepParam (deg + 1) k) :
    F (liftOrd deg b) (iterStepParam (deg + 1) k) ≤ F (liftOrd deg a) k := by
  let K := iterStepParam (deg + 1) k
  let K1 := iterStepParam (deg + 2) k
  have ha_ne : a ≠ 0 := by intro h0; subst h0; exact not_lt_zero b hlt
  have h1sa : (1 : E0) ≤ shiftExp1 a := one_le_shiftExp1_of_ne_zero ha_ne
  have hk1 : 1 ≤ k := by omega
  have hstep_a : F (shiftExp1 a) K1 ≤ F (liftOrd deg a) k :=
    F_addNat_iterStepParam h1sa (deg + 2) hk1
  have hlt_lb : liftOrd deg b < shiftExp1 a := addNat_shiftExp1_lt hlt (deg + 2)
  have hK_ge : deg + 2 ≤ K := Nat.le_trans hk (le_iterStepParam (deg + 1) k)
  have hK_sq : 2 * K ≤ K * K := by
    have h2 : 2 ≤ K := by omega
    exact Nat.mul_le_mul_right K h2
  have hnorm_lb : norm (liftOrd deg b) ≤ K1 := by
    unfold liftOrd
    have h1 := norm_addNat_le (shiftExp1 b) (deg + 2)
    have h2 := norm_shiftExp1_le b
    change norm (addNat (shiftExp1 b) (deg + 2)) ≤ K * K + 2 * K
    omega
  have hstep_b : F (liftOrd deg b) K1 ≤ F (shiftExp1 a) K1 :=
    F_le_of_lt_norm hlt_lb hnorm_lb
  have hmono : F (liftOrd deg b) K ≤ F (liftOrd deg b) K1 :=
    F_mono_right (le_stepParam K)
  exact Nat.le_trans hmono (Nat.le_trans hstep_b hstep_a)

end BeeperPA.CutElim

import BeeperPA.Stair26.Defs
import BeeperPA.Worm.Greedy

/-!
# Smoothed Worms (`SF`), Quadratic & Limit-Marker Norm Bounds, Rank Invariance, and Lexical Order

Formalizes the first half of `kapila-stair-transition-beeper-26/README.md` §3:
- Rising ramp `ramp` and smoothing map `smoothFrom (p : Nat) : Worm → Worm` (`smooth := smoothFrom 0`)
- Smoothed normal-form class `InSF` and smoothed ordinal norm `smoothNorm`
- Quadratic norm bound `smoothNorm β ≤ (wormNorm β) ^ 2` and linear-tail limit-marker bound
  `smoothNorm (omegaSqMul α + omegaMul r) ≤ 25 * (wormNorm α) ^ 2 + 3 * r`
- Ordinal rank invariance `o_smoothFrom_zero : o (smoothFrom 0 X) = o X`
- NF no-double-strict-rise property and lexical-ordinal equivalence on `SF`:
  `wormLtLex (smoothFrom 0 U) (smoothFrom 0 V) = true ↔ o U < o V`.
-/

set_option autoImplicit false

namespace BeeperPA.Stair26

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm
open BeeperPA.Worm.OrdinalExtra

/-! ## 1. Rising Ramps `rampSteps`, `ramp`, and Smoothing Map `smoothFrom` -/

/-- Rising unit-step sequence `[start, start + 1, ..., start + m - 1]` of length `m`. -/
def rampSteps (start : Nat) : Nat → Worm
  | 0 => []
  | m + 1 => start :: rampSteps (start + 1) m

/-- Rising ramp `[lo, lo + 1, ..., hi - 1]` when `lo < hi`, and `[]` when `hi ≤ lo`. -/
def ramp (lo hi : Nat) : Worm :=
  rampSteps lo (hi - lo)

/-- Fill every strict rise `p + 1 < a` in a worm with `[p + 1, ..., a - 1]`. -/
def smoothFrom (p : Nat) : Worm → Worm
  | [] => []
  | a :: xs => ramp (p + 1) a ++ (a :: smoothFrom a xs)

/-- Canonical smoothing map `S(X) = smoothFrom 0 X` starting from implicit digit `0`. -/
def smooth (X : Worm) : Worm :=
  smoothFrom 0 X

/-- Implicit predecessor height at the end of `P` (`0` if `P = []`, else `lastVal P`). -/
def prevHeight (P : Worm) : Nat :=
  if P.isEmpty then 0 else lastVal P

/-- Image class `SF = { S(X) : isNF X = true }` of smoothed normal-form worms. -/
def InSF (W : Worm) : Prop :=
  ∃ X : Worm, isNF X = true ∧ smoothFrom 0 X = W

/-- Smoothed ordinal norm `N_s(β) = wormSize (smoothFrom 0 (canonWorm β))`. -/
def smoothNorm (β : E0) : Nat :=
  wormSize (smoothFrom 0 (canonWorm β))

@[simp] theorem prevHeight_nil : prevHeight [] = 0 := rfl

@[simp] theorem prevHeight_snoc (U : Worm) (x : Nat) : prevHeight (U ++ [x]) = x := by
  unfold prevHeight
  have hne : U ++ [x] ≠ [] := append_singleton_ne_nil U x
  have hemp : (U ++ [x]).isEmpty = false := by
    cases h : U ++ [x] with | nil => exact absurd h hne | cons _ _ => rfl
  rw [hemp]
  simp [lastVal_append_nonempty U [x] (cons_ne_nil_worm x [])]

theorem prevHeight_of_ne_nil {U : Worm} (hU : U ≠ []) : prevHeight U = lastVal U := by
  unfold prevHeight
  cases U with
  | nil => exact absurd rfl hU
  | cons _ _ => rfl

@[simp] theorem smoothFrom_nil (p : Nat) : smoothFrom p [] = [] := rfl

@[simp] theorem smoothFrom_cons (p a : Nat) (xs : Worm) :
    smoothFrom p (a :: xs) = ramp (p + 1) a ++ (a :: smoothFrom a xs) := rfl

theorem ramp_of_le {lo hi : Nat} (h : hi ≤ lo) : ramp lo hi = [] := by
  unfold ramp
  have hsub : hi - lo = 0 := by omega
  rw [hsub]
  rfl

theorem ramp_cons {lo hi : Nat} (h : lo < hi) :
    ramp lo hi = lo :: ramp (lo + 1) hi := by
  unfold ramp
  have hsub : hi - lo = (hi - (lo + 1)) + 1 := by omega
  rw [hsub]
  rfl

theorem rampSteps_add (start : Nat) : (m1 m2 : Nat) →
    rampSteps start (m1 + m2) = rampSteps start m1 ++ rampSteps (start + m1) m2
  | 0, m2 => by simp [rampSteps]
  | m1 + 1, m2 => by
    have h1 : m1 + 1 + m2 = (m1 + m2) + 1 := by omega
    have h2 : start + (m1 + 1) = start + 1 + m1 := by omega
    rw [h1, rampSteps, rampSteps, rampSteps_add (start + 1) m1 m2, h2]
    rfl

theorem ramp_split {lo mid hi : Nat} (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    ramp lo hi = ramp lo mid ++ ramp mid hi := by
  unfold ramp
  have hsub : hi - lo = (mid - lo) + (hi - mid) := by omega
  have hmid : lo + (mid - lo) = mid := by omega
  rw [hsub, rampSteps_add, hmid]

theorem ramp_snoc {lo hi : Nat} (h : lo < hi) :
    ramp lo hi = ramp lo (hi - 1) ++ [hi - 1] := by
  rw [ramp_split (mid := hi - 1) (by omega) (by omega)]
  congr 1
  rw [ramp_cons (by omega), ramp_of_le (by omega)]

@[simp] theorem smoothFrom_zero_cons (p : Nat) (xs : Worm) :
    smoothFrom p (0 :: xs) = 0 :: smoothFrom 0 xs := by
  rw [smoothFrom_cons, ramp_of_le (by omega), List.nil_append]

theorem smoothFrom_of_le {p a : Nat} (h : a ≤ p + 1) (xs : Worm) :
    smoothFrom p (a :: xs) = a :: smoothFrom a xs := by
  rw [smoothFrom_cons, ramp_of_le h, List.nil_append]

theorem smoothFrom_ne_nil (p : Nat) : {X : Worm} → X ≠ [] → smoothFrom p X ≠ []
  | [], hne => absurd rfl hne
  | a :: xs, _ => by
    rw [smoothFrom_cons]
    intro hc
    exact nomatch (List.append_eq_nil_iff.mp hc).2

theorem lastVal_smoothFrom : (p : Nat) → {X : Worm} → X ≠ [] →
    lastVal (smoothFrom p X) = lastVal X
  | _, [], hne => absurd rfl hne
  | p, [a], _ => by
    have heq : smoothFrom p [a] = ramp (p + 1) a ++ [a] := rfl
    rw [heq, lastVal_append_nonempty _ [a] (cons_ne_nil_worm a [])]
  | p, a :: b :: xs, _ => by
    have hne : smoothFrom a (b :: xs) ≠ [] := smoothFrom_ne_nil a (cons_ne_nil_worm b xs)
    have heq : smoothFrom p (a :: b :: xs) = (ramp (p + 1) a ++ [a]) ++ smoothFrom a (b :: xs) := by
      simp [smoothFrom_cons, List.append_assoc]
    rw [heq, lastVal_append_nonempty _ _ hne]
    exact lastVal_smoothFrom a (cons_ne_nil_worm b xs)

theorem smoothFrom_append : (p : Nat) → (U V : Worm) →
    smoothFrom p (U ++ V) =
      smoothFrom p U ++ smoothFrom (if U.isEmpty then p else lastVal U) V
  | p, [], V => by simp
  | p, [u], V => by
    simp [smoothFrom_cons, List.append_assoc]
  | p, u :: u2 :: us, V => by
    have ih := smoothFrom_append u (u2 :: us) V
    simp only [List.cons_append, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, lastVal] at ih ⊢
    conv => lhs; rw [smoothFrom_cons]
    conv => rhs; arg 1; rw [smoothFrom_cons]
    rw [ih]
    simp [List.append_assoc]

theorem smoothFrom_append_zero (p : Nat) (U V : Worm) :
    smoothFrom p (U ++ [0] ++ V) = smoothFrom p U ++ [0] ++ smoothFrom 0 V := by
  have heq : U ++ [0] ++ V = U ++ (0 :: V) := by simp [List.append_assoc]
  rw [heq, smoothFrom_append, smoothFrom_zero_cons]
  simp [List.append_assoc]

theorem isZeroFree_rampSteps : (start m : Nat) → 1 ≤ start →
    isZeroFree (rampSteps start m) = true
  | _, 0, _ => rfl
  | start, m + 1, hs => by
    simp only [rampSteps, isZeroFree, Bool.and_eq_true, bne_iff_ne]
    exact ⟨by omega, isZeroFree_rampSteps (start + 1) m (by omega)⟩

theorem isZeroFree_ramp {lo : Nat} (hlo : 1 ≤ lo) (hi : Nat) :
    isZeroFree (ramp lo hi) = true :=
  isZeroFree_rampSteps lo (hi - lo) hlo

theorem isZeroFree_smoothFrom : (p : Nat) → {X : Worm} → isZeroFree X = true →
    isZeroFree (smoothFrom p X) = true
  | _, [], _ => rfl
  | p, a :: xs, hzf => by
    simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at hzf
    rw [smoothFrom_cons, isZeroFree_append]
    simp only [Bool.and_eq_true, isZeroFree_ramp (Nat.succ_pos p), true_and, isZeroFree, bne_iff_ne]
    exact ⟨hzf.1, isZeroFree_smoothFrom a hzf.2⟩

theorem isSmoothFrom_rampSteps_snoc : (p m : Nat) →
    isSmoothFrom p (rampSteps (p + 1) m ++ [p + 1 + m]) = true
  | p, 0 => by
    simp [rampSteps, isSmoothFrom]
  | p, m + 1 => by
    have hidx : p + 1 + (m + 1) = (p + 1) + 1 + m := by omega
    rw [rampSteps, List.cons_append, hidx]
    simp only [isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.le_refl _, isSmoothFrom_rampSteps_snoc (p + 1) m⟩

theorem isSmoothFrom_ramp_snoc (p a : Nat) :
    isSmoothFrom p (ramp (p + 1) a ++ [a]) = true := by
  by_cases h : a ≤ p + 1
  · rw [ramp_of_le h, List.nil_append]
    simp [isSmoothFrom, h]
  · unfold ramp
    have heq : p + 1 + (a - (p + 1)) = a := by omega
    have hs := isSmoothFrom_rampSteps_snoc p (a - (p + 1))
    rwa [heq] at hs

theorem isSmoothFrom_smoothFrom : (p : Nat) → (X : Worm) →
    isSmoothFrom p (smoothFrom p X) = true
  | _, [] => rfl
  | p, a :: xs => by
    have heq : smoothFrom p (a :: xs) = (ramp (p + 1) a ++ [a]) ++ smoothFrom a xs := by
      simp [smoothFrom_cons, List.append_assoc]
    have hne : ramp (p + 1) a ++ [a] ≠ [] := append_singleton_ne_nil _ a
    have hemp : (ramp (p + 1) a ++ [a]).isEmpty = false := by
      cases h : ramp (p + 1) a ++ [a] with
      | nil => exact absurd h hne
      | cons _ _ => rfl
    have hlast : lastVal (ramp (p + 1) a ++ [a]) = a :=
      lastVal_append_nonempty _ [a] (cons_ne_nil_worm a [])
    rw [heq, isSmoothFrom_append, hemp, hlast]
    simp [isSmoothFrom_ramp_snoc p a, isSmoothFrom_smoothFrom a xs]

theorem isSmooth_smoothFrom_zero (X : Worm) : isSmooth (smoothFrom 0 X) = true :=
  isSmoothFrom_smoothFrom 0 X

theorem InSF.isSmooth {W : Worm} (h : InSF W) : isSmooth W = true := by
  obtain ⟨X, _, rfl⟩ := h
  exact isSmooth_smoothFrom_zero X

theorem smoothFrom_of_isSmoothFrom : (p : Nat) → {X : Worm} →
    isSmoothFrom p X = true → smoothFrom p X = X
  | _, [], _ => rfl
  | p, a :: xs, hs => by
    simp only [isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq] at hs
    rw [smoothFrom_of_le hs.1, smoothFrom_of_isSmoothFrom a hs.2]

@[simp] theorem smoothFrom_idem (p : Nat) (X : Worm) :
    smoothFrom p (smoothFrom p X) = smoothFrom p X :=
  smoothFrom_of_isSmoothFrom p (isSmoothFrom_smoothFrom p X)

theorem maxLetter_append : (A B : Worm) →
    maxLetter (A ++ B) = Nat.max (maxLetter A) (maxLetter B)
  | [], _ => by simp [maxLetter]
  | a :: as, B => by
    simp only [List.cons_append, maxLetter, maxLetter_append as B, Nat.max_assoc]

theorem maxLetter_rampSteps_le : (start m hi : Nat) → start + m ≤ hi →
    maxLetter (rampSteps start m) ≤ hi
  | _, 0, _, _ => Nat.zero_le _
  | start, m + 1, hi, hle => by
    simp only [rampSteps, maxLetter]
    exact Nat.max_le.mpr ⟨by omega, maxLetter_rampSteps_le (start + 1) m hi (by omega)⟩

@[simp] theorem maxLetter_smoothFrom : (p : Nat) → (X : Worm) →
    maxLetter (smoothFrom p X) = maxLetter X
  | _, [] => rfl
  | p, a :: xs => by
    have ih := maxLetter_smoothFrom a xs
    have hramp : maxLetter (ramp (p + 1) a) ≤ a := by
      by_cases h : a ≤ p + 1
      · rw [ramp_of_le h]; exact Nat.zero_le a
      · exact maxLetter_rampSteps_le (p + 1) (a - (p + 1)) a (by omega)
    rw [smoothFrom_cons, maxLetter_append]
    simp only [maxLetter, ih]
    exact Nat.le_antisymm
      (Nat.max_le.mpr ⟨Nat.le_trans hramp (Nat.le_max_left _ _), Nat.le_refl _⟩)
      (Nat.le_max_right _ _)

/-! ## 2. Quadratic Norm Bound and Linear-Tail Limit-Marker `smoothNorm` Bound -/

theorem wormSize_rampSteps_le : (start m bound : Nat) → start + m ≤ bound →
    wormSize (rampSteps start m) ≤ m * (bound + 1)
  | _, 0, _, _ => by simp [rampSteps]
  | start, m + 1, bound, hle => by
    have ih := wormSize_rampSteps_le (start + 1) m bound (by omega)
    simp only [rampSteps, wormSize_cons, Nat.succ_mul]
    omega

theorem wormSize_ramp_snoc_le (p a : Nat) :
    wormSize (ramp (p + 1) a ++ [a]) ≤ (a + 1) ^ 2 := by
  rw [wormSize_append, wormSize_singleton]
  by_cases h : a ≤ p + 1
  · rw [ramp_of_le h, wormSize_nil]
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have : 1 * (a + 1) ≤ (a + 1) * (a + 1) := Nat.mul_le_mul_right (a + 1) (by omega)
    omega
  · unfold ramp
    have hm_le : a - (p + 1) ≤ a := by omega
    have hsz := wormSize_rampSteps_le (p + 1) (a - (p + 1)) a (by omega)
    have hmul : (a - (p + 1)) * (a + 1) ≤ a * (a + 1) := Nat.mul_le_mul_right (a + 1) hm_le
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul]
    omega

/-- Smoothing any worm `X` from any height `p` squares its `wormSize` at worst. -/
theorem wormSize_smoothFrom_le : (p : Nat) → (X : Worm) →
    wormSize (smoothFrom p X) ≤ (wormSize X) ^ 2
  | _, [] => by simp
  | p, a :: xs => by
    have heq : smoothFrom p (a :: xs) = (ramp (p + 1) a ++ [a]) ++ smoothFrom a xs := by
      simp [smoothFrom_cons, List.append_assoc]
    rw [heq, wormSize_append, wormSize_cons]
    have h1 := wormSize_ramp_snoc_le p a
    have h2 := wormSize_smoothFrom_le a xs
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.add_mul, Nat.mul_add] at h1 h2 ⊢
    omega

/-- Quadratic smoothed-norm bound `smoothNorm β ≤ (wormNorm β) ^ 2`. -/
theorem smoothNorm_le_wormNorm_sq (β : E0) :
    smoothNorm β ≤ (wormNorm β) ^ 2 :=
  wormSize_smoothFrom_le 0 (canonWorm β)

theorem rawCanonWorm_append_inf :
    (u v : RawE0) → RawE0.isCNF (rawAppend u v) = true →
    u ≠ .zero → isSuccRaw u = false →
    ∀ ev1 ev2 rv, v = .cons (.cons ev1 ev2) rv →
      rawCanonWorm (rawAppend u v) = rawCanonWorm u ++ [0] ++ rawCanonWorm v
  | .zero, _, _, hu, _, _, _, _, _ => absurd rfl hu
  | .cons .zero .zero, _, _, _, hns, _, _, _, _ => nomatch hns
  | .cons .zero (.cons e2 r2), _, hcnf, _, hns, _, _, _, _ => by
    obtain ⟨m, hm_eq⟩ := cnf_cons_zero_eq_repeatOmega (.cons e2 r2) (rawAppend_isCNF_parts _ _ hcnf).1
    have hsucc_rep : ∀ k, isSuccRaw (.cons .zero (repeatOmega .zero k)) = true := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [repeatOmega, isSuccRaw_cons_cons]; exact ih
    rw [hm_eq, hsucc_rep m] at hns
    cases hns
  | .cons (.cons ee er) .zero, _, _, _, _, ev1, ev2, rv, rfl => rfl
  | .cons (.cons ee er) (.cons .zero r2), _, hcnf, _, hns, _, _, _, _ => by
    have hu_cnf := (rawAppend_isCNF_parts (.cons (.cons ee er) (.cons .zero r2)) _ hcnf).1
    have ⟨_, hr⟩ := isCNF_tail hu_cnf
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r2 hr
    rw [isSuccRaw_cons_cons] at hns
    have hsucc_rep : ∀ k, isSuccRaw (.cons .zero (repeatOmega .zero k)) = true := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [repeatOmega, isSuccRaw_cons_cons]; exact ih
    rw [hsucc_rep m] at hns
    cases hns
  | .cons (.cons ee er) (.cons (.cons ee2 er2) r2), v, hcnf, _, hns, ev1, ev2, rv, hv => by
    rw [isSuccRaw_cons_cons] at hns
    have ⟨_, htail_cnf⟩ := isCNF_tail hcnf
    have ih := rawCanonWorm_append_inf (.cons (.cons ee2 er2) r2) v htail_cnf
      (fun hc => nomatch hc) hns ev1 ev2 rv hv
    subst hv
    dsimp only [rawAppend, rawCanonWorm] at ih ⊢
    rw [ih]
    simp [List.append_assoc]

theorem canonWorm_normalAdd_inf {ρ ζ : E0}
    (hρ : ρ.isLimit = true) (hnorm : IsNormalAdd ρ ζ) (hζ : omega ≤ ζ) :
    canonWorm (ρ + ζ) = canonWorm ρ ++ [0] ++ canonWorm ζ := by
  obtain ⟨hρ_ne, hρ_ns⟩ := isLimit_iff.mp hρ
  have hζ_ne : ζ ≠ 0 := ne_of_gt (lt_of_lt_of_le (omegaPow_pos 1) hζ)
  cases hv : ζ.val with
  | zero => exact absurd (Subtype.ext hv) hζ_ne
  | cons ez rz =>
    cases ez with
    | zero =>
      obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega rz (by rw [← hv]; exact ζ.property)
      have hζ_eq : ζ = ofNat (m + 1) := Subtype.ext (hv.trans (ofNat_eq_repeatOmega (m + 1)).symm)
      rw [hζ_eq] at hζ
      exact absurd (ofNat_lt_omega (m + 1)) (not_lt_iff_le.mpr hζ)
    | cons eez erz =>
      unfold canonWorm
      rw [normalAdd_val hnorm]
      exact rawCanonWorm_append_inf ρ.val ζ.val hnorm
        (fun hc => hρ_ne (Subtype.ext hc)) hρ_ns eez erz rz hv

theorem canonWorm_add_omegaMul {ρ : E0} (hρ : ρ.isLimit = true) :
    (r : Nat) → IsNormalAdd ρ (omegaMul r) →
    canonWorm (ρ + omegaMul r) = canonWorm ρ ++ repeatWorm [0, 1] r
  | 0, _ => by simp [repeatWorm]
  | r + 1, hnorm => by
    let ρ' := ρ + omegaMul r
    have hnorm_r : IsNormalAdd ρ (omegaMul r) := by
      change RawE0.isCNF (rawAppend ρ.val (repeatOmega (1 : E0).val r)) = true
      have hcnf : RawE0.isCNF (rawAppend ρ.val (repeatOmega (1 : E0).val (r + 1))) = true := hnorm
      rw [← rawAppend_repeatOmega_one (1 : E0).val r, ← rawAppend_assoc] at hcnf
      exact (rawAppend_isCNF_parts _ _ hcnf).1
    have hnorm_om : IsNormalAdd ρ' omega := by
      change RawE0.isCNF (rawAppend (ρ + omegaMul r).val (.cons (1 : E0).val .zero)) = true
      rw [normalAdd_val hnorm_r, rawAppend_assoc]
      change RawE0.isCNF (rawAppend ρ.val (rawAppend (repeatOmega (1 : E0).val r) (.cons (1 : E0).val .zero))) = true
      rw [rawAppend_repeatOmega_one (1 : E0).val r]
      exact hnorm
    have hρ'_lim : ρ'.isLimit = true := by
      cases r with
      | zero => simpa [ρ'] using hρ
      | succ m =>
        obtain ⟨hne, hns⟩ := isLimit_iff.mp (omegaMul_isLimit (Nat.succ_pos m))
        exact isLimit_iff.mpr ⟨add_ne_zero_of_right hne, by rw [isSucc_normalAdd hnorm_r hne, hns]⟩
    have hsum_eq : ρ + omegaMul (r + 1) = ρ' + omega := by
      rw [omegaMul_succ, ← add_assoc]
    have hcan_om : canonWorm omega = [1] := rfl
    rw [hsum_eq, canonWorm_normalAdd_inf hρ'_lim hnorm_om (le_refl omega),
        canonWorm_add_omegaMul hρ r hnorm_r, hcan_om, repeatWorm_snoc]
    simp [List.append_assoc]

theorem isSmoothFrom_repeat_zero_one : (r p : Nat) →
    isSmoothFrom p (repeatWorm [0, 1] r) = true
  | 0, _ => rfl
  | r + 1, p => by
    change isSmoothFrom p (0 :: 1 :: repeatWorm [0, 1] r) = true
    simp only [isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨Nat.zero_le _, Nat.le_refl 1, isSmoothFrom_repeat_zero_one r 1⟩

/-- Exact linear-tail smoothed norm identity `smoothNorm (ρ + ω · r) = smoothNorm ρ + 3 * r`
    for any limit ordinal `ρ` with normal sum `ρ + ω · r`. -/
theorem smoothNorm_add_omegaMul {ρ : E0} (hρ : ρ.isLimit = true) (r : Nat)
    (hnorm : IsNormalAdd ρ (omegaMul r)) :
    smoothNorm (ρ + omegaMul r) = smoothNorm ρ + 3 * r := by
  unfold smoothNorm
  rw [canonWorm_add_omegaMul hρ r hnorm, smoothFrom_append,
      smoothFrom_of_isSmoothFrom _ (isSmoothFrom_repeat_zero_one r _),
      wormSize_append, wormSize_repeatWorm]
  have h3 : wormSize [0, 1] = 3 := rfl
  rw [h3, Nat.mul_comm r 3]

/-- Smoothed norm bound for `100L` limit markers `ω² · α + ω · r`:
    `smoothNorm (omegaSqMul α + omegaMul r) ≤ 25 * (wormNorm α) ^ 2 + 3 * r`. -/
theorem smoothNorm_omegaSqMul_add_omegaMul_le {α : E0} (hα : α ≠ 0) (r : Nat) :
    smoothNorm (omegaSqMul α + omegaMul r) ≤ 25 * (wormNorm α) ^ 2 + 3 * r := by
  have hlim : (omegaSqMul α).isLimit = true := omegaSqMul_isLimit hα
  have hnorm : IsNormalAdd (omegaSqMul α) (omegaMul r) := omegaSqMul_normal_omegaMul α r
  rw [smoothNorm_add_omegaMul hlim r hnorm]
  have hsq : smoothNorm (omegaSqMul α) ≤ (wormNorm (omegaSqMul α)) ^ 2 :=
    smoothNorm_le_wormNorm_sq (omegaSqMul α)
  have h5 : wormNorm (omegaSqMul α) ≤ 5 * wormNorm α := wormNorm_omegaSqMul_le α
  have h25 : (wormNorm (omegaSqMul α)) ^ 2 ≤ 25 * (wormNorm α) ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    have := Nat.mul_le_mul h5 h5
    have hrew : (5 * wormNorm α) * (5 * wormNorm α) = 25 * (wormNorm α * wormNorm α) := by
      rw [← Nat.mul_assoc, Nat.mul_comm (5 * wormNorm α) 5, ← Nat.mul_assoc,
          show 5 * 5 = 25 from rfl, Nat.mul_assoc]
    rwa [hrew] at this
  omega

/-- Budget bound `U(L) = 25 * L^2 + 300 * L` for any limit marker `ω² · α + ω · r`
    with `α ≠ 0`, `wormNorm α ≤ L`, and `r ≤ 100 * L`. -/
theorem smoothNorm_limit_marker_budget {α : E0} (hα : α ≠ 0) {L r : Nat}
    (hL : wormNorm α ≤ L) (hr : r ≤ 100 * L) :
    smoothNorm (omegaSqMul α + omegaMul r) ≤ 25 * L ^ 2 + 300 * L := by
  have h1 := smoothNorm_omegaSqMul_add_omegaMul_le hα r
  have hL2 : (wormNorm α) ^ 2 ≤ L ^ 2 := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    exact Nat.mul_le_mul hL hL
  have h25 : 25 * (wormNorm α) ^ 2 ≤ 25 * L ^ 2 := Nat.mul_le_mul_left 25 hL2
  omega

/-! ## 3. Ordinal Rank Invariance `o (smoothFrom 0 X) = o X` -/

theorem decrWorm_rampSteps_succ : (start m : Nat) →
    decrWorm (rampSteps (start + 1) m) = rampSteps start m
  | _, 0 => rfl
  | start, m + 1 => by
    simp [rampSteps, decrWorm_cons, decrWorm_rampSteps_succ (start + 1) m]

theorem decrWorm_ramp_succ (lo hi : Nat) :
    decrWorm (ramp (lo + 1) (hi + 1)) = ramp lo hi := by
  unfold ramp
  have hsub : (hi + 1) - (lo + 1) = hi - lo := by omega
  rw [hsub]
  exact decrWorm_rampSteps_succ lo (hi - lo)

theorem decrWorm_smoothFrom_succ : (p : Nat) → {B : Worm} → isZeroFree B = true →
    decrWorm (smoothFrom (p + 1) B) = smoothFrom p (decrWorm B)
  | _, [], _ => rfl
  | p, b :: bs, hzf => by
    simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at hzf
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ b)
    rw [Nat.add_comm 1 k, smoothFrom_cons, decrWorm_append, decrWorm_ramp_succ (p + 1) k]
    simp only [decrWorm_cons, Nat.add_sub_cancel]
    rw [decrWorm_smoothFrom_succ k hzf.2, smoothFrom_cons]

theorem smoothFrom_starts_one_of_pos (k : Nat) (xs : Worm) :
    ∃ tail : Worm, smoothFrom 0 ((k + 1) :: xs) = 1 :: tail := by
  cases k with
  | zero =>
    exact ⟨smoothFrom 1 xs, by simp [smoothFrom_cons, ramp_of_le]⟩
  | succ m =>
    rw [smoothFrom_cons, ramp_cons (by omega : 1 < m + 2), List.cons_append]
    exact ⟨ramp 2 (m + 2) ++ ((m + 2) :: smoothFrom (m + 2) xs), rfl⟩

theorem o_smoothFrom_zero_aux : (h : Nat) → ∀ (X : Worm), maxLetter X ≤ h →
    o (smoothFrom 0 X) = o X := by
  intro h
  induction h with
  | zero =>
    intro X hm
    have hall : isAllZero X = true := isAllZero_of_maxLetter_zero X (by omega)
    have hrep : X = List.replicate X.length 0 := (isAllZero_iff_replicate X).mp hall
    have hs : smoothFrom 0 X = X := by
      rw [hrep]
      exact smoothFrom_of_isSmoothFrom 0 (isSmoothFrom_replicate_zero 0 _)
    rw [hs]
  | succ h ih =>
    intro X hm
    suffices hlen : ∀ (len : Nat) (U : Worm), U.length ≤ len → maxLetter U ≤ h + 1 →
        o (smoothFrom 0 U) = o U from
      hlen X.length X (Nat.le_refl _) hm
    intro len
    induction len with
    | zero =>
      intro U hlen0 _
      have hnil : U = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; rfl
    | succ len ihlen =>
      intro U hlenU hmU
      rcases zero_decomp U with hzf | ⟨P, D, hD_zf, rfl⟩
      · cases U with
        | nil => rfl
        | cons b bs =>
          have hne_sm : smoothFrom 0 (b :: bs) ≠ [] :=
            smoothFrom_ne_nil 0 (cons_ne_nil_worm b bs)
          have hzf_sm : isZeroFree (smoothFrom 0 (b :: bs)) = true :=
            isZeroFree_smoothFrom 0 hzf
          rw [(o_and_ord_of_isZeroFree hne_sm hzf_sm).1,
              (o_and_ord_of_isZeroFree (cons_ne_nil_worm b bs) hzf).1]
          congr 1
          unfold theta
          have hb_ne : b ≠ 0 := mem_ne_zero_of_isZeroFree hzf b (.head bs)
          have hdec_m : maxLetter (decrWorm (b :: bs)) ≤ h := by
            have := maxLetter_decrWorm_lt (cons_ne_nil_worm b bs) hzf; omega
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ b)
          rw [Nat.add_comm 1 k] at hdec_m ⊢
          cases k with
          | zero =>
            have hdec_eq : decrWorm (smoothFrom 0 (1 :: bs)) = smoothFrom 0 (decrWorm (1 :: bs)) := by
              have hzf_bs : isZeroFree bs = true := by
                simp only [isZeroFree, Bool.and_eq_true] at hzf; exact hzf.2
              rw [smoothFrom_of_le (Nat.le_refl 1), decrWorm_cons,
                  decrWorm_smoothFrom_succ 0 hzf_bs, decrWorm_cons, smoothFrom_zero_cons]
            rw [hdec_eq]
            exact ih (decrWorm (1 :: bs)) hdec_m
          | succ m =>
            have hzf_bs : isZeroFree bs = true := by
              simp only [isZeroFree, Bool.and_eq_true] at hzf; exact hzf.2
            have hdec_eq : decrWorm (smoothFrom 0 ((m + 2) :: bs)) =
                           0 :: smoothFrom 0 ((m + 1) :: decrWorm bs) := by
              rw [smoothFrom_cons, ramp_cons (by omega : 1 < m + 2), List.cons_append,
                  decrWorm_cons, decrWorm_append, decrWorm_ramp_succ 1 (m + 1),
                  decrWorm_cons, decrWorm_smoothFrom_succ (m + 1) hzf_bs, smoothFrom_cons]
              rfl
            obtain ⟨tail, hstarts⟩ := smoothFrom_starts_one_of_pos m (decrWorm bs)
            have ho_zero_drop : o (0 :: smoothFrom 0 ((m + 1) :: decrWorm bs)) =
                                o (smoothFrom 0 ((m + 1) :: decrWorm bs)) := by
              rw [hstarts]
              exact (o_eq_ord_of_cons_pos 0 tail).symm
            rw [hdec_eq, ho_zero_drop]
            exact ih (decrWorm ((m + 2) :: bs)) hdec_m
      · have hlenP : P.length ≤ len := by
          simp only [List.length_append, List.length_singleton] at hlenU; omega
        have hmP : maxLetter P ≤ h + 1 :=
          Nat.le_trans (maxLetter_le_append_left P ([0] ++ D)) (by simpa [List.append_assoc] using hmU)
        have hmD : maxLetter D ≤ h + 1 :=
          Nat.le_trans (maxLetter_le_append_right (P ++ [0]) D) hmU
        rw [smoothFrom_append_zero, o_append_zero, o_append_zero, ihlen P hlenP hmP]
        congr 1
        cases D with
        | nil => rfl
        | cons d ds =>
          have hne_sm : smoothFrom 0 (d :: ds) ≠ [] :=
            smoothFrom_ne_nil 0 (cons_ne_nil_worm d ds)
          have hzf_sm : isZeroFree (smoothFrom 0 (d :: ds)) = true :=
            isZeroFree_smoothFrom 0 hD_zf
          have hlenD : (d :: ds).length ≤ len := by
            simp only [List.length_append, List.length_cons] at hlenU ⊢
            omega
          rw [(o_and_ord_of_isZeroFree hne_sm hzf_sm).2.1,
              ← (o_and_ord_of_isZeroFree hne_sm hzf_sm).1,
              (o_and_ord_of_isZeroFree (cons_ne_nil_worm d ds) hD_zf).2.1,
              ← (o_and_ord_of_isZeroFree (cons_ne_nil_worm d ds) hD_zf).1]
          exact ihlen (d :: ds) hlenD hmD

/-- Smoothing from `0` preserves worm ordinal rank `< ε₀` identically. -/
@[simp] theorem o_smoothFrom_zero (X : Worm) : o (smoothFrom 0 X) = o X :=
  o_smoothFrom_zero_aux (maxLetter X) X (Nat.le_refl _)

theorem InSF.canonWorm_eq {W : Worm} :
    InSF W ↔ smoothFrom 0 (canonWorm (o W)) = W := by
  constructor
  · rintro ⟨X, hnf, rfl⟩
    rw [o_smoothFrom_zero, ← eq_canonWorm_of_isNF hnf]
  · intro h
    exact ⟨canonWorm (o W), isNF_canonWorm (o W), h⟩

/-! ## 4. NF No-Double-Strict-Rise Lemma and Lexical Equivalence on `SF` -/

private theorem not_double_rise_zf_step
    {h : Nat}
    (ih : ∀ (P Rest : Worm) (a u1 : Nat),
      maxLetter (P ++ [a, u1] ++ Rest) ≤ h →
      isNF (P ++ [a, u1] ++ Rest) = true →
      ¬ (prevHeight P < a ∧ a < u1))
    (P E : Worm) (a u1 : Nat)
    (hE_zf : isZeroFree E = true)
    (hm : maxLetter (P ++ [a, u1] ++ E) ≤ h + 1)
    (hnf : isNF (P ++ [a, u1] ++ E) = true) :
    ¬ (prevHeight P < a ∧ a < u1) := by
  rintro ⟨hpa, hau1⟩
  rcases Nat.eq_or_lt_of_le (Nat.zero_le (prevHeight P)) with hp0 | hp_pos
  · -- `prevHeight P = 0`: either `P = []` or `P = P0 ++ [0]`.
    have hB_zf : isZeroFree (a :: u1 :: E) = true := by
      simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne]
      exact ⟨by omega, by omega, hE_zf⟩
    have hB_in : a :: u1 :: E ∈ blocks (P ++ [a, u1] ++ E) := by
      cases P with
      | nil =>
        change a :: u1 :: E ∈ blocks (a :: u1 :: E)
        rw [blocks_of_isZeroFree hB_zf]
        exact .head []
      | cons x xs =>
        have hlast0 : lastVal (x :: xs) = 0 := by
          rw [prevHeight_of_ne_nil (cons_ne_nil_worm x xs)] at hp0
          exact hp0.symm
        obtain ⟨P0, hPeq, _⟩ := snoc_decomp (x :: xs) (cons_ne_nil_worm x xs)
        rw [hlast0] at hPeq
        have heq : (x :: xs) ++ [a, u1] ++ E = P0 ++ [0] ++ (a :: u1 :: E) := by
          rw [hPeq]; simp [List.append_assoc]
        rw [heq, blocks_append_zero, blocks_of_isZeroFree hB_zf]
        exact List.mem_append_right _ (.head [])
    have hdec_nf : isNF (decrWorm (a :: u1 :: E)) = true :=
      ((isNF_iff_BlockChainNF _).mp hnf).1 _ hB_in (cons_ne_nil_worm a _)
    have hdec_m : maxLetter (decrWorm (a :: u1 :: E)) ≤ h := by
      have hlt1 := maxLetter_decrWorm_lt (cons_ne_nil_worm a _) hB_zf
      have hle2 := blocks_maxLetter_le _ hB_in
      omega
    rcases (by omega : a = 1 ∨ 2 ≤ a) with rfl | ha2
    · simp only [decrWorm_cons, Nat.sub_self] at hdec_nf
      rw [isNF_eq] at hdec_nf
      have hnall : isAllZero (0 :: (u1 - 1) :: decrWorm E) = false := by
        simp only [isAllZero, beq_self_eq_true, Bool.true_and, Bool.and_eq_false_imp, beq_iff_eq]
        intro h0; omega
      rw [if_neg (by rw [hnall]; decide)] at hdec_nf
      cases hdec_nf
    · exact ih [] (decrWorm E) (a - 1) (u1 - 1)
        (by simpa using hdec_m) (by simpa using hdec_nf) ⟨by simp; omega, by omega⟩
  · -- `1 ≤ prevHeight P`: `P = P_init ++ [p]`.
    have hP_ne : P ≠ [] := by
      intro hc; subst hc; simp at hp_pos
    let p := lastVal P
    have hp_eq : prevHeight P = p := prevHeight_of_ne_nil hP_ne
    rw [hp_eq] at hp_pos hpa
    obtain ⟨P_init, hPeq, _⟩ := snoc_decomp P hP_ne
    change P = P_init ++ [p] at hPeq
    have hp_ne : p ≠ 0 := by omega
    have ha_ne : a ≠ 0 := by omega
    have hu1_ne : u1 ≠ 0 := by omega
    rcases zero_decomp P_init with hD_zf | ⟨P0, D, hD_zf, rfl⟩
    · let B := (P_init ++ [p, a, u1]) ++ E
      have hB_eq : P ++ [a, u1] ++ E = B := by
        rw [hPeq]; unfold B; simp [List.append_assoc]
      have hB_zf : isZeroFree B = true := by
        unfold B
        rw [isZeroFree_append, isZeroFree_append, hD_zf, hE_zf]
        simp [isZeroFree, hp_ne, ha_ne, hu1_ne]
      have hB_ne : B ≠ [] := by unfold B; intro hc; simp at hc
      have hdec_nf : isNF (decrWorm B) = true := by
        rw [hB_eq] at hnf
        exact ((isNF_iff_BlockChainNF B).mp hnf).1 B
          (by rw [blocks_of_isZeroFree hB_zf]; exact .head []) hB_ne
      have hdec_m : maxLetter (decrWorm B) ≤ h := by
        have := maxLetter_decrWorm_lt hB_ne hB_zf
        rw [hB_eq] at hm
        omega
      have hdec_split : decrWorm B = (decrWorm P_init ++ [p - 1]) ++ [a - 1, u1 - 1] ++ decrWorm E := by
        unfold B; rw [decrWorm_append, decrWorm_append]; simp [List.append_assoc]
      rw [hdec_split] at hdec_nf hdec_m
      exact ih (decrWorm P_init ++ [p - 1]) (decrWorm E) (a - 1) (u1 - 1)
        hdec_m hdec_nf ⟨by rw [prevHeight_snoc]; omega, by omega⟩
    · let B := (D ++ [p, a, u1]) ++ E
      have hW_eq : P ++ [a, u1] ++ E = P0 ++ [0] ++ B := by
        rw [hPeq]; unfold B; simp [List.append_assoc]
      have hB_zf : isZeroFree B = true := by
        unfold B
        rw [isZeroFree_append, isZeroFree_append, hD_zf, hE_zf]
        simp [isZeroFree, hp_ne, ha_ne, hu1_ne]
      have hB_ne : B ≠ [] := by unfold B; intro hc; simp at hc
      have hB_in : B ∈ blocks (P ++ [a, u1] ++ E) := by
        rw [hW_eq, blocks_append_zero, blocks_of_isZeroFree hB_zf]
        exact List.mem_append_right _ (.head [])
      have hdec_nf : isNF (decrWorm B) = true :=
        ((isNF_iff_BlockChainNF _).mp hnf).1 B hB_in hB_ne
      have hdec_m : maxLetter (decrWorm B) ≤ h := by
        have hlt1 := maxLetter_decrWorm_lt hB_ne hB_zf
        have hle2 := blocks_maxLetter_le _ hB_in; omega
      have hdec_split : decrWorm B = (decrWorm D ++ [p - 1]) ++ [a - 1, u1 - 1] ++ decrWorm E := by
        unfold B; rw [decrWorm_append, decrWorm_append]; simp [List.append_assoc]
      rw [hdec_split] at hdec_nf hdec_m
      exact ih (decrWorm D ++ [p - 1]) (decrWorm E) (a - 1) (u1 - 1)
        hdec_m hdec_nf ⟨by rw [prevHeight_snoc]; omega, by omega⟩

theorem not_double_rise_of_isNF_aux : (h : Nat) → ∀ (P Rest : Worm) (a u1 : Nat),
    maxLetter (P ++ [a, u1] ++ Rest) ≤ h →
    isNF (P ++ [a, u1] ++ Rest) = true →
    ¬ (prevHeight P < a ∧ a < u1) := by
  intro h
  induction h with
  | zero =>
    intro P Rest a u1 hm _ ⟨_, hau1⟩
    have hmem : u1 ∈ P ++ [a, u1] ++ Rest := by simp
    have := mem_le_maxLetter hmem
    omega
  | succ h ih =>
    intro P Rest a u1 hm hnf
    rcases first_zero_decomp Rest with hE_zf | ⟨E, R', hE_zf, rfl⟩
    · exact not_double_rise_zf_step ih P Rest a u1 hE_zf hm hnf
    · have hsplit : P ++ [a, u1] ++ (E ++ [0] ++ R') = (P ++ [a, u1] ++ E) ++ ([0] ++ R') := by
        simp [List.append_assoc]
      rw [hsplit] at hnf hm
      exact not_double_rise_zf_step ih P E a u1 hE_zf
        (Nat.le_trans (maxLetter_le_append_left _ _) hm) (isNF_prefix _ hnf)

/-- No normal-form worm ever contains two consecutive strict increases `prevHeight P < a < u1`. -/
theorem not_double_rise_of_isNF {P Rest : Worm} {a u1 : Nat}
    (hnf : isNF (P ++ [a, u1] ++ Rest) = true) :
    ¬ (prevHeight P < a ∧ a < u1) :=
  not_double_rise_of_isNF_aux (maxLetter (P ++ [a, u1] ++ Rest)) P Rest a u1 (Nat.le_refl _) hnf

theorem smoothFrom_first_letter (p b : Nat) (V' : Worm) :
    ∃ v0 : Nat, ∃ tailV : Worm,
      smoothFrom p (b :: V') = v0 :: tailV ∧
      ((b ≤ p + 1 ∧ v0 = b) ∨ (p + 1 < b ∧ v0 = p + 1)) := by
  by_cases h : b ≤ p + 1
  · exact ⟨b, smoothFrom b V', smoothFrom_of_le h V', .inl ⟨h, rfl⟩⟩
  · rw [smoothFrom_cons, ramp_cons (by omega : p + 1 < b), List.cons_append]
    exact ⟨p + 1, ramp (p + 2) b ++ (b :: smoothFrom b V'), rfl, .inr ⟨by omega, rfl⟩⟩

/-- Smoothing preserves strict lexical order whenever the smaller worm is in normal form. -/
theorem wormLtLex_smoothFrom_of_isNF {U V : Worm}
    (hU : isNF U = true) (hlt : wormLtLex U V = true) :
    wormLtLex (smoothFrom 0 U) (smoothFrom 0 V) = true := by
  rcases wormLtLex_decomp.mp hlt with ⟨R, hRne, rfl⟩ | ⟨W, U', V', a, b, hab, rfl, rfl⟩
  · rw [smoothFrom_append]
    apply wormLtLex_decomp.mpr
    exact .inl ⟨_, smoothFrom_ne_nil _ hRne, rfl⟩
  · let p := prevHeight W
    have heqU : W ++ [a] ++ U' = W ++ (a :: U') := by simp [List.append_assoc]
    have heqV : W ++ [b] ++ V' = W ++ (b :: V') := by simp [List.append_assoc]
    rw [heqU, smoothFrom_append 0 W (a :: U'), heqV, smoothFrom_append 0 W (b :: V'),
        wormLtLex_append_left]
    change wormLtLex (smoothFrom p (a :: U')) (smoothFrom p (b :: V')) = true
    rcases Nat.lt_or_ge a (p + 1) with ha_lt | ha_ge
    · rw [smoothFrom_of_le (Nat.le_of_lt ha_lt)]
      obtain ⟨v0, tailV, hV_cons, hv0_cases⟩ := smoothFrom_first_letter p b V'
      rw [hV_cons]
      have hav0 : a < v0 := by
        rcases hv0_cases with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
      dsimp only [wormLtLex]
      rw [if_pos hav0]
    · have hU_split : smoothFrom p (a :: U') = (ramp (p + 1) a ++ [a]) ++ smoothFrom a U' := by
        simp [smoothFrom_cons, List.append_assoc]
      have hV_ramp : ramp (p + 1) b = (ramp (p + 1) a ++ [a]) ++ ramp (a + 1) b := by
        rw [ramp_split (mid := a + 1) (by omega) (by omega),
            ramp_snoc (by omega : p + 1 < a + 1)]
        rfl
      have hV_split : smoothFrom p (b :: V') =
                      (ramp (p + 1) a ++ [a]) ++ (ramp (a + 1) b ++ (b :: smoothFrom b V')) := by
        rw [smoothFrom_cons, hV_ramp, List.append_assoc]
      rw [hU_split, hV_split, wormLtLex_append_left]
      have hV_a1 : ∃ tailV : Worm, ramp (a + 1) b ++ (b :: smoothFrom b V') = (a + 1) :: tailV := by
        rcases (by omega : b = a + 1 ∨ a + 1 < b) with rfl | hgt
        · rw [ramp_of_le (Nat.le_refl _), List.nil_append]
          exact ⟨smoothFrom (a + 1) V', rfl⟩
        · rw [ramp_cons hgt, List.cons_append]
          exact ⟨ramp (a + 2) b ++ (b :: smoothFrom b V'), rfl⟩
      obtain ⟨tailV, hV_head⟩ := hV_a1
      rw [hV_head]
      cases U' with
      | nil => rfl
      | cons u1 U'' =>
        have hnf_u : isNF (W ++ [a, u1] ++ U'') = true := by
          simpa [List.append_assoc] using hU
        have hnot_rise := not_double_rise_of_isNF hnf_u
        have hu1_le_a : u1 ≤ a := by
          change ¬ (p < a ∧ a < u1) at hnot_rise
          omega
        rw [smoothFrom_of_le (by omega : u1 ≤ a + 1)]
        dsimp only [wormLtLex]
        rw [if_pos (by omega : u1 < a + 1)]

/-- On smoothed normal-form worms, raw lexical order coincides with ordinal rank order. -/
theorem wormLtLex_smoothFrom_iff_o_lt {U V : Worm}
    (hU : isNF U = true) (hV : isNF V = true) :
    wormLtLex (smoothFrom 0 U) (smoothFrom 0 V) = true ↔ o U < o V := by
  constructor
  · intro hlex
    rcases lt_trichotomy (o U) (o V) with hlt | heq | hgt
    · exact hlt
    · have hUV : U = V := by
        rw [eq_canonWorm_of_isNF hU, eq_canonWorm_of_isNF hV, heq]
      subst hUV
      rw [wormLtLex_irrefl] at hlex
      cases hlex
    · have hVU_lex : wormLtLex V U = true := (wormLtLex_iff_o_lt hV hU).mpr hgt
      have hsm_VU := wormLtLex_smoothFrom_of_isNF hV hVU_lex
      rw [wormLtLex_asymm hlex] at hsm_VU
      cases hsm_VU
  · intro holt
    exact wormLtLex_smoothFrom_of_isNF hU ((wormLtLex_iff_o_lt hU hV).mpr holt)

theorem smoothFrom_inj_of_isNF {U V : Worm}
    (hU : isNF U = true) (hV : isNF V = true)
    (heq : smoothFrom 0 U = smoothFrom 0 V) : U = V := by
  rcases lt_trichotomy (o U) (o V) with hlt | ho_eq | hgt
  · have hlex := (wormLtLex_smoothFrom_iff_o_lt hU hV).mpr hlt
    rw [heq, wormLtLex_irrefl] at hlex
    cases hlex
  · rw [eq_canonWorm_of_isNF hU, eq_canonWorm_of_isNF hV, ho_eq]
  · have hlex := (wormLtLex_smoothFrom_iff_o_lt hV hU).mpr hgt
    rw [heq, wormLtLex_irrefl] at hlex
    cases hlex

theorem wormLeLex_smoothFrom_iff_o_le {U V : Worm}
    (hU : isNF U = true) (hV : isNF V = true) :
    wormLeLex (smoothFrom 0 U) (smoothFrom 0 V) = true ↔ o U ≤ o V := by
  unfold wormLeLex
  rw [Bool.or_eq_true, decide_eq_true_eq, wormLtLex_smoothFrom_iff_o_lt hU hV]
  constructor
  · rintro (heq | hlt)
    · have hUV := smoothFrom_inj_of_isNF hU hV heq
      subst hUV
      exact le_refl _
    · exact le_of_lt hlt
  · intro hle
    rcases lt_or_eq_of_le hle with hlt | ho_eq
    · exact .inr hlt
    · left
      rw [eq_canonWorm_of_isNF hU, eq_canonWorm_of_isNF hV, ho_eq]

theorem wormLtLex_inSF_iff_o_lt {U V : Worm} (hU : InSF U) (hV : InSF V) :
    wormLtLex U V = true ↔ o U < o V := by
  obtain ⟨XU, hXU, rfl⟩ := hU
  obtain ⟨XV, hXV, rfl⟩ := hV
  rw [o_smoothFrom_zero, o_smoothFrom_zero]
  exact wormLtLex_smoothFrom_iff_o_lt hXU hXV

theorem wormLeLex_inSF_iff_o_le {U V : Worm} (hU : InSF U) (hV : InSF V) :
    wormLeLex U V = true ↔ o U ≤ o V := by
  obtain ⟨XU, hXU, rfl⟩ := hU
  obtain ⟨XV, hXV, rfl⟩ := hV
  rw [o_smoothFrom_zero, o_smoothFrom_zero]
  exact wormLeLex_smoothFrom_iff_o_le hXU hXV

end BeeperPA.Stair26

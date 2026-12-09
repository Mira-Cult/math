/-!
# Parametric Beklemishev–Kapila Worm Process & Candidate Enumeration

Formalizes §§2.1 & 3 of Kapila (`hexagon:2611.00281v1`), generalized by
`(base stride restartAdd : Nat)` so that:
- `base = 1, stride = 2, restartAdd = 1` recovers `M_51` (`C_{2z + 1}(Y)`),
- `base = 1, stride = 1, restartAdd = 2` recovers `M_50, M_48` (`C_{z + 1}(Y)`),
- `base = 1, stride = 1, restartAdd = 1` recovers `M_44 .. M_38` (`C_{z + 1}(Y)`),
- `base = 2, stride = 1, restartAdd = 3` recovers `M_37, M_35` (`C_{z + 2}(Y)`).
-/

set_option autoImplicit false

namespace BeeperPA.Worm

/-- A worm is a finite sequence of natural numbers. -/
abbrev Worm := List Nat

/-! ## 1. Worm Norms `ν_j`, `wormSize`, `maxLetter`, `decrWorm`, `incrWorm` -/

/-- Level-`j` worm norm `ν_j(X) = ∑_i (x_i + 1 + j)` (§6.2, eq. 6.1). -/
def wormNu (j : Nat) : Worm → Nat
  | [] => 0
  | x :: xs => (x + 1 + j) + wormNu j xs

/-- Worm size `wormSize X = ν_0(X) = ∑_i (x_i + 1)` (§3). -/
def wormSize (X : Worm) : Nat := wormNu 0 X

@[simp] theorem wormNu_nil (j : Nat) : wormNu j [] = 0 := rfl

@[simp] theorem wormNu_cons (j x : Nat) (xs : Worm) :
    wormNu j (x :: xs) = (x + 1 + j) + wormNu j xs := rfl

theorem wormNu_append (j : Nat) : (X Y : Worm) →
    wormNu j (X ++ Y) = wormNu j X + wormNu j Y
  | [], _ => by simp
  | x :: xs, Y => by
    simp only [List.cons_append, wormNu_cons, wormNu_append j xs Y]
    omega

theorem wormNu_replicate_zero (j : Nat) : (m : Nat) →
    wormNu j (List.replicate m 0) = m * (1 + j)
  | 0 => by simp
  | m + 1 => by
    simp only [List.replicate_succ, wormNu_cons, wormNu_replicate_zero j m, Nat.succ_mul]
    omega

@[simp] theorem wormSize_nil : wormSize [] = 0 := rfl

@[simp] theorem wormSize_cons (x : Nat) (xs : Worm) :
    wormSize (x :: xs) = (x + 1) + wormSize xs := by
  change (x + 1 + 0) + wormNu 0 xs = (x + 1) + wormNu 0 xs
  omega

@[simp] theorem wormSize_singleton (x : Nat) : wormSize [x] = x + 1 := by
  simp [wormSize_cons]

theorem wormSize_append (X Y : Worm) : wormSize (X ++ Y) = wormSize X + wormSize Y :=
  wormNu_append 0 X Y

@[simp] theorem wormSize_replicate_zero (m : Nat) :
    wormSize (List.replicate m 0) = m := by
  unfold wormSize
  rw [wormNu_replicate_zero]
  omega

theorem length_le_wormSize : (X : Worm) → X.length ≤ wormSize X
  | [] => Nat.le_refl 0
  | x :: xs => by
    have ih := length_le_wormSize xs
    simp only [List.length_cons, wormSize_cons]
    omega

theorem wormSize_eq_zero_iff : (X : Worm) → (wormSize X = 0 ↔ X = [])
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | x :: xs => by
    simp only [wormSize_cons]
    constructor
    · intro h; omega
    · intro h; nomatch h

def isAllZero : Worm → Bool
  | [] => true
  | x :: xs => (x == 0) && isAllZero xs

def isZeroFree : Worm → Bool
  | [] => true
  | x :: xs => (x != 0) && isZeroFree xs

def maxLetter : Worm → Nat
  | [] => 0
  | x :: xs => Nat.max x (maxLetter xs)

def decrWorm (X : Worm) : Worm := X.map (· - 1)
def incrWorm (X : Worm) : Worm := X.map (· + 1)

@[simp] theorem decrWorm_nil : decrWorm [] = [] := rfl
@[simp] theorem decrWorm_cons (x : Nat) (xs : Worm) :
    decrWorm (x :: xs) = (x - 1) :: decrWorm xs := rfl

@[simp] theorem incrWorm_nil : incrWorm [] = [] := rfl
@[simp] theorem incrWorm_cons (x : Nat) (xs : Worm) :
    incrWorm (x :: xs) = (x + 1) :: incrWorm xs := rfl

theorem decrWorm_append (X Y : Worm) : decrWorm (X ++ Y) = decrWorm X ++ decrWorm Y := by
  simp [decrWorm]

theorem incrWorm_append (X Y : Worm) : incrWorm (X ++ Y) = incrWorm X ++ incrWorm Y := by
  simp [incrWorm]

@[simp] theorem decrWorm_length (X : Worm) : (decrWorm X).length = X.length := by
  simp [decrWorm]

@[simp] theorem incrWorm_length (X : Worm) : (incrWorm X).length = X.length := by
  simp [incrWorm]

@[simp] theorem decrWorm_incrWorm : (X : Worm) → decrWorm (incrWorm X) = X
  | [] => rfl
  | x :: xs => by simp [decrWorm_incrWorm xs]

theorem incrWorm_decrWorm : (X : Worm) → isZeroFree X = true → incrWorm (decrWorm X) = X
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at h
    have hx : x - 1 + 1 = x := by omega
    simp [hx, incrWorm_decrWorm xs h.2]

theorem isZeroFree_incrWorm : (X : Worm) → isZeroFree (incrWorm X) = true
  | [] => rfl
  | x :: xs => by simp [isZeroFree, isZeroFree_incrWorm xs]

theorem isZeroFree_append : (X Y : Worm) →
    isZeroFree (X ++ Y) = (isZeroFree X && isZeroFree Y)
  | [], _ => by simp [isZeroFree]
  | x :: xs, Y => by
    simp only [List.cons_append, isZeroFree, isZeroFree_append xs Y, Bool.and_assoc]

/-- Equation (6.1): for zero-free `X`, `ν_j(X) = ν_{j+1}(X - 1)`. -/
theorem wormNu_decrWorm (j : Nat) : (X : Worm) → isZeroFree X = true →
    wormNu j X = wormNu (j + 1) (decrWorm X)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at h
    simp only [decrWorm_cons, wormNu_cons, ← wormNu_decrWorm j xs h.2]
    omega

theorem wormNu_incrWorm (j : Nat) : (X : Worm) →
    wormNu j (incrWorm X) = wormNu (j + 1) X
  | [] => rfl
  | x :: xs => by
    simp only [incrWorm_cons, wormNu_cons, wormNu_incrWorm j xs]
    omega

theorem mem_le_maxLetter {x : Nat} : {X : Worm} → x ∈ X → x ≤ maxLetter X
  | y :: ys, h => by
    simp only [maxLetter, Nat.max_def]
    rcases List.mem_cons.mp h with rfl | hmem
    · split <;> omega
    · have ih := mem_le_maxLetter hmem
      split <;> omega

theorem maxLetter_lt_of_bound : (X : Worm) → {m : Nat} → 0 < m →
    (∀ x ∈ X, x < m) → maxLetter X < m
  | [], _, hm, _ => hm
  | x :: xs, m, hm, h => by
    have hx : x < m := h x (.head xs)
    have hxs : maxLetter xs < m :=
      maxLetter_lt_of_bound xs hm (fun y hy => h y (.tail x hy))
    exact Nat.max_lt.mpr ⟨hx, hxs⟩

theorem mem_ne_zero_of_isZeroFree : {W : Worm} → isZeroFree W = true → ∀ x ∈ W, x ≠ 0
  | [], _, _, hx => nomatch hx
  | w :: ws, hzf, x, hx => by
    simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at hzf
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hzf.1
    · exact mem_ne_zero_of_isZeroFree hzf.2 x hmem

theorem maxLetter_decrWorm_lt {A : Worm} (hne : A ≠ []) (hzf : isZeroFree A = true) :
    maxLetter (decrWorm A) < maxLetter A := by
  cases A with
  | nil => exact absurd rfl hne
  | cons a as =>
    have ha_ne : a ≠ 0 := mem_ne_zero_of_isZeroFree hzf a (.head as)
    have hm_pos : 0 < maxLetter (a :: as) := by
      have ha : a ≤ maxLetter (a :: as) := mem_le_maxLetter (.head as)
      omega
    apply maxLetter_lt_of_bound (decrWorm (a :: as)) hm_pos
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx_mem, rfl⟩
    have hx_le : x ≤ maxLetter (a :: as) := mem_le_maxLetter hx_mem
    have hx_ne : x ≠ 0 := mem_ne_zero_of_isZeroFree hzf x hx_mem
    omega

/-! ## 2. Last Element, Stripped Worms, and Trailing-Zero Decomposition -/

def lastVal : Worm → Nat
  | [] => 0
  | [x] => x
  | _ :: y :: ys => lastVal (y :: ys)

@[simp] theorem lastVal_singleton (x : Nat) : lastVal [x] = x := rfl

theorem lastVal_append_nonempty : (X Y : Worm) → Y ≠ [] → lastVal (X ++ Y) = lastVal Y
  | [], _, _ => rfl
  | x :: xs, Y, hY => by
    have hne : xs ++ Y ≠ [] := fun h => hY (List.append_eq_nil_iff.mp h).2
    simp only [List.cons_append]
    cases hxy : xs ++ Y with
    | nil => exact absurd hxy hne
    | cons z zs =>
      change lastVal (z :: zs) = lastVal Y
      rw [← hxy]
      exact lastVal_append_nonempty xs Y hY

/-- A worm is stripped if it is nonempty and its last letter is `≥ 1` (§2.1). -/
def isStripped (Y : Worm) : Bool :=
  !Y.isEmpty && (lastVal Y != 0)

theorem isStripped_iff {Y : Worm} :
    isStripped Y = true ↔ Y ≠ [] ∧ 1 ≤ lastVal Y := by
  unfold isStripped
  cases Y with
  | nil => simp
  | cons x xs =>
    simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, bne_iff_ne]
    constructor
    · intro h; exact ⟨(fun hc => nomatch hc), by omega⟩
    · intro ⟨_, h⟩; omega

/-- Decompose `X` into `(strippedPart, trailingZeroCount)`. -/
def splitTrailingZeros : Worm → Worm × Nat
  | [] => ([], 0)
  | x :: xs =>
    let res := splitTrailingZeros xs
    if res.1.isEmpty && (x == 0) then ([], res.2 + 1)
    else (x :: res.1, res.2)

theorem splitTrailingZeros_spec : (X : Worm) →
    let (Y, z) := splitTrailingZeros X
    X = Y ++ List.replicate z 0 ∧
    ((Y = [] ∧ isAllZero X = true ∧ z = X.length) ∨
     (isStripped Y = true ∧ isAllZero X = false))
  | [] => ⟨rfl, .inl ⟨rfl, rfl, rfl⟩⟩
  | x :: xs => by
    have ih := splitTrailingZeros_spec xs
    rw [splitTrailingZeros.eq_2]
    rcases hsp : splitTrailingZeros xs with ⟨Y, z⟩
    rw [hsp] at ih
    rcases ih with ⟨hx_eq, ⟨rfl, hall, hz_len⟩ | ⟨hstrip, hnall⟩⟩
    · by_cases hx0 : x = 0
      · subst hx0
        have hcond : (([] : Worm).isEmpty && (0 == 0)) = true := rfl
        rw [if_pos hcond]
        refine ⟨?_, .inl ⟨rfl, ?_, ?_⟩⟩
        · simp [List.replicate_succ]; exact hx_eq
        · simp [isAllZero, hall]
        · simp [hz_len]
      · have hbeq : (x == 0) = false := beq_false_of_ne hx0
        have hcond : ¬ ((([] : Worm).isEmpty && (x == 0)) = true) := by simp [hbeq]
        rw [if_neg hcond]
        refine ⟨by simp [hx_eq], .inr ⟨?_, ?_⟩⟩
        · rw [isStripped_iff]; exact ⟨(fun h => nomatch h), by simp; omega⟩
        · simp [isAllZero, hbeq]
    · obtain ⟨hYne, hYlast⟩ := isStripped_iff.mp hstrip
      have hemp : Y.isEmpty = false := by cases Y with | nil => exact absurd rfl hYne | cons _ _ => rfl
      have hcond : ¬ ((Y.isEmpty && (x == 0)) = true) := by simp [hemp]
      rw [if_neg hcond]
      refine ⟨by simp [hx_eq], .inr ⟨?_, ?_⟩⟩
      · rw [isStripped_iff]
        refine ⟨(fun h => nomatch h), ?_⟩
        have hcons : x :: Y = [x] ++ Y := rfl
        rw [hcons, lastVal_append_nonempty [x] Y hYne]
        exact hYlast
      · simp [isAllZero, hnall]

theorem isAllZero_iff_replicate : (X : Worm) →
    (isAllZero X = true ↔ X = List.replicate X.length 0)
  | [] => ⟨fun _ => rfl, fun _ => rfl⟩
  | x :: xs => by
    simp only [isAllZero, Bool.and_eq_true, beq_iff_eq, List.length_cons, List.replicate_succ]
    constructor
    · rintro ⟨rfl, h⟩
      exact congrArg (0 :: ·) ((isAllZero_iff_replicate xs).mp h)
    · intro h; injection h with hx hxs
      exact ⟨hx, (isAllZero_iff_replicate xs).mpr hxs⟩

theorem splitTrailingZeros_allZero (ζ : Nat) :
    splitTrailingZeros (List.replicate ζ 0) = ([], ζ) := by
  induction ζ with
  | zero => rfl
  | succ ζ ih => simp [List.replicate_succ, splitTrailingZeros, ih]

theorem splitTrailingZeros_stripped {Y : Worm} (hY : isStripped Y = true) (z : Nat) :
    splitTrailingZeros (Y ++ List.replicate z 0) = (Y, z) := by
  induction Y with
  | nil => simp [isStripped] at hY
  | cons y ys ih =>
    cases ys with
    | nil =>
      obtain ⟨_, hy1⟩ := isStripped_iff.mp hY
      simp only [lastVal_singleton] at hy1
      have hy0 : (y == 0) = false := beq_false_of_ne (by omega)
      simp [splitTrailingZeros, splitTrailingZeros_allZero, hy0]
    | cons y2 ys2 =>
      have hstrip_tail : isStripped (y2 :: ys2) = true := by
        obtain ⟨_, hlast⟩ := isStripped_iff.mp hY
        rw [isStripped_iff]
        exact ⟨(fun h => nomatch h), hlast⟩
      have iht : splitTrailingZeros ((y2 :: ys2) ++ List.replicate z 0) = (y2 :: ys2, z) :=
        ih hstrip_tail
      rw [List.cons_append, splitTrailingZeros.eq_2, iht]
      rfl

/-! ## 3. `r(Y)`, `wormPred` (`Y⁻`), `B(Y)`, `truncStream`, `cand Y n`, and Lemmas 3.1–3.4 -/

/-- Lower the last letter of a worm by `1` (`Y⁻` in §2.1). -/
def wormPred : Worm → Worm
  | [] => []
  | [c] => [c - 1]
  | x :: y :: ys => x :: wormPred (y :: ys)

@[simp] theorem wormPred_singleton (c : Nat) : wormPred [c] = [c - 1] := rfl

@[simp] theorem wormPred_length : (Y : Worm) → (wormPred Y).length = Y.length
  | [] => rfl
  | [_] => rfl
  | _ :: y :: ys => by simp [wormPred, wormPred_length (y :: ys)]

theorem wormPred_append_nonempty : (X Y : Worm) → Y ≠ [] →
    wormPred (X ++ Y) = X ++ wormPred Y
  | [], _, _ => rfl
  | x :: xs, Y, hY => by
    have hne : xs ++ Y ≠ [] := fun h => hY (List.append_eq_nil_iff.mp h).2
    simp only [List.cons_append]
    cases hxy : xs ++ Y with
    | nil => exact absurd hxy hne
    | cons z zs =>
      change x :: wormPred (z :: zs) = x :: (xs ++ wormPred Y)
      rw [← hxy, wormPred_append_nonempty xs Y hY]

theorem wormSize_wormPred {Y : Worm} (hY : isStripped Y = true) :
    wormSize (wormPred Y) + 1 = wormSize Y := by
  induction Y with
  | nil => simp [isStripped] at hY
  | cons y ys ih =>
    cases ys with
    | nil =>
      obtain ⟨_, hy1⟩ := isStripped_iff.mp hY
      simp only [lastVal_singleton] at hy1
      simp only [wormPred_singleton, wormSize_singleton]
      omega
    | cons y2 ys2 =>
      have hstrip_tail : isStripped (y2 :: ys2) = true := by
        obtain ⟨_, hlast⟩ := isStripped_iff.mp hY
        rw [isStripped_iff]
        exact ⟨(fun h => nomatch h), hlast⟩
      have iht := ih hstrip_tail
      change wormSize (y :: wormPred (y2 :: ys2)) + 1 = wormSize (y :: y2 :: ys2)
      simp only [wormSize_cons] at iht ⊢
      omega

/-- Scan helper for `r(Y) = max { i ∈ {0, ..., p - 1} : y_i < c }` (`y_0 := 0`). -/
def rScan (c idx best : Nat) : Worm → Nat
  | [] => best
  | y :: ys => rScan c (idx + 1) (if y < c then idx else best) ys

/-- `r(Y)` of §2.1: index `0 ≤ r(Y) < |Y|` of the last entry `< lastVal Y` (with `y_0 = 0`). -/
def r (Y : Worm) : Nat :=
  rScan (lastVal Y) 1 0 Y

theorem rScan_append (c idx best : Nat) : (U V : Worm) →
    rScan c idx best (U ++ V) = rScan c (idx + U.length) (rScan c idx best U) V
  | [], _ => by simp [rScan]
  | u :: us, V => by
    simp only [List.cons_append, List.length_cons, rScan]
    rw [rScan_append c (idx + 1) _ us V]
    have : idx + 1 + us.length = idx + (us.length + 1) := by omega
    rw [this]

theorem rScan_shift (c d : Nat) : (idx best : Nat) → (W : Worm) →
    rScan c (idx + d) (best + d) W = rScan c idx best W + d
  | _, _, [] => rfl
  | idx, best, y :: ys => by
    simp only [rScan]
    have hstep : (if y < c then idx + d else best + d) = (if y < c then idx else best) + d := by
      split <;> rfl
    have hidx : idx + d + 1 = (idx + 1) + d := by omega
    rw [hstep, hidx]
    exact rScan_shift c d (idx + 1) (if y < c then idx else best) ys

theorem rScan_lt_end (c : Nat) : (idx best : Nat) → (W : Worm) →
    W ≠ [] → best < idx → lastVal W = c →
    rScan c idx best W + 1 < idx + W.length
  | _, _, [], hne, _, _ => absurd rfl hne
  | idx, best, [y], _, hbest, hlast => by
    change y = c at hlast
    subst hlast
    simp only [rScan, Nat.lt_irrefl, ↓reduceIte, List.length_singleton]
    omega
  | idx, best, y :: z :: zs, _, hbest, hlast => by
    have hb2 : (if y < c then idx else best) < idx + 1 := by split <;> omega
    have ih := rScan_lt_end c (idx + 1) (if y < c then idx else best) (z :: zs)
      (fun h => nomatch h) hb2 hlast
    dsimp only [rScan, List.length_cons] at ih ⊢
    omega

theorem r_lt_length {Y : Worm} (hne : Y ≠ []) : r Y < Y.length := by
  have h := rScan_lt_end (lastVal Y) 1 0 Y hne (by decide) rfl
  unfold r
  omega

/-- Repeating block `B(Y) = (y_{r+1}, ..., y_{p-1}, c - 1)` of §2.1 (`|B(Y)| = p - r ≥ 1`). -/
def B (Y : Worm) : Worm :=
  (wormPred Y).drop (r Y)

theorem B_length (Y : Worm) : (B Y).length = Y.length - r Y := by
  simp [B, List.length_drop, wormPred_length]

theorem B_ne_nil {Y : Worm} (hne : Y ≠ []) : B Y ≠ [] := by
  have hr : r Y < Y.length := r_lt_length hne
  intro hnil
  have hlen : (B Y).length = 0 := by rw [hnil]; rfl
  rw [B_length Y] at hlen
  omega

theorem wormSize_B_pos {Y : Worm} (hne : Y ≠ []) : 1 ≤ wormSize (B Y) := by
  cases hb : B Y with
  | nil => exact absurd hb (B_ne_nil hne)
  | cons b bs => simp [wormSize_cons]; omega

/-- Periodic stream `(b_0, b_1, ...)` cycling over a non-empty block `L`. -/
def periodic (L : Worm) (i : Nat) : Nat :=
  L.getD (i % L.length) 0

/-- Candidate tail selector: reads off candidate `n` from stream `f` starting at `idx`. -/
def truncStream (f : Nat → Nat) (idx n : Nat) : Worm :=
  if n ≤ f idx then [n]
  else f idx :: truncStream f (idx + 1) (n - (f idx + 1))
termination_by n

/-- Candidate `n` of a stripped worm `Y` (`C_n(Y)` in §2.1 & §3). -/
def cand (Y : Worm) (n : Nat) : Worm :=
  wormPred Y ++ truncStream (periodic (B Y)) 0 n

/-- Beklemishev expansion `Y[k] = Y⁻ ++ B(Y)^k` (§3, Lemma 3.1(e)). -/
def repeatWorm (L : Worm) : Nat → Worm
  | 0 => []
  | k + 1 => L ++ repeatWorm L k

def expWorm (Y : Worm) (k : Nat) : Worm :=
  wormPred Y ++ repeatWorm (B Y) k

/-- Tail candidates `T_n(P)` for Lemma 3.3 (`lastVal = 1`). -/
def tailCand (P : Worm) (n : Nat) : Worm :=
  truncStream (periodic (P ++ [0])) 0 n

/-- Parametric one-step worm dispatch `wormStep base stride restartAdd X : Bool × Worm`:
    - If `X = 0^ζ`: emits `(true, [ζ + restartAdd])` (beep & restart!).
    - If `X = Y ++ 0^z` with `Y` stripped: returns `(false, cand Y (stride * z + base))`. -/
def wormStep (base stride restartAdd : Nat) (X : Worm) : Bool × Worm :=
  let (Y, z) := splitTrailingZeros X
  if Y.isEmpty then (true, [z + restartAdd])
  else (false, cand Y (stride * z + base))

/-- Iterated worm trajectory starting at `X`. -/
def wormRun (base stride restartAdd : Nat) (X : Worm) : Nat → Worm
  | 0 => X
  | s + 1 => (wormStep base stride restartAdd (wormRun base stride restartAdd X s)).2

/-! ### Lemma 3.1: Structure of the Candidate List -/

theorem truncStream_ne_nil (f : Nat → Nat) (idx n : Nat) :
    truncStream f idx n ≠ [] := by
  rw [truncStream]
  split <;> simp

theorem wormSize_truncStream (f : Nat → Nat) : (idx n : Nat) →
    wormSize (truncStream f idx n) = n + 1 := by
  intro idx n
  rw [truncStream]
  by_cases h : n ≤ f idx
  · rw [if_pos h]; simp
  · rw [if_neg h]
    have hlt : n - (f idx + 1) < n := by omega
    simp only [wormSize_cons, wormSize_truncStream f (idx + 1) (n - (f idx + 1))]
    omega
termination_by _ n => n

/-- Lemma 3.1(a): Every candidate has `Y⁻` as prefix and length `≥ |Y| + 1 ≥ 2`. -/
theorem cand_prefix_and_length (Y : Worm) (n : Nat) :
    (∃ T : Worm, T ≠ [] ∧ cand Y n = wormPred Y ++ T) ∧ Y.length + 1 ≤ (cand Y n).length := by
  refine ⟨⟨truncStream (periodic (B Y)) 0 n, truncStream_ne_nil _ 0 n, rfl⟩, ?_⟩
  simp only [cand, List.length_append, wormPred_length]
  cases h : truncStream (periodic (B Y)) 0 n with
  | nil => exact absurd h (truncStream_ne_nil _ 0 n)
  | cons _ _ => simp

/-- Lemma 3.1(b): Consecutive candidates either append `0` or increment the last letter by `1`. -/
theorem truncStream_succ (f : Nat → Nat) : (idx n : Nat) →
    truncStream f idx (n + 1) = truncStream f idx n ++ [0] ∨
    (∃ Q : Worm, ∃ v : Nat, truncStream f idx n = Q ++ [v] ∧ truncStream f idx (n + 1) = Q ++ [v + 1]) := by
  intro idx n
  by_cases hlt : n < f idx
  · right
    refine ⟨[], n, ?_, ?_⟩
    · rw [truncStream, if_pos (Nat.le_of_lt hlt)]; rfl
    · rw [truncStream, if_pos (by omega : n + 1 ≤ f idx)]; rfl
  · by_cases heq : n = f idx
    · left
      subst heq
      have h1 : truncStream f idx (f idx) = [f idx] := by
        rw [truncStream, if_pos (Nat.le_refl _)]
      have h2 : truncStream f idx (f idx + 1) = [f idx, 0] := by
        rw [truncStream, if_neg (by omega)]
        have hsub : f idx + 1 - (f idx + 1) = 0 := Nat.sub_self _
        rw [hsub, truncStream, if_pos (Nat.zero_le _)]
      rw [h1, h2]; rfl
    · have hgt : f idx < n := by omega
      have hgt1 : ¬ (n + 1 ≤ f idx) := by omega
      have hgt0 : ¬ (n ≤ f idx) := by omega
      have hsub : n + 1 - (f idx + 1) = (n - (f idx + 1)) + 1 := by omega
      have hdec : n - (f idx + 1) < n := by omega
      rcases truncStream_succ f (idx + 1) (n - (f idx + 1)) with hzero | ⟨Q, v, hQ0, hQ1⟩
      · left
        conv => lhs; rw [truncStream]
        conv => rhs; rw [truncStream]
        rw [if_neg hgt1, if_neg hgt0, hsub, hzero]; rfl
      · right
        refine ⟨f idx :: Q, v, ?_, ?_⟩
        · rw [truncStream, if_neg hgt0, hQ0]; rfl
        · rw [truncStream, if_neg hgt1, hsub, hQ1]; rfl
termination_by _ n => n

theorem cand_succ (Y : Worm) (n : Nat) :
    cand Y (n + 1) = cand Y n ++ [0] ∨
    (∃ Q : Worm, ∃ v : Nat, cand Y n = Q ++ [v] ∧ cand Y (n + 1) = Q ++ [v + 1]) := by
  rcases truncStream_succ (periodic (B Y)) 0 n with hzero | ⟨Q, v, hQ0, hQ1⟩
  · left; simp [cand, hzero, List.append_assoc]
  · right; exact ⟨wormPred Y ++ Q, v, by simp [cand, hQ0, List.append_assoc],
      by simp [cand, hQ1, List.append_assoc]⟩

/-- Lemma 3.1(c): Exact candidate size `wormSize (cand Y n) = wormSize Y + n`. -/
theorem wormSize_cand {Y : Worm} (hY : isStripped Y = true) (n : Nat) :
    wormSize (cand Y n) = wormSize Y + n := by
  simp only [cand, wormSize_append, wormSize_truncStream]
  have hp := wormSize_wormPred hY
  omega

/-- Lemma 3.1(d): First group `cand Y v = Y⁻ ++ [v]` for `v ≤ (B Y).headD 0`. -/
theorem cand_first_group {Y : Worm} (hne : Y ≠ []) {v : Nat}
    (hv : v ≤ (B Y).getD 0 0) : cand Y v = wormPred Y ++ [v] := by
  unfold cand
  rw [truncStream, if_pos]
  unfold periodic
  have hpos : 0 < (B Y).length := by
    cases h : B Y with
    | nil => exact absurd h (B_ne_nil hne)
    | cons _ _ => simp
  rw [Nat.zero_mod]
  exact hv

theorem truncStream_exact_list (f : Nat → Nat) : (L : Worm) → (idx : Nat) →
    L ≠ [] → (∀ t : Nat, t < L.length → f (idx + t) = L.getD t 0) →
    truncStream f idx (wormSize L - 1) = L
  | [], _, hne, _ => absurd rfl hne
  | [x], idx, _, hmatch => by
    have hf : f idx = x := by
      have := hmatch 0 (by simp)
      simpa using this
    simp only [wormSize_singleton, Nat.add_sub_cancel]
    rw [truncStream, if_pos (by omega)]
  | x :: y :: ys, idx, _, hmatch => by
    have hf : f idx = x := by
      have := hmatch 0 (by simp)
      simpa using this
    have hsize_pos : 1 ≤ wormSize (y :: ys) := by simp [wormSize_cons]; omega
    have hgt : ¬ (wormSize (x :: y :: ys) - 1 ≤ f idx) := by
      simp only [wormSize_cons, hf]; omega
    have hsub : wormSize (x :: y :: ys) - 1 - (x + 1) = wormSize (y :: ys) - 1 := by
      simp only [wormSize_cons]; omega
    rw [truncStream, if_neg hgt, hf, hsub]
    congr 1
    apply truncStream_exact_list f (y :: ys) (idx + 1) (fun h => nomatch h)
    intro t ht
    have h1 := hmatch (t + 1) (by simp at ht ⊢; omega)
    have hidx : idx + 1 + t = idx + (t + 1) := by omega
    rw [hidx, h1]
    rfl

theorem getD_append_left : (U V : Worm) → {t : Nat} → t < U.length →
    (U ++ V).getD t 0 = U.getD t 0
  | [], _, _, ht => nomatch ht
  | _ :: _, _, 0, _ => rfl
  | _ :: us, V, _ + 1, ht => getD_append_left us V (Nat.lt_of_succ_lt_succ ht)

theorem getD_append_right : (U V : Worm) → (t : Nat) →
    (U ++ V).getD (U.length + t) 0 = V.getD t 0
  | [], _, _ => by simp
  | _ :: us, V, t => by
    have hidx : (us.length + 1) + t = (us.length + t) + 1 := by omega
    simp only [List.cons_append, List.length_cons, hidx, List.getD_cons_succ]
    exact getD_append_right us V t

theorem repeatWorm_length (L : Worm) : (j : Nat) → (repeatWorm L j).length = j * L.length
  | 0 => by simp [repeatWorm]
  | j + 1 => by simp [repeatWorm, repeatWorm_length L j, Nat.succ_mul]; omega

theorem wormSize_repeatWorm (L : Worm) : (j : Nat) → wormSize (repeatWorm L j) = j * wormSize L
  | 0 => by simp [repeatWorm]
  | j + 1 => by simp [repeatWorm, wormSize_append, wormSize_repeatWorm L j, Nat.succ_mul]; omega

theorem periodic_matches_repeatWorm (L : Worm) (hL : L ≠ []) :
    (j : Nat) → ∀ t : Nat, t < (repeatWorm L j).length →
    periodic L t = (repeatWorm L j).getD t 0
  | 0, t, ht => by simp [repeatWorm] at ht
  | j + 1, t, ht => by
    have hlen_pos : 0 < L.length := by cases L with | nil => exact absurd rfl hL | cons _ _ => simp
    rcases Nat.lt_or_ge t L.length with hlt | hge
    · rw [repeatWorm, getD_append_left L _ hlt]
      unfold periodic
      rw [Nat.mod_eq_of_lt hlt]
    · obtain ⟨t', rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [repeatWorm, getD_append_right L (repeatWorm L j) t']
      have ht' : t' < (repeatWorm L j).length := by
        simp only [repeatWorm, List.length_append] at ht; omega
      rw [← periodic_matches_repeatWorm L hL j t' ht']
      unfold periodic
      rw [Nat.add_comm, Nat.add_mod_right]

/-- Lemma 3.1(e): For `j ≥ 1`, `Y[j] = cand Y (j * wormSize (B Y) - 1)`. -/
theorem expWorm_eq_cand {Y : Worm} (hne : Y ≠ []) {j : Nat} (hj : 1 ≤ j) :
    expWorm Y j = cand Y (j * wormSize (B Y) - 1) := by
  have hBne : B Y ≠ [] := B_ne_nil hne
  have hrep_ne : repeatWorm (B Y) j ≠ [] := by
    cases j with
    | zero => omega
    | succ m =>
      simp only [repeatWorm]
      intro h; exact hBne (List.append_eq_nil_iff.mp h).1
  unfold expWorm cand
  rw [← wormSize_repeatWorm (B Y) j]
  congr 1
  symm
  apply truncStream_exact_list (periodic (B Y)) (repeatWorm (B Y) j) 0 hrep_ne
  intro t ht
  simpa using periodic_matches_repeatWorm (B Y) hBne j t ht

/-! ### Lemma 3.2: Prefix Intactness (`A ++ [0] ++ Y`) -/

theorem r_prefix_intact (A : Worm) {Y : Worm} (hY : isStripped Y = true) :
    r (A ++ [0] ++ Y) = A.length + 1 + r Y := by
  obtain ⟨hYne, hYlast⟩ := isStripped_iff.mp hY
  have hlast : lastVal (A ++ [0] ++ Y) = lastVal Y :=
    lastVal_append_nonempty (A ++ [0]) Y hYne
  unfold r
  rw [hlast, rScan_append _ 1 0 (A ++ [0]) Y, rScan_append _ 1 0 A [0]]
  have h0lt : 0 < lastVal Y := by omega
  simp only [rScan, h0lt, ↓reduceIte, List.length_append, List.length_singleton]
  have h1 : 1 + (A.length + 1) = 1 + (A.length + 1) := rfl
  have h2 : 1 + A.length = 0 + (A.length + 1) := by omega
  rw [h2, rScan_shift (lastVal Y) (A.length + 1) 1 0 Y]
  omega

theorem wormPred_prefix_intact (A : Worm) {Y : Worm} (hY : isStripped Y = true) :
    wormPred (A ++ [0] ++ Y) = A ++ [0] ++ wormPred Y :=
  wormPred_append_nonempty (A ++ [0]) Y (isStripped_iff.mp hY).1

theorem drop_append_of_ge : (U V : Worm) → (k : Nat) →
    (U ++ V).drop (U.length + k) = V.drop k
  | [], V, k => by simp
  | _ :: us, V, k => by
    have : us.length + 1 + k = (us.length + k) + 1 := by omega
    simp only [List.cons_append, List.length_cons, this, List.drop_succ_cons]
    exact drop_append_of_ge us V k

theorem B_prefix_intact (A : Worm) {Y : Worm} (hY : isStripped Y = true) :
    B (A ++ [0] ++ Y) = B Y := by
  unfold B
  rw [wormPred_prefix_intact A hY, r_prefix_intact A hY]
  have hlen : (A ++ [0]).length = A.length + 1 := by simp
  rw [← hlen]
  exact drop_append_of_ge (A ++ [0]) (wormPred Y) (r Y)

/-- Lemma 3.2: Candidates preserve any `A ++ [0] ++ _` prefix! -/
theorem cand_prefix_intact (A : Worm) {Y : Worm} (hY : isStripped Y = true) (n : Nat) :
    cand (A ++ [0] ++ Y) n = A ++ [0] ++ cand Y n := by
  unfold cand
  rw [wormPred_prefix_intact A hY, B_prefix_intact A hY, List.append_assoc, List.append_assoc]

theorem expWorm_prefix_intact (A : Worm) {Y : Worm} (hY : isStripped Y = true) (k : Nat) :
    expWorm (A ++ [0] ++ Y) k = A ++ [0] ++ expWorm Y k := by
  unfold expWorm
  rw [wormPred_prefix_intact A hY, B_prefix_intact A hY, List.append_assoc, List.append_assoc]

/-! ### Lemma 3.3: Last Letter `1` (`cand (P ++ [1]) n = P ++ [0] ++ tailCand P n`) -/

theorem rScan_one_zeroFree : (idx : Nat) → (W : Worm) → isZeroFree W = true →
    rScan 1 idx 0 W = 0
  | _, [], _ => rfl
  | idx, w :: ws, hzf => by
    simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at hzf
    have hnot : ¬ (w < 1) := by omega
    simp [rScan, hnot, rScan_one_zeroFree (idx + 1) ws hzf.2]

theorem r_append_one {P : Worm} (hP : isZeroFree P = true) :
    r (P ++ [1]) = 0 := by
  have hlast : lastVal (P ++ [1]) = 1 := lastVal_append_nonempty P [1] (fun h => nomatch h)
  have hzf : isZeroFree (P ++ [1]) = true := by simp [isZeroFree_append, hP, isZeroFree]
  unfold r
  rw [hlast]
  exact rScan_one_zeroFree 1 (P ++ [1]) hzf

theorem B_append_one {P : Worm} (hP : isZeroFree P = true) :
    B (P ++ [1]) = P ++ [0] := by
  unfold B
  rw [r_append_one hP, List.drop_zero, wormPred_append_nonempty P [1] (fun h => nomatch h)]
  rfl

/-- Lemma 3.3: For zero-free `P`, `cand (P ++ [1]) n = P ++ [0] ++ tailCand P n` and `size(T_n(P)) = n + 1`. -/
theorem cand_append_one {P : Worm} (hP : isZeroFree P = true) (n : Nat) :
    cand (P ++ [1]) n = P ++ [0] ++ tailCand P n ∧ wormSize (tailCand P n) = n + 1 := by
  refine ⟨?_, wormSize_truncStream _ 0 n⟩
  simp only [cand, B_append_one hP, wormPred_append_nonempty P [1] (fun h => nomatch h),
             wormPred_singleton, tailCand, List.append_assoc]

/-! ### Lemma 3.4: Lifts (`Y - 1` and `Y + 1` for zero-free `Y` with `lastVal Y ≥ 2`) -/

theorem lastVal_decrWorm : (Y : Worm) → Y ≠ [] → lastVal (decrWorm Y) = lastVal Y - 1
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: y :: ys, _ => lastVal_decrWorm (y :: ys) (fun h => nomatch h)

theorem isStripped_decrWorm {Y : Worm} (hne : Y ≠ []) (hc : 2 ≤ lastVal Y) :
    isStripped (decrWorm Y) = true := by
  rw [isStripped_iff]
  refine ⟨?_, ?_⟩
  · cases Y with | nil => exact absurd rfl hne | cons _ _ => intro h; nomatch h
  · rw [lastVal_decrWorm Y hne]; omega

theorem rScan_decrWorm {c : Nat} (hc : 2 ≤ c) : (idx best : Nat) → (W : Worm) →
    isZeroFree W = true →
    rScan (c - 1) idx best (decrWorm W) = rScan c idx best W
  | _, _, [], _ => rfl
  | idx, best, w :: ws, hzf => by
    simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at hzf
    have hiff : (w - 1 < c - 1) ↔ (w < c) := by omega
    simp only [decrWorm_cons, rScan]
    have hite : (if w - 1 < c - 1 then idx else best) = (if w < c then idx else best) := by
      by_cases h : w < c
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h]
    rw [hite]
    exact rScan_decrWorm hc (idx + 1) _ ws hzf.2

theorem wormPred_decrWorm : (Y : Worm) → isZeroFree Y = true → 2 ≤ lastVal Y →
    wormPred (decrWorm Y) = decrWorm (wormPred Y)
  | [], _, hc => by simp [lastVal] at hc
  | [_], _, _ => rfl
  | x :: y :: ys, hzf, hc => by
    have hy_zf : isZeroFree (y :: ys) = true := by
      change (x != 0 && isZeroFree (y :: ys)) = true at hzf
      exact (Bool.and_eq_true _ _).mp hzf |>.2
    have hc' : 2 ≤ lastVal (y :: ys) := hc
    change (x - 1) :: wormPred (decrWorm (y :: ys)) = (x - 1) :: decrWorm (wormPred (y :: ys))
    rw [wormPred_decrWorm (y :: ys) hy_zf hc']

theorem drop_decrWorm (k : Nat) (W : Worm) :
    (decrWorm W).drop k = decrWorm (W.drop k) := by
  simp [decrWorm, List.map_drop]

/-- Lemma 3.4(a): For zero-free `Y` with `lastVal Y ≥ 2`, `r(Y - 1) = r(Y)` and `B(Y - 1) = B(Y) - 1`. -/
theorem r_and_B_decrWorm {Y : Worm} (hzf : isZeroFree Y = true) (hc : 2 ≤ lastVal Y) :
    r (decrWorm Y) = r Y ∧ B (decrWorm Y) = decrWorm (B Y) := by
  have hne : Y ≠ [] := by intro h; subst h; simp [lastVal] at hc
  have hr : r (decrWorm Y) = r Y := by
    unfold r
    rw [lastVal_decrWorm Y hne]
    exact rScan_decrWorm hc 1 0 Y hzf
  refine ⟨hr, ?_⟩
  unfold B
  rw [hr, wormPred_decrWorm Y hzf hc, drop_decrWorm]

theorem isZeroFree_wormPred {Y : Worm} (hzf : isZeroFree Y = true) (hc : 2 ≤ lastVal Y) :
    isZeroFree (wormPred Y) = true := by
  induction Y with
  | nil => simp [lastVal] at hc
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp only [lastVal_singleton] at hc
      simp only [wormPred_singleton, isZeroFree, Bool.and_true, bne_iff_ne]
      omega
    | cons y ys =>
      have ⟨hx_zf, hy_zf⟩ : (x != 0) = true ∧ isZeroFree (y :: ys) = true := by
        change (x != 0 && isZeroFree (y :: ys)) = true at hzf
        exact (Bool.and_eq_true _ _).mp hzf
      change (x != 0 && isZeroFree (wormPred (y :: ys))) = true
      rw [Bool.and_eq_true]
      exact ⟨hx_zf, ih hy_zf hc⟩

theorem isZeroFree_drop : (k : Nat) → {W : Worm} → isZeroFree W = true →
    isZeroFree (W.drop k) = true
  | 0, _, h => h
  | _ + 1, [], _ => rfl
  | k + 1, _ :: ws, h => by
    simp only [isZeroFree, Bool.and_eq_true] at h
    exact isZeroFree_drop k h.2

theorem isZeroFree_B {Y : Worm} (hzf : isZeroFree Y = true) (hc : 2 ≤ lastVal Y) :
    isZeroFree (B Y) = true :=
  isZeroFree_drop (r Y) (isZeroFree_wormPred hzf hc)

theorem getD_decrWorm : (L : Worm) → {t : Nat} → t < L.length →
    (decrWorm L).getD t 0 = L.getD t 0 - 1
  | [], _, ht => nomatch ht
  | _ :: _, 0, _ => rfl
  | _ :: ls, _ + 1, ht => getD_decrWorm ls (Nat.lt_of_succ_lt_succ ht)

theorem mem_pos_of_isZeroFree : {L : Worm} → isZeroFree L = true →
    ∀ t : Nat, t < L.length → 1 ≤ L.getD t 0
  | [], _, _, ht => nomatch ht
  | x :: _, hzf, 0, _ => by
    simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at hzf
    change 1 ≤ x
    omega
  | _ :: ls, hzf, t + 1, ht => by
    simp only [isZeroFree, Bool.and_eq_true] at hzf
    exact mem_pos_of_isZeroFree hzf.2 t (Nat.lt_of_succ_lt_succ ht)

theorem periodic_decrWorm {L : Worm} (hne : L ≠ []) : (i : Nat) →
    periodic (decrWorm L) i = periodic L i - 1 := by
  intro i
  have hpos : 0 < L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
  have hlt : i % L.length < L.length := Nat.mod_lt i hpos
  unfold periodic
  rw [decrWorm_length]
  exact getD_decrWorm L hlt

theorem periodic_pos_of_isZeroFree {L : Worm} (hne : L ≠ []) (hzf : isZeroFree L = true) (i : Nat) :
    1 ≤ periodic L i := by
  have hpos : 0 < L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
  exact mem_pos_of_isZeroFree hzf (i % L.length) (Nat.mod_lt i hpos)

theorem truncStream_lift_dichotomy (f : Nat → Nat) (hf_pos : ∀ i, 1 ≤ f i) :
    (idx n : Nat) →
    (∃ m : Nat, truncStream f idx n = incrWorm (truncStream (fun i => f i - 1) idx m)) ∨
    (truncStream f idx n = [0]) ∨
    (∃ m : Nat, truncStream f idx n = incrWorm (truncStream (fun i => f i - 1) idx m) ++ [0]) := by
  intro idx n
  by_cases hn0 : n = 0
  · subst hn0
    right; left
    rw [truncStream, if_pos (Nat.zero_le _)]
  · by_cases hle : n ≤ f idx
    · left
      refine ⟨n - 1, ?_⟩
      have hpos := hf_pos idx
      rw [truncStream, if_pos hle, truncStream, if_pos (by omega : n - 1 ≤ f idx - 1)]
      simp; omega
    · have hgt : f idx < n := by omega
      have hpos := hf_pos idx
      have hsub_lt : n - (f idx + 1) < n := by omega
      rcases truncStream_lift_dichotomy f hf_pos (idx + 1) (n - (f idx + 1)) with
        ⟨m, hm⟩ | hzero | ⟨m, hm0⟩
      · left
        refine ⟨m + f idx, ?_⟩
        conv => lhs; rw [truncStream, if_neg hle, hm]
        have hgt2 : ¬ (m + f idx ≤ f idx - 1) := by omega
        have hsub2 : m + f idx - (f idx - 1 + 1) = m := by omega
        conv => rhs; rw [truncStream, if_neg hgt2, hsub2, incrWorm_cons]
        have : f idx - 1 + 1 = f idx := by omega
        rw [this]
      · right; right
        refine ⟨f idx - 1, ?_⟩
        conv => lhs; rw [truncStream, if_neg hle, hzero]
        conv => rhs; rw [truncStream, if_pos (Nat.le_refl (f idx - 1)), incrWorm_cons, incrWorm_nil]
        have : f idx - 1 + 1 = f idx := by omega
        rw [this]; rfl
      · right; right
        refine ⟨m + f idx, ?_⟩
        conv => lhs; rw [truncStream, if_neg hle, hm0]
        have hgt2 : ¬ (m + f idx ≤ f idx - 1) := by omega
        have hsub2 : m + f idx - (f idx - 1 + 1) = m := by omega
        conv => rhs; rw [truncStream, if_neg hgt2, hsub2, incrWorm_cons]
        have : f idx - 1 + 1 = f idx := by omega
        rw [this]; rfl
termination_by _ n => n

/-- Lemma 3.4(b): Every candidate of zero-free `Y` (`lastVal Y ≥ 2`) is either:
    - `incrWorm (cand (decrWorm Y) m)` (a lifted candidate of `Y - 1`),
    - `wormPred Y ++ [0]` (first extra, `i = p`), or
    - `incrWorm (cand (decrWorm Y) m) ++ [0]` (an extra `(e_1, ..., e_i, 0)` with `i > p`). -/
theorem cand_lift_dichotomy {Y : Worm} (hzf : isZeroFree Y = true) (hc : 2 ≤ lastVal Y) (n : Nat) :
    (∃ m : Nat, cand Y n = incrWorm (cand (decrWorm Y) m)) ∨
    (cand Y n = wormPred Y ++ [0]) ∨
    (∃ m : Nat, cand Y n = incrWorm (cand (decrWorm Y) m) ++ [0]) := by
  have hne : Y ≠ [] := by intro h; subst h; simp [lastVal] at hc
  have hBne : B Y ≠ [] := B_ne_nil hne
  have hBzf : isZeroFree (B Y) = true := isZeroFree_B hzf hc
  obtain ⟨_, hBdecr⟩ := r_and_B_decrWorm hzf hc
  have hf_eq : periodic (B (decrWorm Y)) = (fun i => periodic (B Y) i - 1) := by
    funext i; rw [hBdecr, periodic_decrWorm hBne]
  have hwp : wormPred Y = incrWorm (wormPred (decrWorm Y)) := by
    rw [wormPred_decrWorm Y hzf hc, incrWorm_decrWorm (wormPred Y) (isZeroFree_wormPred hzf hc)]
  rcases truncStream_lift_dichotomy (periodic (B Y)) (periodic_pos_of_isZeroFree hBne hBzf) 0 n with
    ⟨m, hm⟩ | hzero | ⟨m, hm0⟩
  · left
    refine ⟨m, ?_⟩
    unfold cand
    rw [hm, ← hf_eq, hwp, ← incrWorm_append]
  · right; left
    simp [cand, hzero]
  · right; right
    refine ⟨m, ?_⟩
    unfold cand
    rw [hm0, ← hf_eq, hwp, ← List.append_assoc, ← incrWorm_append]

theorem expWorm_decrWorm {Y : Worm} (hzf : isZeroFree Y = true) (hc : 2 ≤ lastVal Y) (k : Nat) :
    decrWorm (expWorm Y k) = expWorm (decrWorm Y) k ∧ isZeroFree (expWorm Y k) = true := by
  obtain ⟨_, hBdecr⟩ := r_and_B_decrWorm hzf hc
  have hwp_zf : isZeroFree (wormPred Y) = true := isZeroFree_wormPred hzf hc
  have hB_zf : isZeroFree (B Y) = true := isZeroFree_B hzf hc
  have hrep_decr : ∀ m, decrWorm (repeatWorm (B Y) m) = repeatWorm (decrWorm (B Y)) m ∧
                        isZeroFree (repeatWorm (B Y) m) = true := by
    intro m; induction m with
    | zero => exact ⟨rfl, rfl⟩
    | succ m ih =>
      refine ⟨?_, ?_⟩
      · simp [repeatWorm, decrWorm_append, ih.1]
      · simp [repeatWorm, isZeroFree_append, hB_zf, ih.2]
  refine ⟨?_, ?_⟩
  · simp only [expWorm, decrWorm_append, ← wormPred_decrWorm Y hzf hc, (hrep_decr k).1, hBdecr]
  · simp [expWorm, isZeroFree_append, hwp_zf, (hrep_decr k).2]

end BeeperPA.Worm

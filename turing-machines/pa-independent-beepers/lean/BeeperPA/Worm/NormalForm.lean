import BeeperPA.Worm.Rank

/-!
# Normal-Form Worms, Canonical Worms `[[β]]`, Minimality, and Norm Bounds

Formalizes §6.2 (Definition 6.3, Lemma 6.4, Lemma 6.5) of Kapila (`hexagon:2611.00281v1`)
plus the `ω² · α` worm-norm bound `wormNorm (omegaSqMul α) ≤ 5 * wormNorm α` used in
the `5L` limit-marker theorem (`kapila-derived-beeper-50/proof.md`).
-/

set_option autoImplicit false

namespace BeeperPA.Worm

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

/-! ## 1. Canonical Worm `canonWorm` (`[[β]]`) and Worm Norms `wormNormJ`, `wormNorm` -/

/-- Canonical normal-form worm `[[β]]` directly on CNF raw ordinals (§6.2, Lemma 6.4(a)). -/
def rawCanonWorm : RawE0 → Worm
  | .zero => []
  | .cons .zero r => 0 :: rawCanonWorm r
  | .cons (.cons ee er) .zero =>
    incrWorm (rawCanonWorm (.cons ee er))
  | .cons (.cons ee er) (.cons .zero r2) =>
    incrWorm (rawCanonWorm (.cons ee er)) ++ (0 :: rawCanonWorm r2)
  | .cons (.cons ee er) (.cons (.cons ee2 er2) r2) =>
    incrWorm (rawCanonWorm (.cons ee er)) ++ [0] ++ rawCanonWorm (.cons (.cons ee2 er2) r2)

/-- Canonical NF worm `[[β]]` for `β : E0`. -/
def canonWorm (β : E0) : Worm :=
  rawCanonWorm β.val

/-- Level-`j` ordinal worm norm `m_j(β) = ν_j([[β]])` (§6.2, Lemma 6.4(b)). -/
def wormNormJ (j : Nat) (β : E0) : Nat :=
  wormNu j (canonWorm β)

/-- Standard worm norm `∥β∥ = m_0(β) = wormSize([[β]])` (§6.2). -/
def wormNorm (β : E0) : Nat :=
  wormSize (canonWorm β)

@[simp] theorem canonWorm_zero : canonWorm 0 = [] := rfl
@[simp] theorem wormNormJ_zero (j : Nat) : wormNormJ j 0 = 0 := rfl
@[simp] theorem wormNorm_zero : wormNorm 0 = 0 := rfl

theorem wormNorm_eq_wormNormJ_zero (β : E0) : wormNorm β = wormNormJ 0 β := rfl

theorem cnf_cons_zero_eq_repeatOmega : (r : RawE0) →
    RawE0.isCNF (.cons .zero r) = true →
    ∃ m : Nat, r = repeatOmega .zero m
  | .zero, _ => ⟨0, rfl⟩
  | .cons e2 r2, hcnf => by
    simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hcnf
    have he2 : e2 = .zero := by
      cases e2 with
      | zero => rfl
      | cons _ _ => cases hcnf.1.1
    subst he2
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r2 hcnf.2
    exact ⟨m + 1, rfl⟩

theorem rawCanonWorm_repeatOmega_zero : (m : Nat) →
    rawCanonWorm (repeatOmega .zero m) = List.replicate m 0
  | 0 => rfl
  | m + 1 => by
    dsimp only [repeatOmega, rawCanonWorm]
    rw [rawCanonWorm_repeatOmega_zero m]
    rfl

@[simp] theorem canonWorm_ofNat (m : Nat) : canonWorm (ofNat m) = List.replicate m 0 := by
  unfold canonWorm
  rw [ofNat_eq_repeatOmega, rawCanonWorm_repeatOmega_zero]

@[simp] theorem wormNormJ_ofNat (j m : Nat) : wormNormJ j (ofNat m) = m * (1 + j) := by
  simp [wormNormJ, wormNu_replicate_zero]

@[simp] theorem wormNorm_ofNat (m : Nat) : wormNorm (ofNat m) = m := by
  simp [wormNorm]

@[simp] theorem canonWorm_one : canonWorm 1 = [0] := rfl
@[simp] theorem wormNormJ_one (j : Nat) : wormNormJ j 1 = 1 + j := by
  change (0 + 1 + j) + 0 = 1 + j; omega
@[simp] theorem wormNorm_one : wormNorm 1 = 1 := rfl

theorem rawCanonWorm_ne_nil : (w : RawE0) → w ≠ .zero → rawCanonWorm w ≠ []
  | .zero, hne => absurd rfl hne
  | .cons .zero _, _ => fun h => nomatch h
  | .cons (.cons ee er) .zero, _ => by
    have ih := rawCanonWorm_ne_nil (.cons ee er) (fun h => nomatch h)
    dsimp only [rawCanonWorm]
    cases h : rawCanonWorm (.cons ee er) with
    | nil => exact absurd h ih
    | cons _ _ => intro hc; nomatch hc
  | .cons (.cons ee er) (.cons .zero _), _ => by
    dsimp only [rawCanonWorm]
    intro hc
    exact nomatch (List.append_eq_nil_iff.mp hc).2
  | .cons (.cons ee er) (.cons (.cons _ _) _), _ => by
    dsimp only [rawCanonWorm]
    intro hc
    have h2 := (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp hc).1).2
    nomatch h2

theorem rawCanonWorm_starts_pos : (ee er r : RawE0) →
    ∃ k : Nat, ∃ tail : Worm, rawCanonWorm (.cons (.cons ee er) r) = (k + 1) :: tail
  | ee, er, r => by
    have hne := rawCanonWorm_ne_nil (.cons ee er) (fun h => nomatch h)
    cases h : rawCanonWorm (.cons ee er) with
    | nil => exact absurd h hne
    | cons x xs =>
      cases r with
      | zero => exact ⟨x, incrWorm xs, by simp [rawCanonWorm, h]⟩
      | cons e2 r2 =>
        cases e2 with
        | zero => exact ⟨x, incrWorm xs ++ (0 :: rawCanonWorm r2), by simp [rawCanonWorm, h]⟩
        | cons ee2 er2 =>
          exact ⟨x, incrWorm xs ++ [0] ++ rawCanonWorm (.cons (.cons ee2 er2) r2),
            by simp [rawCanonWorm, h, List.cons_append]⟩

/-- Lemma 6.4(a), existence part 1: `o (canonWorm β) = β` for every `β : E0`. -/
theorem o_rawCanonWorm : (w : RawE0) → (hw : RawE0.isCNF w = true) →
    o (rawCanonWorm w) = ⟨w, hw⟩
  | .zero, _ => rfl
  | .cons .zero r, hw => by
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r hw
    change o (rawCanonWorm (repeatOmega .zero (m + 1))) = _
    rw [rawCanonWorm_repeatOmega_zero (m + 1), o_replicate_zero]
    exact Subtype.ext (ofNat_eq_repeatOmega (m + 1))
  | .cons (.cons ee er) .zero, hw => by
    have he1 : RawE0.isCNF (.cons ee er) = true := hw
    have ih := o_rawCanonWorm (.cons ee er) he1
    have hne : incrWorm (rawCanonWorm (.cons ee er)) ≠ [] := by
      have h1 := rawCanonWorm_ne_nil (.cons ee er) (fun h => nomatch h)
      cases h : rawCanonWorm (.cons ee er) with
      | nil => exact absurd h h1
      | cons _ _ => intro hc; nomatch hc
    dsimp only [rawCanonWorm]
    rw [(o_and_ord_of_isZeroFree hne (isZeroFree_incrWorm _)).1]
    unfold theta
    rw [decrWorm_incrWorm, ih]
    rfl
  | .cons (.cons ee er) (.cons .zero r2), hw => by
    have ⟨he1, hr⟩ := isCNF_tail hw
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r2 hr
    have ih := o_rawCanonWorm (.cons ee er) he1
    have hne : incrWorm (rawCanonWorm (.cons ee er)) ≠ [] := by
      have h1 := rawCanonWorm_ne_nil (.cons ee er) (fun h => nomatch h)
      cases h : rawCanonWorm (.cons ee er) with
      | nil => exact absurd h h1
      | cons _ _ => intro hc; nomatch hc
    dsimp only [rawCanonWorm]
    rw [rawCanonWorm_repeatOmega_zero m]
    change o (incrWorm (rawCanonWorm (.cons ee er)) ++ List.replicate (m + 1) 0) = _
    rw [o_append_replicate_zero, (o_and_ord_of_isZeroFree hne (isZeroFree_incrWorm _)).1]
    unfold theta
    rw [decrWorm_incrWorm, ih]
    apply Subtype.ext
    have hnorm : IsNormalAdd (omegaPow ⟨.cons ee er, he1⟩) (ofNat (m + 1)) := by
      change RawE0.isCNF (rawAppend (.cons (.cons ee er) .zero) (ofNat (m + 1)).val) = true
      rw [ofNat_eq_repeatOmega]
      exact hw
    rw [normalAdd_val hnorm, ofNat_eq_repeatOmega]
    rfl
  | .cons (.cons ee er) (.cons (.cons ee2 er2) r2), hw => by
    have ⟨he1, hr⟩ := isCNF_tail hw
    have ih1 := o_rawCanonWorm (.cons ee er) he1
    have ih2 := o_rawCanonWorm (.cons (.cons ee2 er2) r2) hr
    have hne : incrWorm (rawCanonWorm (.cons ee er)) ≠ [] := by
      have h1 := rawCanonWorm_ne_nil (.cons ee er) (fun h => nomatch h)
      cases h : rawCanonWorm (.cons ee er) with
      | nil => exact absurd h h1
      | cons _ _ => intro hc; nomatch hc
    obtain ⟨k, tail_w, hpos⟩ := rawCanonWorm_starts_pos ee2 er2 r2
    have hord2 : ord (rawCanonWorm (.cons (.cons ee2 er2) r2)) = ⟨.cons (.cons ee2 er2) r2, hr⟩ := by
      rw [hpos, ← o_eq_ord_of_cons_pos k tail_w, ← hpos, ih2]
    dsimp only [rawCanonWorm]
    rw [o_append_zero, (o_and_ord_of_isZeroFree hne (isZeroFree_incrWorm _)).1, hord2]
    unfold theta
    rw [decrWorm_incrWorm, ih1]
    apply Subtype.ext
    have hnorm : IsNormalAdd (omegaPow ⟨.cons ee er, he1⟩) ⟨.cons (.cons ee2 er2) r2, hr⟩ := hw
    rw [normalAdd_val hnorm]
    rfl

@[simp] theorem o_canonWorm (β : E0) : o (canonWorm β) = β :=
  o_rawCanonWorm β.val β.property

/-! ## 2. Normal-Form Predicate `isNF` (Definition 6.3) and Canonical Uniqueness -/

/-- Check `A_0 :: [A_1, ..., A_m]` has non-increasing `theta` on nonempty blocks,
    all `A_i - 1` satisfy `rec`, and any empty block is followed only by empty blocks. -/
def nonIncBlocks (rec : Worm → Bool) : Worm → List Worm → Bool
  | prev, [] => rec (decrWorm prev)
  | prev, [] :: rest =>
    rec (decrWorm prev) && rest.all (·.isEmpty)
  | prev, (b :: bs) :: rest =>
    rec (decrWorm prev) && decide (theta (b :: bs) ≤ theta prev) &&
    nonIncBlocks rec (b :: bs) rest

/-- Fuel-indexed recursion for Definition 6.3 (`isNF`). -/
def isNFAux : Nat → Worm → Bool
  | 0, _ => true
  | fuel + 1, W =>
    if isAllZero W then true
    else
      match headBlock W with
      | [] => false
      | a :: as => nonIncBlocks (isNFAux fuel) (a :: as) (tailBlocks W)

/-- Normal-form predicate `isNF : Worm → Bool` (§6.2, Definition 6.3). -/
def isNF (W : Worm) : Bool :=
  isNFAux (maxLetter W) W

theorem isAllZero_of_maxLetter_zero : (W : Worm) → maxLetter W = 0 → isAllZero W = true
  | [], _ => rfl
  | x :: xs, hm => by
    have hx : x ≤ maxLetter (x :: xs) := mem_le_maxLetter (.head xs)
    have hxs : maxLetter xs ≤ maxLetter (x :: xs) := by
      simp only [maxLetter]
      exact Nat.le_max_right _ _
    have hx0 : x = 0 := by omega
    subst hx0
    simp [isAllZero, isAllZero_of_maxLetter_zero xs (by omega)]

theorem nonIncBlocks_congr_ne (r1 r2 : Worm → Bool) :
    (prev : Worm) → prev ≠ [] → (Bs : List Worm) →
    (∀ B ∈ prev :: Bs, B ≠ [] → r1 (decrWorm B) = r2 (decrWorm B)) →
    nonIncBlocks r1 prev Bs = nonIncBlocks r2 prev Bs
  | prev, hne, [], h => h prev (.head []) hne
  | prev, hne, [] :: rest, h => by
    dsimp only [nonIncBlocks]
    rw [h prev (.head _) hne]
  | prev, hne, (b :: bs) :: rest, h => by
    dsimp only [nonIncBlocks]
    rw [h prev (.head _) hne]
    rw [nonIncBlocks_congr_ne r1 r2 (b :: bs) (fun hc => nomatch hc) rest
        (fun C hC hcne => h C (.tail _ hC) hcne)]

theorem isNFAux_irrel : (f1 f2 : Nat) → (W : Worm) →
    maxLetter W ≤ f1 → maxLetter W ≤ f2 → isNFAux f1 W = isNFAux f2 W
  | 0, 0, _, _, _ => rfl
  | 0, k + 1, W, h1, _ => by
    have hall : isAllZero W = true := isAllZero_of_maxLetter_zero W (by omega)
    simp [isNFAux, hall]
  | k + 1, 0, W, _, h2 => (isNFAux_irrel 0 (k + 1) W h2 (by omega)).symm
  | k1 + 1, k2 + 1, W, h1, h2 => by
    dsimp only [isNFAux]
    by_cases hall : isAllZero W = true
    · simp [hall]
    · simp only [hall, Bool.false_eq_true, ↓reduceIte]
      cases hhd : headBlock W with
      | nil => rfl
      | cons a as =>
        apply nonIncBlocks_congr_ne (isNFAux k1) (isNFAux k2) (a :: as) (fun hc => nomatch hc) (tailBlocks W)
        intro B hmem hne
        have hmemW : B ∈ blocks W := by unfold blocks; rwa [hhd]
        have hzf : isZeroFree B = true := blocks_isZeroFree W B hmemW
        have hlt1 := maxLetter_decrWorm_lt hne hzf
        have hlt2 := blocks_maxLetter_le W hmemW
        exact isNFAux_irrel k1 k2 (decrWorm B) (by omega) (by omega)

theorem isNF_eq (W : Worm) :
    isNF W =
      if isAllZero W then true
      else
        match headBlock W with
        | [] => false
        | a :: as => nonIncBlocks isNF (a :: as) (tailBlocks W) := by
  have heq : isNF W = isNFAux (maxLetter W + 1) W :=
    isNFAux_irrel (maxLetter W) (maxLetter W + 1) W (Nat.le_refl _) (Nat.le_succ _)
  rw [heq]
  dsimp only [isNFAux]
  by_cases hall : isAllZero W = true
  · simp [hall]
  · simp only [hall, Bool.false_eq_true, ↓reduceIte]
    cases hhd : headBlock W with
    | nil => rfl
    | cons a as =>
      apply nonIncBlocks_congr_ne (isNFAux (maxLetter W)) isNF (a :: as) (fun hc => nomatch hc) (tailBlocks W)
      intro B hmem hne
      have hmemW : B ∈ blocks W := by unfold blocks; rwa [hhd]
      have hzf : isZeroFree B = true := blocks_isZeroFree W B hmemW
      have hlt1 := maxLetter_decrWorm_lt hne hzf
      have hlt2 := blocks_maxLetter_le W hmemW
      exact isNFAux_irrel (maxLetter W) (maxLetter (decrWorm B)) (decrWorm B) (by omega) (Nat.le_refl _)

theorem isNF_of_isAllZero {W : Worm} (h : isAllZero W = true) : isNF W = true := by
  rw [isNF_eq, if_pos h]

@[simp] theorem isNF_nil : isNF [] = true := rfl

@[simp] theorem isNF_replicate_zero (m : Nat) : isNF (List.replicate m 0) = true := by
  apply isNF_of_isAllZero
  rw [isAllZero_iff_replicate, List.length_replicate]

@[simp] theorem isNF_singleton (k : Nat) : isNF [k] = true := by
  induction k with
  | zero => exact isNF_replicate_zero 1
  | succ k ih =>
    rw [isNF_eq]
    have hnall : isAllZero [k + 1] = false := rfl
    rw [if_neg (by simp [hnall])]
    dsimp only [headBlock, tailBlocks, nonIncBlocks, decrWorm_cons, Nat.add_sub_cancel, decrWorm_nil]
    exact ih

theorem tailBlocks_replicate_zero : (m : Nat) →
    tailBlocks (List.replicate m 0) = List.replicate m []
  | 0 => rfl
  | m + 1 => by
    dsimp only [List.replicate_succ, tailBlocks]
    rw [headBlock_replicate_zero m, tailBlocks_replicate_zero m]
where
  headBlock_replicate_zero : (m : Nat) → headBlock (List.replicate m 0) = []
    | 0 => rfl
    | _ + 1 => rfl

theorem all_isEmpty_replicate_nil : (m : Nat) →
    (List.replicate m ([] : Worm)).all (·.isEmpty) = true
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, all_isEmpty_replicate_nil m]

/-- Lemma 6.4(a), existence part 2: `isNF (canonWorm β) = true` for every `β : E0`. -/
theorem isNF_rawCanonWorm : (w : RawE0) → (hw : RawE0.isCNF w = true) →
    isNF (rawCanonWorm w) = true
  | .zero, _ => rfl
  | .cons .zero r, hw => by
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r hw
    change isNF (rawCanonWorm (repeatOmega .zero (m + 1))) = true
    rw [rawCanonWorm_repeatOmega_zero (m + 1)]
    exact isNF_replicate_zero (m + 1)
  | .cons (.cons ee er) .zero, hw => by
    have he1 : RawE0.isCNF (.cons ee er) = true := hw
    have ih := isNF_rawCanonWorm (.cons ee er) he1
    let A := incrWorm (rawCanonWorm (.cons ee er))
    have hzf : isZeroFree A = true := isZeroFree_incrWorm _
    obtain ⟨k, tail_w, hpos⟩ := rawCanonWorm_starts_pos ee er .zero
    change isNF A = true
    rw [isNF_eq]
    have hnall : isAllZero A = false := by
      change isAllZero (rawCanonWorm (.cons (.cons ee er) .zero)) = false
      rw [hpos]; rfl
    rw [if_neg (by simp [hnall]), headBlock_of_isZeroFree A hzf, tailBlocks_of_isZeroFree A hzf]
    have hA_cons : A = (k + 1) :: tail_w := hpos
    rw [hA_cons]
    dsimp only [nonIncBlocks]
    rw [← hA_cons]
    unfold A
    rw [decrWorm_incrWorm]
    exact ih
  | .cons (.cons ee er) (.cons .zero r2), hw => by
    have ⟨he1, hr⟩ := isCNF_tail hw
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r2 hr
    have ih := isNF_rawCanonWorm (.cons ee er) he1
    let A := incrWorm (rawCanonWorm (.cons ee er))
    have hzf : isZeroFree A = true := isZeroFree_incrWorm _
    obtain ⟨k, tail_w, hpos⟩ := rawCanonWorm_starts_pos ee er .zero
    have hA_cons : A = (k + 1) :: tail_w := hpos
    dsimp only [rawCanonWorm]
    rw [rawCanonWorm_repeatOmega_zero m]
    have hform : A ++ (0 :: List.replicate m 0) = A ++ [0] ++ List.replicate m 0 := by simp
    rw [hform, isNF_eq]
    have hnall : isAllZero (A ++ [0] ++ List.replicate m 0) = false := by
      rw [hA_cons]; rfl
    rw [if_neg (by rw [hnall]; decide), headBlock_append_zero, tailBlocks_append_zero,
        headBlock_of_isZeroFree A hzf, tailBlocks_of_isZeroFree A hzf]
    have hhd_rep : headBlock (List.replicate m 0) = [] := by cases m <;> rfl
    simp only [List.nil_append, blocks, hhd_rep, tailBlocks_replicate_zero m]
    rw [hA_cons]
    dsimp only [nonIncBlocks]
    rw [← hA_cons]
    unfold A
    rw [decrWorm_incrWorm]
    simp [ih, all_isEmpty_replicate_nil m]
  | .cons (.cons ee er) (.cons (.cons ee2 er2) r2), hw => by
    simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true'] at hw
    rcases hw with ⟨⟨hle, he1⟩, hr⟩
    have ih1 := isNF_rawCanonWorm (.cons ee er) he1
    have ih2 := isNF_rawCanonWorm (.cons (.cons ee2 er2) r2) hr
    let A := incrWorm (rawCanonWorm (.cons ee er))
    let T := rawCanonWorm (.cons (.cons ee2 er2) r2)
    have hzfA : isZeroFree A = true := isZeroFree_incrWorm _
    obtain ⟨kA, tailA, hposA⟩ := rawCanonWorm_starts_pos ee er .zero
    obtain ⟨kT, tailT, hposT⟩ := rawCanonWorm_starts_pos ee2 er2 r2
    have hA_cons : A = (kA + 1) :: tailA := hposA
    have hT_cons : T = (kT + 1) :: tailT := hposT
    -- Extract `headBlock T` and `nonIncBlocks` of `T` from `ih2`:
    have hnallT : isAllZero T = false := by rw [hT_cons]; rfl
    change isNF T = true at ih2
    rw [isNF_eq, if_neg (by rw [hnallT]; decide)] at ih2
    have hhdT : headBlock T = incrWorm (rawCanonWorm (.cons ee2 er2)) := by
      unfold T
      cases r2 with
      | zero =>
        dsimp only [rawCanonWorm]
        exact headBlock_of_isZeroFree _ (isZeroFree_incrWorm _)
      | cons e3 r3 =>
        cases e3 with
        | zero =>
          dsimp only [rawCanonWorm]
          have : incrWorm (rawCanonWorm (.cons ee2 er2)) ++ (0 :: rawCanonWorm r3) =
                 incrWorm (rawCanonWorm (.cons ee2 er2)) ++ [0] ++ rawCanonWorm r3 := by simp
          rw [this, headBlock_append_zero]
          exact headBlock_of_isZeroFree _ (isZeroFree_incrWorm _)
        | cons ee3 er3 =>
          dsimp only [rawCanonWorm]
          rw [headBlock_append_zero]
          exact headBlock_of_isZeroFree _ (isZeroFree_incrWorm _)
    obtain ⟨kB, tailB, hposB⟩ := rawCanonWorm_starts_pos ee2 er2 .zero
    have hB_cons : incrWorm (rawCanonWorm (.cons ee2 er2)) = (kB + 1) :: tailB := hposB
    rw [hhdT, hB_cons] at ih2
    dsimp only at ih2
    rw [← hB_cons] at ih2
    -- Now prove `isNF (A ++ [0] ++ T) = true`:
    change isNF (A ++ [0] ++ T) = true
    rw [isNF_eq]
    have hnall : isAllZero (A ++ [0] ++ T) = false := by rw [hA_cons]; rfl
    rw [if_neg (by rw [hnall]; decide), headBlock_append_zero, tailBlocks_append_zero,
        headBlock_of_isZeroFree A hzfA, tailBlocks_of_isZeroFree A hzfA]
    simp only [List.nil_append, blocks, hhdT, hB_cons]
    rw [hA_cons]
    dsimp only [nonIncBlocks]
    rw [← hA_cons, ← hB_cons]
    have hdecA : isNF (decrWorm A) = true := by unfold A; rw [decrWorm_incrWorm]; exact ih1
    have htheta_le : theta (incrWorm (rawCanonWorm (.cons ee2 er2))) ≤ theta A := by
      have ⟨he2, _⟩ := isCNF_tail hr
      unfold theta A
      rw [decrWorm_incrWorm, decrWorm_incrWorm,
          o_rawCanonWorm (.cons ee2 er2) he2, o_rawCanonWorm (.cons ee er) he1]
      exact hle
    simp [hdecA, htheta_le, ih2]

@[simp] theorem isNF_canonWorm (β : E0) : isNF (canonWorm β) = true :=
  isNF_rawCanonWorm β.val β.property

/-! ### Uniqueness of Canonical Worms (`isNF W = true → W = canonWorm (o W)`) -/

theorem reconstruct_from_blocks : (W : Worm) →
    W = (tailBlocks W).foldl (fun acc B => acc ++ [0] ++ B) (headBlock W) := by
  intro W
  -- Easier right-to-left: prove for any prefix `P : Worm`,
  -- `P ++ W` when `W = 0 :: xs`: `(P ++ [0]) ++ xs`!
  have hgen : ∀ (U : Worm) (P : Worm), isZeroFree P = true →
      headBlock (P ++ U) = P ++ headBlock U ∧
      P ++ U = (tailBlocks U).foldl (fun acc B => acc ++ [0] ++ B) (P ++ headBlock U) := by
    intro U
    induction U with
    | nil =>
      intro P hP
      simp [headBlock_of_isZeroFree P hP]
    | cons u us ih =>
      intro P hP
      cases u with
      | zero =>
        simp only [headBlock_zero_cons, List.append_nil, tailBlocks_zero_cons, blocks, List.foldl_cons]
        have heq0 : P ++ (0 :: us) = P ++ [0] ++ us := by simp
        refine ⟨by rw [heq0]; exact (headBlock_append_zero P us).trans (headBlock_of_isZeroFree P hP), ?_⟩
        have ih0 := (ih [] rfl).2
        simp only [List.nil_append] at ih0
        have hshift : ∀ (Bs : List Worm) (X Y : Worm),
            Bs.foldl (fun acc B => acc ++ [0] ++ B) (X ++ Y) =
            X ++ Bs.foldl (fun acc B => acc ++ [0] ++ B) Y := by
          intro Bs
          induction Bs with
          | nil => intro X Y; rfl
          | cons C cs ihs =>
            intro X Y
            simp only [List.foldl_cons]
            have hassoc : X ++ Y ++ [0] ++ C = X ++ (Y ++ [0] ++ C) := by simp [List.append_assoc]
            rw [hassoc, ihs X (Y ++ [0] ++ C)]
        have hassoc0 : P ++ [0] ++ headBlock us = (P ++ [0]) ++ headBlock us := rfl
        rw [hshift (tailBlocks us) (P ++ [0]) (headBlock us), ← ih0]
        simp [List.append_assoc]
      | succ k =>
        have hPk : isZeroFree (P ++ [k + 1]) = true := isZeroFree_snoc_succ hP k
        have heq_cat : P ++ ((k + 1) :: us) = (P ++ [k + 1]) ++ us := by simp
        obtain ⟨hh1, hh2⟩ := ih (P ++ [k + 1]) hPk
        rw [← heq_cat] at hh1 hh2
        have hhd_eq : (P ++ [k + 1]) ++ headBlock us = P ++ ((k + 1) :: headBlock us) := by simp
        rw [hhd_eq] at hh1 hh2
        exact ⟨hh1, hh2⟩
  simpa using (hgen W [] rfl).2

theorem all_isEmpty_eq_replicate_nil : (Bs : List Worm) → Bs.all (·.isEmpty) = true →
    Bs = List.replicate Bs.length []
  | [], _ => rfl
  | B :: rest, h => by
    simp only [List.all_cons, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨rfl, hrest⟩
    rw [List.length_cons, List.replicate_succ]
    exact congrArg ([] :: ·) (all_isEmpty_eq_replicate_nil rest hrest)

theorem foldl_replicate_nil (X : Worm) : (m : Nat) →
    (List.replicate m ([] : Worm)).foldl (fun acc B => acc ++ [0] ++ B) X = X ++ List.replicate m 0
  | 0 => by simp
  | m + 1 => by
    have hrep : List.replicate (m + 1) 0 = [0] ++ List.replicate m 0 := rfl
    simp only [List.replicate_succ, List.foldl_cons, List.append_nil]
    rw [foldl_replicate_nil (X ++ [0]) m, List.append_assoc]
    rfl

/-- Lemma 6.4(a), uniqueness: Every NF worm equals `canonWorm (o W)`. -/
theorem eq_canonWorm_of_isNF_aux : (h : Nat) → ∀ (W : Worm), maxLetter W ≤ h →
    isNF W = true → W = canonWorm (o W) := by
  intro h
  induction h with
  | zero =>
    intro W hm _
    have hall : isAllZero W = true := isAllZero_of_maxLetter_zero W (by omega)
    have hrep : W = List.replicate W.length 0 := (isAllZero_iff_replicate W).mp hall
    conv => lhs; rw [hrep]
    rw [hrep, o_replicate_zero, canonWorm_ofNat]
    simp
  | succ h ih =>
    intro W hm hnf
    rw [isNF_eq] at hnf
    by_cases hall : isAllZero W = true
    · have hrep : W = List.replicate W.length 0 := (isAllZero_iff_replicate W).mp hall
      conv => lhs; rw [hrep]
      rw [hrep, o_replicate_zero, canonWorm_ofNat]
      simp
    · rw [if_neg hall] at hnf
      cases hhd : headBlock W with
      | nil => rw [hhd] at hnf; cases hnf
      | cons a as =>
        rw [hhd] at hnf
        dsimp only at hnf
        -- Induct on `tailBlocks W`!
        suffices hchain : ∀ (prev : Worm) (Bs : List Worm),
            prev ≠ [] → isZeroFree prev = true → maxLetter prev ≤ h + 1 →
            (∀ B ∈ Bs, isZeroFree B = true ∧ maxLetter B ≤ h + 1) →
            nonIncBlocks isNF prev Bs = true →
            let W' := Bs.foldl (fun acc B => acc ++ [0] ++ B) prev
            W' = canonWorm (o W') ∧ (0 : E0) < theta prev ∧
            ∃ restRaw : RawE0, (o W').val = .cons (theta prev).val restRaw by
          have hprev_zf : isZeroFree (a :: as) = true := by rw [← hhd]; exact headBlock_isZeroFree W
          have hprev_m : maxLetter (a :: as) ≤ h + 1 := by
            have hmem : a :: as ∈ blocks W := by unfold blocks; rw [hhd]; exact .head _
            exact Nat.le_trans (blocks_maxLetter_le W hmem) hm
          have hBs : ∀ B ∈ tailBlocks W, isZeroFree B = true ∧ maxLetter B ≤ h + 1 := by
            intro B hB
            exact ⟨tailBlocks_isZeroFree W B hB,
              Nat.le_trans (blocks_maxLetter_le W (.tail _ hB)) hm⟩
          have hw_eq := reconstruct_from_blocks W
          rw [hhd] at hw_eq
          have hc := (hchain (a :: as) (tailBlocks W) (fun hc => nomatch hc) hprev_zf hprev_m hBs hnf).1
          rwa [← hw_eq] at hc
        intro prev Bs
        induction Bs generalizing prev with
        | nil =>
          intro hprev_ne hprev_zf hprev_m _ hnb
          dsimp only [List.foldl_nil]
          cases prev with
          | nil => exact absurd rfl hprev_ne
          | cons p ps =>
            dsimp only [nonIncBlocks] at hnb
            have hdec_m : maxLetter (decrWorm (p :: ps)) ≤ h := by
              have := maxLetter_decrWorm_lt (cons_ne_nil_worm p ps) hprev_zf; omega
            have ih_prev := ih (decrWorm (p :: ps)) hdec_m hnb
            have hθ_pos : (0 : E0) < theta (p :: ps) :=
              o_pos_of_ne_nil (by simp)
            have ho_eq : o (p :: ps) = omegaPow (theta (p :: ps)) :=
              (o_and_ord_of_isZeroFree (cons_ne_nil_worm p ps) hprev_zf).1
            refine ⟨?_, hθ_pos, .zero, by rw [ho_eq]; rfl⟩
            rw [ho_eq]
            unfold canonWorm omegaPow
            dsimp only
            cases hθv : (theta (p :: ps)).val with
            | zero => exact absurd (Subtype.ext hθv) (ne_of_gt hθ_pos)
            | cons ee er =>
              dsimp only [rawCanonWorm]
              have hcan : canonWorm (theta (p :: ps)) = rawCanonWorm (.cons ee er) := by
                unfold canonWorm; rw [hθv]
              change decrWorm (p :: ps) = canonWorm (theta (p :: ps)) at ih_prev
              rw [← hcan, ← ih_prev, incrWorm_decrWorm (p :: ps) hprev_zf]
        | cons B1 rest ihBs =>
          intro hprev_ne hprev_zf hprev_m hBs hnb
          cases prev with
          | nil => exact absurd rfl hprev_ne
          | cons p ps =>
            cases B1 with
            | nil =>
              dsimp only [nonIncBlocks] at hnb
              simp only [Bool.and_eq_true] at hnb
              rcases hnb with ⟨hdec_nf, hall_emp⟩
              have hrest_eq := all_isEmpty_eq_replicate_nil rest hall_emp
              let r_len := rest.length
              have hW'_eq : ([] :: rest).foldl (fun acc B => acc ++ [0] ++ B) (p :: ps) =
                            (p :: ps) ++ List.replicate (r_len + 1) 0 := by
                rw [hrest_eq]
                exact foldl_replicate_nil (p :: ps) (r_len + 1)
              have hdec_m : maxLetter (decrWorm (p :: ps)) ≤ h := by
                have := maxLetter_decrWorm_lt (cons_ne_nil_worm p ps) hprev_zf; omega
              have ih_prev := ih (decrWorm (p :: ps)) hdec_m hdec_nf
              have hθ_pos : (0 : E0) < theta (p :: ps) := o_pos_of_ne_nil (by simp)
              have ho_prev : o (p :: ps) = omegaPow (theta (p :: ps)) :=
                (o_and_ord_of_isZeroFree (cons_ne_nil_worm p ps) hprev_zf).1
              have ho_W' : o ((p :: ps) ++ List.replicate (r_len + 1) 0) =
                           omegaPow (theta (p :: ps)) + ofNat (r_len + 1) := by
                rw [o_append_replicate_zero, ho_prev]
              have hnorm_fin : IsNormalAdd (omegaPow (theta (p :: ps))) (ofNat (r_len + 1)) := by
                change RawE0.isCNF (rawAppend (.cons (theta (p :: ps)).val .zero) (ofNat (r_len + 1)).val) = true
                rw [ofNat_eq_repeatOmega, repeatOmega]
                dsimp only [rawAppend]
                simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true']
                refine ⟨⟨?_, (theta (p :: ps)).property⟩, repeatOmega_isCNF .zero rfl (r_len + 1)⟩
                cases (theta (p :: ps)).val <;> rfl
              have hval_W' : (omegaPow (theta (p :: ps)) + ofNat (r_len + 1)).val =
                             .cons (theta (p :: ps)).val (.cons .zero (repeatOmega .zero r_len)) := by
                rw [normalAdd_val hnorm_fin, ofNat_eq_repeatOmega (r_len + 1)]
                rfl
              dsimp only
              rw [hW'_eq, ho_W']
              refine ⟨?_, hθ_pos, .cons .zero (repeatOmega .zero r_len), hval_W'⟩
              unfold canonWorm
              rw [hval_W']
              cases hθv : (theta (p :: ps)).val with
              | zero => exact absurd (Subtype.ext hθv) (ne_of_gt hθ_pos)
              | cons ee er =>
                dsimp only [rawCanonWorm]
                rw [rawCanonWorm_repeatOmega_zero r_len]
                have hcan : canonWorm (theta (p :: ps)) = rawCanonWorm (.cons ee er) := by
                  unfold canonWorm; rw [hθv]
                change decrWorm (p :: ps) = canonWorm (theta (p :: ps)) at ih_prev
                rw [← hcan, ← ih_prev, incrWorm_decrWorm (p :: ps) hprev_zf]
                rfl
            | cons b bs =>
              dsimp only [nonIncBlocks] at hnb
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hnb
              rcases hnb with ⟨⟨hdec_nf, hθ_le⟩, hnb_tail⟩
              have hB1 := hBs (b :: bs) (.head rest)
              have hrest_Bs : ∀ C ∈ rest, isZeroFree C = true ∧ maxLetter C ≤ h + 1 :=
                fun C hC => hBs C (.tail _ hC)
              obtain ⟨ih_tail_eq, hθB_pos, restRaw, hval_tail⟩ :=
                ihBs (b :: bs) (fun hc => nomatch hc) hB1.1 hB1.2 hrest_Bs hnb_tail
              -- Express W' as `(p :: ps) ++ [0] ++ tailW`!
              let tailW := rest.foldl (fun acc B => acc ++ [0] ++ B) (b :: bs)
              have hshift : ∀ (L : List Worm) (X Y : Worm),
                  L.foldl (fun acc B => acc ++ [0] ++ B) (X ++ Y) =
                  X ++ L.foldl (fun acc B => acc ++ [0] ++ B) Y := by
                intro L
                induction L with
                | nil => intro X Y; rfl
                | cons C cs ihs =>
                  intro X Y
                  simp only [List.foldl_cons]
                  have hassoc : X ++ Y ++ [0] ++ C = X ++ (Y ++ [0] ++ C) := by simp [List.append_assoc]
                  rw [hassoc, ihs X (Y ++ [0] ++ C)]
              have hW'_split : ((b :: bs) :: rest).foldl (fun acc B => acc ++ [0] ++ B) (p :: ps) =
                               (p :: ps) ++ [0] ++ tailW := by
                simp only [List.foldl_cons]
                have hassoc0 : (p :: ps) ++ [0] ++ (b :: bs) = ((p :: ps) ++ [0]) ++ (b :: bs) := rfl
                rw [hassoc0, hshift rest ((p :: ps) ++ [0]) (b :: bs)]
              have htail_starts : ∃ tailRest : Worm, tailW = b :: tailRest := by
                clear ih_tail_eq hval_tail
                have hpref : ∀ (L : List Worm) (xs : Worm), ∃ tr, L.foldl (fun acc B => acc ++ [0] ++ B) (b :: xs) = b :: tr := by
                  intro L
                  induction L with
                  | nil => intro xs; exact ⟨xs, rfl⟩
                  | cons C cs ihs =>
                    intro xs
                    simp only [List.foldl_cons, List.cons_append]
                    exact ihs (xs ++ [0] ++ C)
                exact hpref rest bs
              obtain ⟨tailRest, htail_cons⟩ := htail_starts
              have hord_tail : ord tailW = o tailW := by
                rw [htail_cons]
                have hb_ne : b ≠ 0 := mem_ne_zero_of_isZeroFree hB1.1 b (.head bs)
                obtain ⟨kb, rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ b)
                rw [Nat.add_comm 1 kb, o_eq_ord_of_cons_pos]
              have ho_prev : o (p :: ps) = omegaPow (theta (p :: ps)) :=
                (o_and_ord_of_isZeroFree (cons_ne_nil_worm p ps) hprev_zf).1
              have ho_W' : o ((p :: ps) ++ [0] ++ tailW) = omegaPow (theta (p :: ps)) + o tailW := by
                rw [o_append_zero, ho_prev, hord_tail]
              have hnorm_sum : IsNormalAdd (omegaPow (theta (p :: ps))) (o tailW) := by
                change RawE0.isCNF (.cons (theta (p :: ps)).val (o tailW).val) = true
                rw [hval_tail]
                simp only [RawE0.isCNF, Bool.and_eq_true, Bool.not_eq_true']
                have hle_raw : RawE0.ltb (theta (p :: ps)).val (theta (b :: bs)).val = false := hθ_le
                have htail_cnf : RawE0.isCNF (.cons (theta (b :: bs)).val restRaw) = true := by
                  rw [← hval_tail]; exact (o tailW).property
                exact ⟨⟨hle_raw, (theta (p :: ps)).property⟩, htail_cnf⟩
              have hval_W' : (omegaPow (theta (p :: ps)) + o tailW).val =
                             .cons (theta (p :: ps)).val (.cons (theta (b :: bs)).val restRaw) := by
                rw [normalAdd_val hnorm_sum, hval_tail]
                rfl
              have hdec_m : maxLetter (decrWorm (p :: ps)) ≤ h := by
                have := maxLetter_decrWorm_lt (cons_ne_nil_worm p ps) hprev_zf; omega
              have ih_prev := ih (decrWorm (p :: ps)) hdec_m hdec_nf
              have hθ_pos : (0 : E0) < theta (p :: ps) := o_pos_of_ne_nil (by simp)
              dsimp only
              rw [hW'_split, ho_W']
              refine ⟨?_, hθ_pos, .cons (theta (b :: bs)).val restRaw, hval_W'⟩
              unfold canonWorm
              rw [hval_W']
              cases hθp : (theta (p :: ps)).val with
              | zero => exact absurd (Subtype.ext hθp) (ne_of_gt hθ_pos)
              | cons ee er =>
                cases hθb : (theta (b :: bs)).val with
                | zero => exact absurd (Subtype.ext hθb) (ne_of_gt hθB_pos)
                | cons ee2 er2 =>
                  dsimp only [rawCanonWorm]
                  have hcan1 : canonWorm (theta (p :: ps)) = rawCanonWorm (.cons ee er) := by
                    unfold canonWorm; rw [hθp]
                  have hcan2 : canonWorm (o tailW) = rawCanonWorm (.cons (.cons ee2 er2) restRaw) := by
                    unfold canonWorm; rw [hval_tail, hθb]
                  change decrWorm (p :: ps) = canonWorm (theta (p :: ps)) at ih_prev
                  change tailW = canonWorm (o tailW) at ih_tail_eq
                  rw [← hcan1, ← ih_prev, incrWorm_decrWorm (p :: ps) hprev_zf, ← hcan2, ← ih_tail_eq]

theorem eq_canonWorm_of_isNF {W : Worm} (h : isNF W = true) : W = canonWorm (o W) :=
  eq_canonWorm_of_isNF_aux (maxLetter W) W (Nat.le_refl _) h

theorem isNF_iff_canonWorm {W : Worm} : isNF W = true ↔ W = canonWorm (o W) := by
  constructor
  · exact eq_canonWorm_of_isNF
  · intro h; rw [h]; exact isNF_canonWorm (o W)

theorem wormNu_of_isNF {W : Worm} (h : isNF W = true) (j : Nat) :
    wormNu j W = wormNormJ j (o W) := by
  conv => lhs; rw [eq_canonWorm_of_isNF h]
  rfl

theorem wormSize_of_isNF {W : Worm} (h : isNF W = true) :
    wormSize W = wormNorm (o W) :=
  wormNu_of_isNF h 0

/-! ## 3. Minimality (Lemma 6.4(c)) and Norm Bounds (Lemma 6.5 & `ω² · α`) -/

theorem rawCanonWorm_append_zero : (w : RawE0) → RawE0.isCNF w = true →
    rawCanonWorm (rawAppend w (.cons .zero .zero)) = rawCanonWorm w ++ [0]
  | .zero, _ => rfl
  | .cons .zero r, hw => by
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r hw
    change rawCanonWorm (rawAppend (repeatOmega .zero (m + 1)) (.cons .zero .zero)) =
           rawCanonWorm (repeatOmega .zero (m + 1)) ++ [0]
    rw [rawAppend_repeatOmega_one .zero (m + 1),
        rawCanonWorm_repeatOmega_zero (m + 2),
        rawCanonWorm_repeatOmega_zero (m + 1)]
    exact replicate_zero_succ_snoc (m + 1)
  | .cons (.cons ee er) .zero, _ => rfl
  | .cons (.cons ee er) (.cons .zero r2), hw => by
    have ⟨_, hr⟩ := isCNF_tail hw
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r2 hr
    dsimp only [rawAppend]
    rw [rawAppend_repeatOmega_one .zero m]
    dsimp only [rawCanonWorm]
    rw [rawCanonWorm_repeatOmega_zero (m + 1), rawCanonWorm_repeatOmega_zero m, List.append_assoc]
    congr 1
    exact congrArg (0 :: ·) (replicate_zero_succ_snoc m)
  | .cons (.cons ee er) (.cons (.cons ee2 er2) r2), hw => by
    have ⟨_, hr⟩ := isCNF_tail hw
    have ih := rawCanonWorm_append_zero (.cons (.cons ee2 er2) r2) hr
    dsimp only [rawAppend, rawCanonWorm] at ih ⊢
    rw [ih]
    simp [List.append_assoc]

theorem canonWorm_add_one (β : E0) : canonWorm (β + 1) = canonWorm β ++ [0] := by
  unfold canonWorm
  rw [normalAdd_val (isNormalAdd_one β)]
  exact rawCanonWorm_append_zero β.val β.property

/-- Lemma 6.5(i): `wormNormJ j (β + ofNat r) = wormNormJ j β + r * (1 + j)` and `∥β + r∥ = ∥β∥ + r`. -/
theorem wormNormJ_add_ofNat (j : Nat) (β : E0) : (r : Nat) →
    wormNormJ j (β + ofNat r) = wormNormJ j β + r * (1 + j)
  | 0 => by simp [ofNat]
  | r + 1 => by
    simp only [ofNat, ← add_assoc]
    conv => lhs; unfold wormNormJ
    rw [canonWorm_add_one, wormNu_append]
    change wormNormJ j (β + ofNat r) + wormNu j [0] = _
    rw [wormNormJ_add_ofNat j β r]
    simp only [wormNu_cons, wormNu_nil, Nat.succ_mul]
    omega

theorem wormNorm_add_ofNat (β : E0) (r : Nat) :
    wormNorm (β + ofNat r) = wormNorm β + r := by
  rw [wormNorm_eq_wormNormJ_zero, wormNormJ_add_ofNat, wormNorm_eq_wormNormJ_zero]
  omega

theorem canonWorm_omegaPow_pos {γ : E0} (hγ : γ ≠ 0) :
    canonWorm (omegaPow γ) = incrWorm (canonWorm γ) := by
  rcases γ with ⟨γv, hγc⟩
  cases γv with
  | zero => exact absurd rfl hγ
  | cons ee er => rfl

theorem wormNormJ_omegaPow_pos {γ : E0} (hγ : γ ≠ 0) (j : Nat) :
    wormNormJ j (omegaPow γ) = wormNormJ (j + 1) γ := by
  unfold wormNormJ
  rw [canonWorm_omegaPow_pos hγ, wormNu_incrWorm]

/-- Key subadditivity for Minimality: `m_j(α + ω^γ) ≤ m_j(α) + (1 + j) + m_{j+1}(γ)`. -/
theorem wormNormJ_add_omegaPow_le (j : Nat) (α γ : E0) :
    wormNormJ j (α + omegaPow γ) ≤ wormNormJ j α + (1 + j) + wormNormJ (j + 1) γ := by
  by_cases hγ : γ = 0
  · subst hγ
    have h1 : omegaPow 0 = (ofNat 1) := rfl
    rw [h1, wormNormJ_add_ofNat, wormNormJ_zero]
    omega
  · -- γ > 0!
    rcases α with ⟨av, ha⟩
    revert ha
    induction av with
    | zero =>
      intro ha
      rw [show (⟨.zero, ha⟩ : E0) = 0 from rfl, zero_add, wormNormJ_omegaPow_pos hγ, wormNormJ_zero]
      omega
    | cons ea ra _ ihra =>
      intro ha
      cases hvγ : γ.val with
      | zero => exact absurd (Subtype.ext hvγ) hγ
      | cons eg rg =>
        cases ea with
        | zero =>
          have habs : (⟨.cons .zero ra, ha⟩ : E0) + omegaPow γ = omegaPow γ := by
            apply Subtype.ext
            change rawAdd (.cons .zero ra) (.cons γ.val .zero) = .cons γ.val .zero
            rw [hvγ]; rfl
          rw [habs, wormNormJ_omegaPow_pos hγ]
          omega
        | cons eea era =>
          cases hlt : RawE0.ltb (.cons eea era) (.cons eg rg) with
          | true =>
            have habs : (⟨.cons (.cons eea era) ra, ha⟩ : E0) + omegaPow γ = omegaPow γ := by
              apply Subtype.ext
              change rawAdd (.cons (.cons eea era) ra) (.cons γ.val .zero) = .cons γ.val .zero
              rw [hvγ]; dsimp only [rawAdd]; rw [if_pos hlt]
            rw [habs, wormNormJ_omegaPow_pos hγ]
            omega
          | false =>
            have ⟨hea_cnf, hra_cnf⟩ := isCNF_tail ha
            cases ra with
            | zero =>
              have hval : ((⟨.cons (.cons eea era) .zero, ha⟩ : E0) + omegaPow γ).val =
                          .cons (.cons eea era) (.cons (.cons eg rg) .zero) := by
                change rawAdd (.cons (.cons eea era) .zero) (.cons γ.val .zero) = _
                rw [hvγ]; dsimp only [rawAdd]; rw [if_neg (by simp [hlt])]
              have hcanγ : incrWorm (rawCanonWorm (.cons eg rg)) = canonWorm (omegaPow γ) := by
                rw [canonWorm_omegaPow_pos hγ]; unfold canonWorm; rw [hvγ]
              conv => lhs; unfold wormNormJ canonWorm; rw [hval]; dsimp only [rawCanonWorm]
              rw [wormNu_append, wormNu_append, hcanγ]
              change wormNu j (incrWorm (rawCanonWorm (.cons eea era))) + wormNu j [0] + wormNormJ j (omegaPow γ) ≤ _
              rw [wormNormJ_omegaPow_pos hγ]
              conv => rhs; congr; congr; unfold wormNormJ canonWorm; dsimp only [rawCanonWorm]
              simp only [wormNu_cons, wormNu_nil]
              omega
            | cons e2 r2 =>
              cases e2 with
              | zero =>
                have hval : ((⟨.cons (.cons eea era) (.cons .zero r2), ha⟩ : E0) + omegaPow γ).val =
                            .cons (.cons eea era) (.cons (.cons eg rg) .zero) := by
                  change rawAdd (.cons (.cons eea era) (.cons .zero r2)) (.cons γ.val .zero) = _
                  rw [hvγ]; dsimp only [rawAdd]; rw [if_neg (by simp [hlt])]; rfl
                have hcanγ : incrWorm (rawCanonWorm (.cons eg rg)) = canonWorm (omegaPow γ) := by
                  rw [canonWorm_omegaPow_pos hγ]; unfold canonWorm; rw [hvγ]
                conv => lhs; unfold wormNormJ canonWorm; rw [hval]; dsimp only [rawCanonWorm]
                rw [wormNu_append, wormNu_append, hcanγ]
                change wormNu j (incrWorm (rawCanonWorm (.cons eea era))) + wormNu j [0] + wormNormJ j (omegaPow γ) ≤ _
                rw [wormNormJ_omegaPow_pos hγ]
                conv => rhs; congr; congr; unfold wormNormJ canonWorm; dsimp only [rawCanonWorm]
                rw [wormNu_append]
                simp only [wormNu_cons, wormNu_nil]
                omega
              | cons ee2 er2 =>
                have ih := ihra hra_cnf
                let tailE0 : E0 := ⟨.cons (.cons ee2 er2) r2, hra_cnf⟩
                have hval : ((⟨.cons (.cons eea era) (.cons (.cons ee2 er2) r2), ha⟩ : E0) + omegaPow γ).val =
                            .cons (.cons eea era) (tailE0 + omegaPow γ).val := by
                  change rawAdd (.cons (.cons eea era) (.cons (.cons ee2 er2) r2)) (.cons γ.val .zero) =
                         .cons (.cons eea era) (rawAdd (.cons (.cons ee2 er2) r2) (.cons γ.val .zero))
                  rw [hvγ]; dsimp only [rawAdd]; rw [if_neg (by simp [hlt])]
                have htail_pos : ∃ e3 r3 r_out, (tailE0 + omegaPow γ).val = .cons (.cons e3 r3) r_out := by
                  change ∃ e3 r3 r_out, rawAdd (.cons (.cons ee2 er2) r2) (.cons γ.val .zero) = .cons (.cons e3 r3) r_out
                  rw [hvγ]; dsimp only [rawAdd]
                  split
                  · exact ⟨eg, rg, .zero, rfl⟩
                  · exact ⟨ee2, er2, _, rfl⟩
                obtain ⟨e3, r3, r_out, htail_eq⟩ := htail_pos
                have lhs_eq : wormNormJ j (⟨.cons (.cons eea era) (.cons (.cons ee2 er2) r2), ha⟩ + omegaPow γ) =
                    wormNu j (incrWorm (rawCanonWorm (.cons eea era))) + (1 + j) + wormNormJ j (tailE0 + omegaPow γ) := by
                  unfold wormNormJ canonWorm
                  rw [hval, htail_eq]
                  dsimp only [rawCanonWorm]
                  rw [wormNu_append, wormNu_append]
                  simp [wormNu_cons]
                have rhs_eq : wormNormJ j ⟨.cons (.cons eea era) (.cons (.cons ee2 er2) r2), ha⟩ =
                    wormNu j (incrWorm (rawCanonWorm (.cons eea era))) + (1 + j) + wormNormJ j tailE0 := by
                  unfold wormNormJ canonWorm tailE0
                  dsimp only [rawCanonWorm]
                  rw [wormNu_append, wormNu_append]
                  simp [wormNu_cons]
                dsimp only [tailE0] at lhs_eq rhs_eq
                rw [lhs_eq, rhs_eq]
                omega

/-- **Lemma 6.4(c) (Minimality)**: `wormNormJ j (o W) ≤ wormNu j W` for every worm `W` and `j : Nat`. -/
theorem wormNormJ_o_le_aux : (h : Nat) → ∀ (W : Worm), maxLetter W ≤ h →
    ∀ (j : Nat), wormNormJ j (o W) ≤ wormNu j W := by
  intro h
  induction h with
  | zero =>
    intro W hm j
    have hall : isAllZero W = true := isAllZero_of_maxLetter_zero W (by omega)
    have hnf : isNF W = true := isNF_of_isAllZero hall
    rw [wormNu_of_isNF hnf j]
    exact Nat.le_refl _
  | succ h ih =>
    intro W hm j
    -- Induction on `W.length` within fixed `maxLetter ≤ h + 1`:
    suffices hlen : ∀ (len : Nat) (U : Worm), U.length ≤ len → maxLetter U ≤ h + 1 →
        wormNormJ j (o U) ≤ wormNu j U from
      hlen W.length W (Nat.le_refl _) hm
    intro len
    induction len with
    | zero =>
      intro U hlen0 _
      have hnil : U = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; simp
    | succ len ihlen =>
      intro U hlenU hmU
      rcases zero_decomp U with hzf | ⟨P, D, hD_zf, rfl⟩
      · cases U with
        | nil => simp
        | cons u us =>
          have hoU : o (u :: us) = omegaPow (theta (u :: us)) :=
            (o_and_ord_of_isZeroFree (cons_ne_nil_worm u us) hzf).1
          have hθ_ne : theta (u :: us) ≠ 0 :=
            ne_of_gt (o_pos_of_ne_nil (by simp))
          have hdec_m : maxLetter (decrWorm (u :: us)) ≤ h := by
            have := maxLetter_decrWorm_lt (cons_ne_nil_worm u us) hzf; omega
          rw [hoU, wormNormJ_omegaPow_pos hθ_ne, wormNu_decrWorm j (u :: us) hzf]
          exact ih (decrWorm (u :: us)) hdec_m (j + 1)
      · have hlenP : P.length ≤ len := by
          simp only [List.length_append, List.length_singleton] at hlenU; omega
        have hmP : maxLetter P ≤ h + 1 := by
          apply Nat.le_trans _ hmU
          clear ihlen hlenU hlenP hmU
          induction P with
          | nil => exact Nat.zero_le _
          | cons x xs ihP =>
            have hx : x ≤ maxLetter ((x :: xs) ++ [0] ++ D) :=
              mem_le_maxLetter (by simp)
            have hxs : maxLetter xs ≤ maxLetter ((x :: xs) ++ [0] ++ D) := by
              have hsub : maxLetter (xs ++ [0] ++ D) ≤ maxLetter ((x :: xs) ++ [0] ++ D) := by
                simp only [List.cons_append, maxLetter]
                exact Nat.le_max_right _ _
              exact Nat.le_trans ihP hsub
            exact Nat.max_le.mpr ⟨hx, hxs⟩
        have ihP : wormNormJ j (o P) ≤ wormNu j P := ihlen P hlenP hmP
        have hD_bound : wormNormJ (j + 1) (theta D) ≤ wormNu j D := by
          cases D with
          | nil => simp
          | cons d ds =>
            have hmD : maxLetter (d :: ds) ≤ h + 1 := by
              have hmemD : (d :: ds) ∈ blocks (P ++ [0] ++ (d :: ds)) := by
                rw [blocks_append_zero, blocks_of_isZeroFree hD_zf]
                exact List.mem_append_right _ (.head [])
              exact Nat.le_trans (blocks_maxLetter_le _ hmemD) hmU
            have hdec_m : maxLetter (decrWorm (d :: ds)) ≤ h := by
              have := maxLetter_decrWorm_lt (cons_ne_nil_worm d ds) hD_zf; omega
            rw [wormNu_decrWorm j (d :: ds) hD_zf]
            exact ih (decrWorm (d :: ds)) hdec_m (j + 1)
        have hordD : ord D = omegaPow (theta D) := by
          cases D with
          | nil => rfl
          | cons d ds => exact (o_and_ord_of_isZeroFree (cons_ne_nil_worm d ds) hD_zf).2.1
        rw [o_append_zero, hordD, wormNu_append, wormNu_append]
        have hsub := wormNormJ_add_omegaPow_le j (o P) (theta D)
        simp only [wormNu_cons, wormNu_nil]
        omega

theorem wormNormJ_o_le (W : Worm) (j : Nat) : wormNormJ j (o W) ≤ wormNu j W :=
  wormNormJ_o_le_aux (maxLetter W) W (Nat.le_refl _) j

theorem wormNorm_o_le (W : Worm) : wormNorm (o W) ≤ wormSize W :=
  wormNormJ_o_le W 0

theorem wormNorm_pos_of_ne_zero {β : E0} (hβ : β ≠ 0) : 1 ≤ wormNorm β := by
  have hne : canonWorm β ≠ [] :=
    rawCanonWorm_ne_nil β.val (fun hv => hβ (Subtype.ext hv))
  cases h : canonWorm β with
  | nil => exact absurd h hne
  | cons x xs =>
    unfold wormNorm
    rw [h]
    simp [wormSize_cons]
    omega

/-! ### Lemma 6.5(ii)–(v) and `ω² · α` Worm-Norm Bounds -/

theorem rawCanonWorm_append_of_isLimit (j : Nat) :
    (u v : RawE0) → RawE0.isCNF (rawAppend u v) = true →
    u ≠ .zero → isSuccRaw u = false → v ≠ .zero →
    (∀ ev1 ev2 rv, v = .cons (.cons ev1 ev2) rv →
      wormNu j (rawCanonWorm (rawAppend u v)) =
      wormNu j (rawCanonWorm u) + (1 + j) + wormNu j (rawCanonWorm v)) ∧
    (∀ rv, v = .cons .zero rv →
      wormNu j (rawCanonWorm (rawAppend u v)) =
      wormNu j (rawCanonWorm u) + wormNu j (rawCanonWorm v))
  | .zero, _, _, hu, _, _ => absurd rfl hu
  | .cons .zero .zero, _, _, _, hns, _ => nomatch hns
  | .cons .zero (.cons e2 r2), _, hcnf, _, hns, _ => by
    obtain ⟨m, hm_eq⟩ := cnf_cons_zero_eq_repeatOmega (.cons e2 r2) (rawAppend_isCNF_parts _ _ hcnf).1
    have hsucc_rep : ∀ k, isSuccRaw (.cons .zero (repeatOmega .zero k)) = true := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [repeatOmega, isSuccRaw_cons_cons]; exact ih
    rw [hm_eq, hsucc_rep m] at hns
    cases hns
  | .cons (.cons ee er) .zero, v, _, _, _, _ => by
    refine ⟨?_, ?_⟩
    · intro ev1 ev2 rv hv
      subst hv
      dsimp only [rawAppend, rawCanonWorm]
      rw [wormNu_append, wormNu_append]
      simp [wormNu_cons]
    · intro rv hv
      subst hv
      dsimp only [rawAppend, rawCanonWorm]
      rw [wormNu_append]
  | .cons (.cons ee er) (.cons .zero r2), _, hcnf, _, hns, _ => by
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
  | .cons (.cons ee er) (.cons (.cons ee2 er2) r2), v, hcnf, _, hns, hv_ne => by
    rw [isSuccRaw_cons_cons] at hns
    have ⟨_, htail_cnf⟩ := isCNF_tail hcnf
    have ih := rawCanonWorm_append_of_isLimit j (.cons (.cons ee2 er2) r2) v htail_cnf
                 (fun hc => nomatch hc) hns hv_ne
    refine ⟨?_, ?_⟩
    · intro ev1 ev2 rv hv
      have ih1 := ih.1 ev1 ev2 rv hv
      dsimp only [rawAppend, rawCanonWorm] at ih1 ⊢
      rw [wormNu_append, wormNu_append, ih1, wormNu_append, wormNu_append]
      simp only [wormNu_cons, wormNu_nil]
      omega
    · intro rv hv
      have ih2 := ih.2 rv hv
      dsimp only [rawAppend, rawCanonWorm] at ih2 ⊢
      rw [wormNu_append, wormNu_append, ih2, wormNu_append, wormNu_append]
      simp only [wormNu_cons, wormNu_nil]
      omega

/-- Lemma 6.5(ii): Exact norm of normal sums `ρ + ζ` when `ρ` is a limit (`ρ ≥ ω`, no finite part). -/
theorem wormNormJ_normalAdd_inf (j : Nat) {ρ ζ : E0}
    (hρ : ρ.isLimit = true) (hnorm : IsNormalAdd ρ ζ) (hζ : omega ≤ ζ) :
    wormNormJ j (ρ + ζ) = wormNormJ j ρ + (1 + j) + wormNormJ j ζ := by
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
      unfold wormNormJ canonWorm
      rw [normalAdd_val hnorm]
      exact (rawCanonWorm_append_of_isLimit j ρ.val ζ.val hnorm
        (fun hc => hρ_ne (Subtype.ext hc)) hρ_ns (fun hc => hζ_ne (Subtype.ext hc))).1 eez erz rz hv

theorem wormNorm_normalAdd_inf {ρ ζ : E0}
    (hρ : ρ.isLimit = true) (hnorm : IsNormalAdd ρ ζ) (hζ : omega ≤ ζ) :
    wormNorm (ρ + ζ) = wormNorm ρ + 1 + wormNorm ζ := by
  simpa [wormNorm_eq_wormNormJ_zero] using wormNormJ_normalAdd_inf 0 hρ hnorm hζ

theorem wormNorm_normalAdd_le {ρ ζ : E0}
    (hρ : ρ.isLimit = true) (hnorm : IsNormalAdd ρ ζ) :
    wormNorm (ρ + ζ) ≤ wormNorm ρ + 1 + wormNorm ζ := by
  by_cases hζ0 : ζ = 0
  · subst hζ0; rw [add_zero, wormNorm_zero]; omega
  · obtain ⟨hρ_ne, hρ_ns⟩ := isLimit_iff.mp hρ
    cases hv : ζ.val with
    | zero => exact absurd (Subtype.ext hv) hζ0
    | cons ez rz =>
      cases ez with
      | zero =>
        have heq := (rawCanonWorm_append_of_isLimit 0 ρ.val ζ.val hnorm
          (fun hc => hρ_ne (Subtype.ext hc)) hρ_ns (fun hc => hζ0 (Subtype.ext hc))).2 rz hv
        rw [wormNorm_eq_wormNormJ_zero, wormNorm_eq_wormNormJ_zero, wormNorm_eq_wormNormJ_zero]
        unfold wormNormJ canonWorm
        rw [normalAdd_val hnorm, heq]
        omega
      | cons eez erz =>
        have heq := (rawCanonWorm_append_of_isLimit 0 ρ.val ζ.val hnorm
          (fun hc => hρ_ne (Subtype.ext hc)) hρ_ns (fun hc => hζ0 (Subtype.ext hc))).1 eez erz rz hv
        rw [wormNorm_eq_wormNormJ_zero, wormNorm_eq_wormNormJ_zero, wormNorm_eq_wormNormJ_zero]
        unfold wormNormJ canonWorm
        rw [normalAdd_val hnorm, heq]
        omega

/-- Lemma 6.5(iii): Explicit worm norms of `ω`, `ω²`, `ω · k`, `ρ + ω · k`, `ρ + ω²`. -/
@[simp] theorem wormNorm_omega : wormNorm omega = 2 := rfl

@[simp] theorem wormNorm_omegaSq : wormNorm (omegaPow (ofNat 2)) = 4 := rfl

theorem wormNormJ_repeatOmega_pos {γ : E0} (hγ : γ ≠ 0) (j : Nat) :
    (k : Nat) → wormNormJ j (repeatOmegaE0 γ (k + 1)) =
      (k + 1) * wormNormJ (j + 1) γ + k * (1 + j)
  | 0 => by
    change wormNormJ j (omegaPow γ) = 1 * wormNormJ (j + 1) γ + 0 * (1 + j)
    rw [wormNormJ_omegaPow_pos hγ]; omega
  | k + 1 => by
    have hlim : (repeatOmegaE0 γ (k + 1)).isLimit = true := by
      -- Since γ ≠ 0, repeatOmega γ (k + 1) has last exponent γ ≠ 0!
      have h_ns : ∀ m, isSuccRaw (repeatOmega γ.val (m + 1)) = false := by
        intro m; induction m with
        | zero =>
          cases hv : γ.val with
          | zero => exact absurd (Subtype.ext hv) hγ
          | cons _ _ => rfl
        | succ m ihm =>
          change isSuccRaw (.cons γ.val (.cons γ.val (repeatOmega γ.val m))) = false
          rw [isSuccRaw_cons_cons]; exact ihm
      exact isLimit_iff.mpr ⟨(fun hc => nomatch congrArg Subtype.val hc), h_ns k⟩
    have hnorm : IsNormalAdd (repeatOmegaE0 γ (k + 1)) (omegaPow γ) := by
      change RawE0.isCNF (rawAppend (repeatOmega γ.val (k + 1)) (.cons γ.val .zero)) = true
      rw [rawAppend_repeatOmega_one γ.val (k + 1)]
      exact repeatOmega_isCNF γ.val γ.property (k + 2)
    have hom : omega ≤ omegaPow γ := by
      apply omegaPow_le_iff.mpr
      have hpos := pos_of_ne_zero hγ
      have := succ_le_of_lt hpos
      rwa [zero_add] at this
    rw [repeatOmegaE0_succ_right γ (k + 1),
        wormNormJ_normalAdd_inf j hlim hnorm hom,
        wormNormJ_repeatOmega_pos hγ j k,
        wormNormJ_omegaPow_pos hγ]
    simp only [Nat.succ_mul]
    omega

theorem wormNorm_omegaMul {k : Nat} (hk : 1 ≤ k) : wormNorm (omegaMul k) = 3 * k - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, wormNorm_eq_wormNormJ_zero]
  unfold omegaMul
  rw [wormNormJ_repeatOmega_pos (show (1 : E0) ≠ 0 from omegaPow_ne_zero 0) 0 m]
  have hm1 : wormNormJ 1 1 = 2 := rfl
  rw [hm1]
  omega

theorem wormNorm_add_omegaMul {ρ : E0} (hρ : ρ.isLimit = true)
    (k : Nat) (hnorm : IsNormalAdd ρ (omegaMul k)) :
    wormNorm (ρ + omegaMul k) = wormNorm ρ + 3 * k := by
  cases k with
  | zero => simp
  | succ m =>
    have hom : omega ≤ omegaMul (m + 1) := by
      rcases Nat.eq_or_lt_of_le (Nat.zero_le m) with rfl | hpos
      · exact le_refl _
      · exact le_of_lt (omegaMul_strictMono (Nat.succ_lt_succ hpos))
    rw [wormNorm_normalAdd_inf hρ hnorm hom, wormNorm_omegaMul (Nat.succ_pos m)]
    omega

theorem wormNorm_add_omegaSq {ρ : E0} (hρ : ρ.isLimit = true)
    (hnorm : IsNormalAdd ρ (omegaPow (ofNat 2))) :
    wormNorm (ρ + omegaPow (ofNat 2)) = wormNorm ρ + 5 := by
  have hom : omega ≤ omegaPow (ofNat 2) :=
    omegaPow_le_iff.mpr (ofNat_mono (by decide : 1 ≤ 2))
  rw [wormNorm_normalAdd_inf hρ hnorm hom, wormNorm_omegaSq]

/-- Lemma 6.5(iv): `canonWorm (tau (k + 1)) = [k]` and `wormNorm (tau (k + 1)) = k + 1`. -/
@[simp] theorem canonWorm_tau_succ : (k : Nat) → canonWorm (tau (k + 1)) = [k]
  | 0 => rfl
  | k + 1 => by
    rw [tau_succ (k + 1), canonWorm_omegaPow_pos (show tau (k + 1) ≠ 0 from omegaPow_ne_zero (tau k)),
        canonWorm_tau_succ k]
    rfl

@[simp] theorem wormNorm_tau_succ (k : Nat) : wormNorm (tau (k + 1)) = k + 1 := by
  rw [wormNorm, canonWorm_tau_succ, wormSize_singleton]

/-- Lemma 6.5(v): Fundamental sequence norm bound `m_j(μ[y]) ≤ (y + 1) * m_j(μ)` for limit `μ`. -/
theorem wormNormJ_fund_le (μ : E0) (hμ : μ.isLimit = true) (y j : Nat) :
    wormNormJ j (fund μ y) ≤ (y + 1) * wormNormJ j μ := by
  obtain ⟨ρ, η, hη, hnorm, hμ_eq⟩ := splitLast_limit hμ
  have hlt_η : η < μ := by
    have h1 : η < omegaPow η := lt_omegaPow_self η
    have h2 : omegaPow η ≤ ρ + omegaPow η := le_add_left ρ (omegaPow η)
    rw [← hμ_eq] at h2
    exact lt_of_lt_of_le h1 h2
  obtain ⟨hf_eq, hf_norm⟩ := fund_normalAdd hnorm (omegaPow_ne_zero η) y
  have hρ_cases : ρ = 0 ∨ ρ.isLimit = true := by
    rcases trichotomy_succ_limit ρ with rfl | hs | ⟨_, _, hl⟩
    · exact .inl rfl
    · exfalso
      have h1 : ρ = fund ρ 0 + 1 := (fund_zero_add_one_of_isSucc hs).symm
      have hcnf : RawE0.isCNF (rawAppend ρ.val (.cons η.val .zero)) = true := hnorm
      rw [h1, normalAdd_val (isNormalAdd_one (fund ρ 0)), rawAppend_assoc] at hcnf
      have hpart := (rawAppend_isCNF_parts _ _ hcnf).2
      change RawE0.isCNF (.cons .zero (.cons η.val .zero)) = true at hpart
      cases hv : η.val with
      | zero => exact hη (Subtype.ext hv)
      | cons _ _ => rw [hv] at hpart; simp [RawE0.isCNF, RawE0.ltb] at hpart
    · exact .inr hl
  have hom_η : omega ≤ omegaPow η := by
    apply omegaPow_le_iff.mpr
    have := succ_le_of_lt (pos_of_ne_zero hη)
    rwa [zero_add] at this
  rw [hμ_eq, hf_eq]
  rcases trichotomy_succ_limit η with rfl | hs_η | ⟨_, _, hl_η⟩
  · exact absurd rfl hη
  · rw [fund_omegaPow_of_isSucc hs_η y]
    have hη_add : η = fund η 0 + 1 := (fund_zero_add_one_of_isSucc hs_η).symm
    have hm_η : wormNormJ (j + 1) η = wormNormJ (j + 1) (fund η 0) + (j + 2) := by
      have h1_of : (1 : E0) = ofNat 1 := rfl
      conv => lhs; rw [hη_add]
      rw [h1_of, wormNormJ_add_ofNat]
      omega
    by_cases hθ0 : fund η 0 = 0
    · have hrep_of : repeatOmegaE0 (fund η 0) (y + 1) = ofNat (y + 1) := by
        apply Subtype.ext
        change repeatOmega (fund η 0).val (y + 1) = (ofNat (y + 1)).val
        rw [hθ0, ofNat_eq_repeatOmega]; rfl
      rw [hrep_of, wormNormJ_add_ofNat]
      rcases hρ_cases with rfl | hρ_lim
      · rw [zero_add, wormNormJ_zero, Nat.zero_add, wormNormJ_omegaPow_pos hη, hm_η, hθ0, wormNormJ_zero, Nat.zero_add]
        exact Nat.mul_le_mul_left (y + 1) (by omega)
      · rw [wormNormJ_normalAdd_inf j hρ_lim hnorm hom_η, wormNormJ_omegaPow_pos hη, hm_η, hθ0, wormNormJ_zero]
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
    · have hom_rep : omega ≤ repeatOmegaE0 (fund η 0) (y + 1) := by
        have h1 : omega ≤ omegaPow (fund η 0) := by
          apply omegaPow_le_iff.mpr
          have := succ_le_of_lt (pos_of_ne_zero hθ0)
          rwa [zero_add] at this
        have h2 : omegaPow (fund η 0) ≤ repeatOmegaE0 (fund η 0) (y + 1) := by
          cases y with
          | zero => exact le_refl _
          | succ m =>
            have ⟨_, hs⟩ := repeatOmega_normalAdd (fund η 0) (m + 1)
            rw [← hs]
            exact le_add_right _ _
        exact le_trans h1 h2
      have hnorm_rep : IsNormalAdd ρ (repeatOmegaE0 (fund η 0) (y + 1)) := by
        rwa [fund_omegaPow_of_isSucc hs_η y] at hf_norm
      rcases hρ_cases with rfl | hρ_lim
      · rw [zero_add, zero_add, wormNormJ_repeatOmega_pos hθ0 j y, wormNormJ_omegaPow_pos hη, hm_η]
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
      · rw [wormNormJ_normalAdd_inf j hρ_lim hnorm_rep hom_rep,
            wormNormJ_normalAdd_inf j hρ_lim hnorm hom_η,
            wormNormJ_repeatOmega_pos hθ0 j y,
            wormNormJ_omegaPow_pos hη, hm_η]
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
        omega
  · rw [fund_omegaPow_of_isLimit hl_η y]
    have hfy_pos : fund η y ≠ 0 := by
      have h0lt : ofNat 0 < η := pos_of_ne_zero (isLimit_iff.mp hl_η).1
      have hgap := gap_lemma η hl_η h0lt (by rw [norm_ofNat]; exact Nat.zero_le y)
      exact ne_of_gt hgap
    have hom_fy : omega ≤ omegaPow (fund η y) := by
      apply omegaPow_le_iff.mpr
      have := succ_le_of_lt (pos_of_ne_zero hfy_pos)
      rwa [zero_add] at this
    have ih_η := wormNormJ_fund_le η hl_η y (j + 1)
    simp only [Nat.add_mul, Nat.one_mul] at ih_η
    have hnorm_fy : IsNormalAdd ρ (omegaPow (fund η y)) := by
      rwa [fund_omegaPow_of_isLimit hl_η y] at hf_norm
    rcases hρ_cases with rfl | hρ_lim
    · rw [zero_add, zero_add, wormNormJ_omegaPow_pos hfy_pos, wormNormJ_omegaPow_pos hη]
      simp only [Nat.add_mul, Nat.one_mul]
      exact ih_η
    · rw [wormNormJ_normalAdd_inf j hρ_lim hnorm_fy hom_fy,
          wormNormJ_normalAdd_inf j hρ_lim hnorm hom_η,
          wormNormJ_omegaPow_pos hfy_pos,
          wormNormJ_omegaPow_pos hη]
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_add]
      omega
termination_by μ

theorem wormNorm_fund_le {lam : E0} (hlam : lam.isLimit = true) (y : Nat) :
    wormNorm (fund lam y) ≤ (y + 1) * wormNorm lam :=
  wormNormJ_fund_le lam hlam y 0

/-! ### Norm Bound `∥ω² · α∥ ≤ 5 ∥α∥` for the `5L` Limit-Marker Theorem -/

theorem wormNormJ_one_two_add {e : E0} (he : e ≠ 0) :
    wormNormJ 1 (ofNat 2 + e) ≤ 5 * wormNormJ 1 e := by
  cases hv : e.val with
  | zero => exact absurd (Subtype.ext hv) he
  | cons ee er =>
    cases ee with
    | zero =>
      obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega er (by rw [← hv]; exact e.property)
      have he_eq : e = ofNat (m + 1) := Subtype.ext (hv.trans (ofNat_eq_repeatOmega (m + 1)).symm)
      rw [he_eq, ← ofNat_add, wormNormJ_ofNat, wormNormJ_ofNat]
      omega
    | cons eee eer =>
      have habs : ofNat 2 + e = e := by
        apply Subtype.ext
        change rawAdd (.cons .zero (.cons .zero .zero)) e.val = e.val
        rw [hv]
        rfl
      rw [habs]
      omega

theorem wormSize_rawCanonWorm_repeat_two : (m : Nat) →
    wormSize (rawCanonWorm (.cons (ofNat 2).val (repeatOmega (ofNat 2).val m))) = 5 * m + 4
  | 0 => rfl
  | m + 1 => by
    have ih := wormSize_rawCanonWorm_repeat_two m
    change wormSize (incrWorm [0, 0] ++ [0] ++ rawCanonWorm (.cons (ofNat 2).val (repeatOmega (ofNat 2).val m))) = _
    rw [wormSize_append, wormSize_append, ih]
    have h4 : wormSize (incrWorm [0, 0]) = 4 := rfl
    have h1 : wormSize [0] = 1 := rfl
    rw [h4, h1]
    omega

theorem rawOmegaSqMul_repeatOmega_zero : (m : Nat) →
    rawOmegaSqMul (repeatOmega .zero m) = repeatOmega (ofNat 2).val m
  | 0 => rfl
  | m + 1 => by
    dsimp only [repeatOmega, rawOmegaSqMul]
    rw [rawAdd_zero_right, rawOmegaSqMul_repeatOmega_zero m]

theorem wormNorm_rawOmegaSqMul_le : (w : RawE0) → (hw : RawE0.isCNF w = true) →
    wormSize (rawCanonWorm (rawOmegaSqMul w)) ≤ 5 * wormSize (rawCanonWorm w)
  | .zero, _ => Nat.le_refl 0
  | .cons .zero r, hw => by
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r hw
    change wormSize (rawCanonWorm (rawOmegaSqMul (repeatOmega .zero (m + 1)))) ≤
           5 * wormSize (rawCanonWorm (repeatOmega .zero (m + 1)))
    rw [rawOmegaSqMul_repeatOmega_zero (m + 1), rawCanonWorm_repeatOmega_zero (m + 1),
        wormSize_replicate_zero]
    dsimp only [repeatOmega]
    rw [wormSize_rawCanonWorm_repeat_two m]
    omega
  | .cons (.cons ee er) .zero, hw => by
    have he1 : RawE0.isCNF (.cons ee er) = true := hw
    let e1 : E0 := ⟨.cons ee er, he1⟩
    have h2e_ne : ofNat 2 + e1 ≠ 0 := by
      have : (0 : E0) < ofNat 2 + e1 :=
        lt_of_lt_of_le (ofNat_strictMono (by decide : 0 < 2)) (le_add_right _ _)
      exact ne_of_gt this
    have hbound := wormNormJ_one_two_add (show e1 ≠ 0 from fun hc => nomatch congrArg Subtype.val hc)
    -- `wormSize (rawCanonWorm (.cons (2+e1) .zero)) = wormNormJ 1 (2 + e1)`!
    have hlhs : wormSize (rawCanonWorm (rawOmegaSqMul (.cons (.cons ee er) .zero))) =
                wormNormJ 1 (ofNat 2 + e1) := by
      dsimp only [rawOmegaSqMul]
      cases hv2 : (ofNat 2 + e1).val with
      | zero => exact absurd (Subtype.ext hv2) h2e_ne
      | cons a b =>
        change wormSize (rawCanonWorm (.cons (ofNat 2 + e1).val .zero)) = _
        rw [hv2]
        dsimp only [rawCanonWorm]
        unfold wormSize
        rw [wormNu_incrWorm]
        unfold wormNormJ canonWorm
        rw [hv2]
    have hrhs : wormSize (rawCanonWorm (.cons (.cons ee er) .zero)) = wormNormJ 1 e1 := by
      dsimp only [rawCanonWorm]
      unfold wormSize
      rw [wormNu_incrWorm]
      rfl
    rw [hlhs, hrhs]
    exact hbound
  | .cons (.cons ee er) (.cons .zero r2), hw => by
    have ⟨he1, hr⟩ := isCNF_tail hw
    obtain ⟨m, rfl⟩ := cnf_cons_zero_eq_repeatOmega r2 hr
    let e1 : E0 := ⟨.cons ee er, he1⟩
    have h2e_ne : ofNat 2 + e1 ≠ 0 := by
      have : (0 : E0) < ofNat 2 + e1 :=
        lt_of_lt_of_le (ofNat_strictMono (by decide : 0 < 2)) (le_add_right _ _)
      exact ne_of_gt this
    have hbound := wormNormJ_one_two_add (show e1 ≠ 0 from fun hc => nomatch congrArg Subtype.val hc)
    dsimp only [rawOmegaSqMul]
    rw [rawAdd_zero_right, rawOmegaSqMul_repeatOmega_zero m]
    cases hv2 : (ofNat 2 + e1).val with
    | zero => exact absurd (Subtype.ext hv2) h2e_ne
    | cons a b =>
      change wormSize (rawCanonWorm (.cons (ofNat 2 + e1).val (.cons (ofNat 2).val (repeatOmega (ofNat 2).val m)))) ≤ _
      rw [hv2]
      have h2_val : (ofNat 2).val = .cons .zero (.cons .zero .zero) := rfl
      conv => lhs; rw [h2_val]; dsimp only [rawCanonWorm]; rw [← h2_val]
      rw [wormSize_append, wormSize_append, wormSize_rawCanonWorm_repeat_two m]
      have hlhs1 : wormSize (incrWorm (rawCanonWorm (.cons a b))) = wormNormJ 1 (ofNat 2 + e1) := by
        unfold wormSize; rw [wormNu_incrWorm]; unfold wormNormJ canonWorm; rw [hv2]
      dsimp only [rawCanonWorm]
      rw [rawCanonWorm_repeatOmega_zero m, wormSize_append]
      have hrhs1 : wormSize (incrWorm (rawCanonWorm (.cons ee er))) = wormNormJ 1 e1 := by
        unfold wormSize; rw [wormNu_incrWorm]; rfl
      have hrhs2 : wormSize (0 :: List.replicate m 0) = m + 1 := by
        change wormSize (List.replicate (m + 1) 0) = m + 1
        exact wormSize_replicate_zero (m + 1)
      have h1 : wormSize [0] = 1 := rfl
      rw [hlhs1, h1, hrhs1, hrhs2]
      omega
  | .cons (.cons ee er) (.cons (.cons ee2 er2) r2), hw => by
    have ⟨he1, hr⟩ := isCNF_tail hw
    have ih := wormNorm_rawOmegaSqMul_le (.cons (.cons ee2 er2) r2) hr
    let e1 : E0 := ⟨.cons ee er, he1⟩
    let e2 : E0 := ⟨.cons ee2 er2, (isCNF_tail hr).1⟩
    have h2e1_ne : ofNat 2 + e1 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (ofNat_strictMono (by decide : 0 < 2)) (le_add_right _ _))
    have h2e2_ne : ofNat 2 + e2 ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le (ofNat_strictMono (by decide : 0 < 2)) (le_add_right _ _))
    have hbound := wormNormJ_one_two_add (show e1 ≠ 0 from fun hc => nomatch congrArg Subtype.val hc)
    cases hv1 : (ofNat 2 + e1).val with
    | zero => exact absurd (Subtype.ext hv1) h2e1_ne
    | cons a1 b1 =>
      cases hv2 : (ofNat 2 + e2).val with
      | zero => exact absurd (Subtype.ext hv2) h2e2_ne
      | cons a2 b2 =>
        have hlhs : wormSize (rawCanonWorm (rawOmegaSqMul (.cons (.cons ee er) (.cons (.cons ee2 er2) r2)))) =
            wormNormJ 1 (ofNat 2 + e1) + 1 + wormSize (rawCanonWorm (rawOmegaSqMul (.cons (.cons ee2 er2) r2))) := by
          change wormSize (rawCanonWorm (.cons (ofNat 2 + e1).val (.cons (ofNat 2 + e2).val (rawOmegaSqMul r2)))) =
                 _ + _ + wormSize (rawCanonWorm (.cons (ofNat 2 + e2).val (rawOmegaSqMul r2)))
          rw [hv1, hv2]
          dsimp only [rawCanonWorm]
          rw [wormSize_append, wormSize_append]
          have h1 : wormSize (incrWorm (rawCanonWorm (.cons a1 b1))) = wormNormJ 1 (ofNat 2 + e1) := by
            unfold wormSize; rw [wormNu_incrWorm]; unfold wormNormJ canonWorm; rw [hv1]
          have h0 : wormSize [0] = 1 := rfl
          rw [h1, h0]
        have hrhs : wormSize (rawCanonWorm (.cons (.cons ee er) (.cons (.cons ee2 er2) r2))) =
            wormNormJ 1 e1 + 1 + wormSize (rawCanonWorm (.cons (.cons ee2 er2) r2)) := by
          dsimp only [rawCanonWorm]
          rw [wormSize_append, wormSize_append]
          have h1 : wormSize (incrWorm (rawCanonWorm (.cons ee er))) = wormNormJ 1 e1 := by
            unfold wormSize; rw [wormNu_incrWorm]; rfl
          have h0 : wormSize [0] = 1 := rfl
          rw [h1, h0]
        rw [hlhs, hrhs]
        omega

/-- For every `α : E0`, `wormNorm (ω² · α) ≤ 5 * wormNorm α`. -/
theorem wormNorm_omegaSqMul_le (α : E0) :
    wormNorm (omegaSqMul α) ≤ 5 * wormNorm α :=
  wormNorm_rawOmegaSqMul_le α.val α.property

/-- For `α ≠ 0` and `s ≤ 4`, `wormNorm (ω² · α + ω · s) ≤ 5 * wormNorm α + 12`. -/
theorem wormNorm_omegaSqMul_add_omegaMul_le {α : E0} (hα : α ≠ 0) {s : Nat} (hs : s ≤ 4) :
    wormNorm (omegaSqMul α + omegaMul s) ≤ 5 * wormNorm α + 12 := by
  have hlim : (omegaSqMul α).isLimit = true := omegaSqMul_isLimit hα
  have hnorm : IsNormalAdd (omegaSqMul α) (omegaMul s) := omegaSqMul_normal_omegaMul α s
  rw [wormNorm_add_omegaMul hlim s hnorm]
  have h5 := wormNorm_omegaSqMul_le α
  omega

end BeeperPA.Worm


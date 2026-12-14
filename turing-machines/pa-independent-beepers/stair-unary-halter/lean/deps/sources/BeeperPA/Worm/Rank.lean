import BeeperPA.Worm.OrdinalExtra
import BeeperPA.Worm.Process

/-!
# Worm Ordinals `< ε₀` and Theorem 1 (Every Battle Terminates & Infinite Beeping)

Formalizes §4 of Kapila (`hexagon:2611.00281v1`):
- Block decomposition `headBlock`, `tailBlocks`, `blocks`
- Worm ordinal assignments `o : Worm → E0`, `theta : Worm → E0`, `ord : Worm → E0`
- Lemmas 4.0–4.4 (`ord (cand Y n) < ord Y` and `o (cand Y n) < o Y` for stripped `Y`)
- Theorem 1 (`worm_battle_terminates`, `worm_beeps_infinitely`, computable `battleLen` & `battlePhi`,
  and exact beep-epoch indexing `beepStepIdx` / `beepZeroLen`).
-/

set_option autoImplicit false

namespace BeeperPA.Worm

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm.OrdinalExtra

/-! ## 1. Zero-Delimited Block Decomposition -/

/-- First zero-free block `A_0` of `W = A_0 0 A_1 0 ... 0 A_m`. -/
def headBlock : Worm → Worm
  | [] => []
  | 0 :: _ => []
  | (k + 1) :: xs => (k + 1) :: headBlock xs

/-- Remaining zero-free blocks `[A_1, ..., A_m]` after each `0` in `W`. -/
def tailBlocks : Worm → List Worm
  | [] => []
  | 0 :: xs => headBlock xs :: tailBlocks xs
  | (_ + 1) :: xs => tailBlocks xs

/-- All zero-free blocks `A_0 :: [A_1, ..., A_m]` of `W`. -/
def blocks (W : Worm) : List Worm :=
  headBlock W :: tailBlocks W

@[simp] theorem headBlock_nil : headBlock [] = [] := rfl
@[simp] theorem tailBlocks_nil : tailBlocks [] = [] := rfl
@[simp] theorem blocks_nil : blocks [] = [[]] := rfl

@[simp] theorem headBlock_zero_cons (xs : Worm) : headBlock (0 :: xs) = [] := rfl
@[simp] theorem tailBlocks_zero_cons (xs : Worm) : tailBlocks (0 :: xs) = blocks xs := rfl
@[simp] theorem blocks_zero_cons (xs : Worm) : blocks (0 :: xs) = [] :: blocks xs := rfl

theorem headBlock_isZeroFree : (W : Worm) → isZeroFree (headBlock W) = true
  | [] => rfl
  | 0 :: _ => rfl
  | (k + 1) :: xs => by simp [headBlock, isZeroFree, headBlock_isZeroFree xs]

theorem tailBlocks_isZeroFree : (W : Worm) → ∀ B ∈ tailBlocks W, isZeroFree B = true
  | [], _, h => nomatch h
  | 0 :: xs, B, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact headBlock_isZeroFree xs
    · exact tailBlocks_isZeroFree xs B hmem
  | (_ + 1) :: xs, B, h => tailBlocks_isZeroFree xs B h

theorem blocks_isZeroFree (W : Worm) : ∀ B ∈ blocks W, isZeroFree B = true := by
  intro B h
  rcases List.mem_cons.mp h with rfl | hmem
  · exact headBlock_isZeroFree W
  · exact tailBlocks_isZeroFree W B hmem

theorem headBlock_mem_sub : {W : Worm} → {x : Nat} → x ∈ headBlock W → x ∈ W
  | [], _, h => nomatch h
  | 0 :: _, _, h => nomatch h
  | (k + 1) :: xs, x, h => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .head xs
    · exact .tail (k + 1) (headBlock_mem_sub hmem)

theorem tailBlocks_mem_sub : {W : Worm} → {B : Worm} → B ∈ tailBlocks W → ∀ x ∈ B, x ∈ W
  | [], _, h, _, _ => nomatch h
  | 0 :: xs, B, h, x, hx => by
    rcases List.mem_cons.mp h with rfl | hmem
    · exact .tail 0 (headBlock_mem_sub hx)
    · exact .tail 0 (tailBlocks_mem_sub hmem x hx)
  | (k + 1) :: xs, B, h, x, hx => .tail (k + 1) (@tailBlocks_mem_sub xs B h x hx)

theorem blocks_maxLetter_le (W : Worm) {B : Worm} (hB : B ∈ blocks W) :
    maxLetter B ≤ maxLetter W := by
  have hsub : ∀ x ∈ B, x ∈ W := by
    rcases List.mem_cons.mp hB with rfl | hmem
    · intro x hx; exact headBlock_mem_sub hx
    · exact tailBlocks_mem_sub hmem
  clear hB
  induction B with
  | nil => exact Nat.zero_le _
  | cons b bs ih =>
    have hb : b ≤ maxLetter W := mem_le_maxLetter (hsub b (.head bs))
    have hbs : maxLetter bs ≤ maxLetter W := ih (fun x hx => hsub x (.tail b hx))
    exact Nat.max_le.mpr ⟨hb, hbs⟩

theorem headBlock_of_isZeroFree : (A : Worm) → isZeroFree A = true → headBlock A = A
  | [], _ => rfl
  | 0 :: _, h => nomatch h
  | (k + 1) :: xs, h => by
    simp only [isZeroFree, Bool.and_eq_true] at h
    simp [headBlock, headBlock_of_isZeroFree xs h.2]

theorem tailBlocks_of_isZeroFree : (A : Worm) → isZeroFree A = true → tailBlocks A = []
  | [], _ => rfl
  | 0 :: _, h => nomatch h
  | (_ + 1) :: xs, h => by
    simp only [isZeroFree, Bool.and_eq_true] at h
    exact tailBlocks_of_isZeroFree xs h.2

theorem blocks_of_isZeroFree {A : Worm} (hA : isZeroFree A = true) : blocks A = [A] := by
  simp [blocks, headBlock_of_isZeroFree A hA, tailBlocks_of_isZeroFree A hA]

theorem cons_ne_nil_worm (x : Nat) (xs : Worm) : x :: xs ≠ [] :=
  fun h => nomatch h

theorem append_singleton_ne_nil (W : Worm) (x : Nat) : W ++ [x] ≠ [] := by
  cases W <;> intro h <;> nomatch h

theorem replicate_zero_succ_snoc : (z : Nat) →
    List.replicate (z + 1) 0 = List.replicate z 0 ++ [0]
  | 0 => rfl
  | m + 1 =>
    calc List.replicate (m + 2) 0
      _ = 0 :: List.replicate (m + 1) 0 := rfl
      _ = 0 :: (List.replicate m 0 ++ [0]) := by rw [replicate_zero_succ_snoc m]
      _ = List.replicate (m + 1) 0 ++ [0] := rfl

theorem headBlock_append_zero : (U Y : Worm) → headBlock (U ++ [0] ++ Y) = headBlock U
  | [], _ => rfl
  | 0 :: _, _ => rfl
  | (k + 1) :: us, Y => by
    simp only [List.cons_append, headBlock]
    rw [headBlock_append_zero us Y]

theorem tailBlocks_append_zero : (U Y : Worm) →
    tailBlocks (U ++ [0] ++ Y) = tailBlocks U ++ blocks Y
  | [], Y => rfl
  | 0 :: us, Y => by
    change headBlock (us ++ [0] ++ Y) :: tailBlocks (us ++ [0] ++ Y) =
           headBlock us :: (tailBlocks us ++ blocks Y)
    rw [headBlock_append_zero us Y, tailBlocks_append_zero us Y]
  | (_ + 1) :: us, Y => by
    change tailBlocks (us ++ [0] ++ Y) = tailBlocks us ++ blocks Y
    exact tailBlocks_append_zero us Y

theorem blocks_append_zero (U Y : Worm) :
    blocks (U ++ [0] ++ Y) = blocks U ++ blocks Y := by
  simp only [blocks, headBlock_append_zero, tailBlocks_append_zero, List.cons_append]

/-- Every worm is either zero-free or decomposes at its last `0` as `P ++ [0] ++ D` (`D` zero-free). -/
theorem zero_decomp : (W : Worm) →
    isZeroFree W = true ∨ ∃ P D : Worm, isZeroFree D = true ∧ W = P ++ [0] ++ D
  | [] => .inl rfl
  | 0 :: xs => by
    rcases zero_decomp xs with hzf | ⟨P, D, hD, hxs⟩
    · exact .inr ⟨[], xs, hzf, rfl⟩
    · exact .inr ⟨0 :: P, D, hD, by simp [hxs]⟩
  | (k + 1) :: xs => by
    rcases zero_decomp xs with hzf | ⟨P, D, hD, hxs⟩
    · exact .inl (by simp [isZeroFree, hzf])
    · exact .inr ⟨(k + 1) :: P, D, hD, by simp [hxs]⟩

/-! ## 2. Worm Ordinals `o`, `theta`, `ord` (§4.1) -/

/-- Fuel-indexed recursion for `o W`, primitive-recursive in `fuel ≥ maxLetter W`. -/
def oAux : Nat → Worm → E0
  | 0, W => ofNat (tailBlocks W).length
  | fuel + 1, W =>
    let bTerm (B : Worm) : E0 :=
      if B.isEmpty then 1 else omegaPow (oAux fuel (decrWorm B))
    let init : E0 :=
      if (headBlock W).isEmpty then 0 else bTerm (headBlock W)
    (tailBlocks W).foldl (fun acc B => acc + bTerm B) init

theorem foldl_add_shift (f : Worm → E0) : (Bs : List Worm) → (init : E0) →
    Bs.foldl (fun acc B => acc + f B) init =
    init + Bs.foldl (fun acc B => acc + f B) 0
  | [], init => (add_zero init).symm
  | B :: rest, init => by
    simp only [List.foldl_cons, zero_add]
    rw [foldl_add_shift f rest (init + f B), foldl_add_shift f rest (f B), add_assoc]

theorem foldl_add_append (f : Worm → E0) (Bs1 Bs2 : List Worm) (init : E0) :
    (Bs1 ++ Bs2).foldl (fun acc B => acc + f B) init =
    Bs1.foldl (fun acc B => acc + f B) init + Bs2.foldl (fun acc B => acc + f B) 0 := by
  rw [List.foldl_append, foldl_add_shift f Bs2]

theorem foldl_ones_eq_ofNat : (Bs : List Worm) → (∀ B ∈ Bs, B = []) → (f : Worm → E0) →
    f [] = 1 → Bs.foldl (fun acc B => acc + f B) 0 = ofNat Bs.length
  | [], _, _, _ => rfl
  | B :: rest, hBs, f, hf => by
    have hB : B = [] := hBs B (.head rest)
    subst hB
    simp only [List.foldl_cons, zero_add, hf, List.length_cons]
    rw [foldl_add_shift f rest 1, foldl_ones_eq_ofNat rest (fun C hC => hBs C (.tail [] hC)) f hf]
    -- Need 1 + ofNat rest.length = ofNat (rest.length + 1)!
    have : (1 : E0) = ofNat 1 := rfl
    rw [this, ← ofNat_add, Nat.add_comm]

theorem blocks_eq_nil_of_maxLetter_zero {W : Worm} (hm : maxLetter W = 0) :
    headBlock W = [] ∧ ∀ B ∈ tailBlocks W, B = [] := by
  have hB0 : ∀ B ∈ blocks W, B = [] := by
    intro B hmem
    have hle : maxLetter B ≤ 0 := by rw [← hm]; exact blocks_maxLetter_le W hmem
    have hzf : isZeroFree B = true := blocks_isZeroFree W B hmem
    cases B with
    | nil => rfl
    | cons b bs =>
      simp only [isZeroFree, Bool.and_eq_true, bne_iff_ne] at hzf
      have hb : b ≤ maxLetter (b :: bs) := mem_le_maxLetter (.head bs)
      omega
  exact ⟨hB0 (headBlock W) (.head _), fun B h => hB0 B (.tail _ h)⟩

theorem oAux_irrel : (f1 f2 : Nat) → (W : Worm) →
    maxLetter W ≤ f1 → maxLetter W ≤ f2 → oAux f1 W = oAux f2 W
  | 0, 0, _, _, _ => rfl
  | 0, k + 1, W, h1, _ => by
    have hm : maxLetter W = 0 := by omega
    obtain ⟨hhd, htl⟩ := blocks_eq_nil_of_maxLetter_zero hm
    dsimp only [oAux]
    rw [hhd]
    simp only [List.isEmpty_nil, ↓reduceIte]
    symm
    exact foldl_ones_eq_ofNat (tailBlocks W) htl _ rfl
  | k + 1, 0, W, _, h2 => (oAux_irrel 0 (k + 1) W h2 (by omega)).symm
  | k1 + 1, k2 + 1, W, h1, h2 => by
    dsimp only [oAux]
    have hb_eq : ∀ B ∈ blocks W,
        (if B.isEmpty then (1 : E0) else omegaPow (oAux k1 (decrWorm B))) =
        (if B.isEmpty then (1 : E0) else omegaPow (oAux k2 (decrWorm B))) := by
      intro B hmem
      cases B with
      | nil => rfl
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hzf : isZeroFree (b :: bs) = true := blocks_isZeroFree W (b :: bs) hmem
        have hlt1 : maxLetter (decrWorm (b :: bs)) < maxLetter (b :: bs) :=
          maxLetter_decrWorm_lt (fun h => nomatch h) hzf
        have hltW : maxLetter (b :: bs) ≤ maxLetter W := blocks_maxLetter_le W hmem
        congr 1
        exact oAux_irrel k1 k2 (decrWorm (b :: bs)) (by omega) (by omega)
    have hinit :
        (if (headBlock W).isEmpty then (0 : E0) else if (headBlock W).isEmpty then 1 else omegaPow (oAux k1 (decrWorm (headBlock W)))) =
        (if (headBlock W).isEmpty then (0 : E0) else if (headBlock W).isEmpty then 1 else omegaPow (oAux k2 (decrWorm (headBlock W)))) := by
      by_cases h : (headBlock W).isEmpty = true
      · simp [h]
      · simp only [h, Bool.false_eq_true, ↓reduceIte]
        have := hb_eq (headBlock W) (.head _)
        simpa [h] using this
    rw [hinit]
    have hfold : ∀ (Bs : List Worm) (init : E0), (∀ B ∈ Bs, B ∈ blocks W) →
        Bs.foldl (fun acc B => acc + if B.isEmpty then 1 else omegaPow (oAux k1 (decrWorm B))) init =
        Bs.foldl (fun acc B => acc + if B.isEmpty then 1 else omegaPow (oAux k2 (decrWorm B))) init := by
      intro Bs
      induction Bs with
      | nil => intro init _; rfl
      | cons B rest ih =>
        intro init hsub
        simp only [List.foldl_cons]
        rw [hb_eq B (hsub B (.head rest))]
        exact ih _ (fun C hC => hsub C (.tail B hC))
    exact hfold (tailBlocks W) _ (fun B hB => .tail _ hB)

/-- Worm ordinal `o(W) < ε₀` (§4.1). -/
def o (W : Worm) : E0 :=
  oAux (maxLetter W) W

/-- Block exponent `θ(A) = o(A - 1)` (§4.1). -/
def theta (A : Worm) : E0 :=
  o (decrWorm A)

/-- Full worm ordinal `ord(X) = o(0 :: X)` (§4.1). -/
def ord (X : Worm) : E0 :=
  o (0 :: X)

@[simp] theorem o_nil : o [] = 0 := rfl
@[simp] theorem theta_nil : theta [] = 0 := rfl
@[simp] theorem ord_nil : ord [] = 1 := rfl

theorem o_eq (W : Worm) :
    o W = (tailBlocks W).foldl (fun acc B => acc + omegaPow (theta B))
            (if (headBlock W).isEmpty then 0 else omegaPow (theta (headBlock W))) := by
  have heq : o W = oAux (maxLetter W + 1) W :=
    oAux_irrel (maxLetter W) (maxLetter W + 1) W (Nat.le_refl _) (Nat.le_succ _)
  rw [heq]
  dsimp only [oAux]
  have hb : ∀ B ∈ blocks W,
      (if B.isEmpty then (1 : E0) else omegaPow (oAux (maxLetter W) (decrWorm B))) =
      omegaPow (theta B) := by
    intro B hmem
    cases B with
    | nil => rfl
    | cons b bs =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, theta, o]
      have hzf : isZeroFree (b :: bs) = true := blocks_isZeroFree W (b :: bs) hmem
      have hlt1 := maxLetter_decrWorm_lt (cons_ne_nil_worm b bs) hzf
      have hlt2 := blocks_maxLetter_le W hmem
      congr 1
      exact oAux_irrel (maxLetter W) (maxLetter (decrWorm (b :: bs))) _ (by omega) (Nat.le_refl _)
  have hinit :
      (if (headBlock W).isEmpty then (0 : E0)
       else if (headBlock W).isEmpty then 1 else omegaPow (oAux (maxLetter W) (decrWorm (headBlock W)))) =
      (if (headBlock W).isEmpty then 0 else omegaPow (theta (headBlock W))) := by
    by_cases h : (headBlock W).isEmpty = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have := hb (headBlock W) (.head _)
      simpa [h] using this
  rw [hinit]
  have hfold : ∀ (Bs : List Worm) (init : E0), (∀ B ∈ Bs, B ∈ blocks W) →
      Bs.foldl (fun acc B => acc + if B.isEmpty then 1 else omegaPow (oAux (maxLetter W) (decrWorm B))) init =
      Bs.foldl (fun acc B => acc + omegaPow (theta B)) init := by
    intro Bs
    induction Bs with
    | nil => intro init _; rfl
    | cons B rest ih =>
      intro init hsub
      simp only [List.foldl_cons]
      rw [hb B (hsub B (.head rest))]
      exact ih _ (fun C hC => hsub C (.tail B hC))
  exact hfold (tailBlocks W) _ (fun B hB => .tail _ hB)

theorem ord_eq (X : Worm) :
    ord X = (blocks X).foldl (fun acc B => acc + omegaPow (theta B)) 0 := by
  unfold ord
  rw [o_eq (0 :: X)]
  rfl

/-! ## 3. Lemma 4.0: Basic Facts about `o`, `theta`, and `ord` -/

/-- Lemma 4.0(ii): `ord (A ++ [0] ++ Y) = ord A + ord Y` and `o (A ++ [0] ++ Y) = o A + ord Y`. -/
theorem ord_append_zero (A Y : Worm) : ord (A ++ [0] ++ Y) = ord A + ord Y := by
  rw [ord_eq, blocks_append_zero, foldl_add_append, ← ord_eq, ← ord_eq]

theorem o_append_zero (A Y : Worm) : o (A ++ [0] ++ Y) = o A + ord Y := by
  rw [o_eq (A ++ [0] ++ Y), headBlock_append_zero, tailBlocks_append_zero,
      foldl_add_append, ← o_eq A, ← ord_eq Y]

/-- Lemma 4.0(i): Appending trailing zeros adds finite units. -/
@[simp] theorem o_snoc_zero (W : Worm) : o (W ++ [0]) = o W + 1 := by
  simpa using o_append_zero W []

@[simp] theorem ord_snoc_zero (X : Worm) : ord (X ++ [0]) = ord X + 1 := by
  simpa using ord_append_zero X []

theorem o_append_replicate_zero (W : Worm) : (z : Nat) →
    o (W ++ List.replicate z 0) = o W + ofNat z
  | 0 => by simp [ofNat]
  | z + 1 => by
    rw [replicate_zero_succ_snoc z, ← List.append_assoc, o_snoc_zero,
        o_append_replicate_zero W z, ofNat, add_assoc]

theorem ord_append_replicate_zero (X : Worm) : (z : Nat) →
    ord (X ++ List.replicate z 0) = ord X + ofNat z
  | 0 => by simp [ofNat]
  | z + 1 => by
    rw [replicate_zero_succ_snoc z, ← List.append_assoc, ord_snoc_zero,
        ord_append_replicate_zero X z, ofNat, add_assoc]

@[simp] theorem o_replicate_zero (z : Nat) : o (List.replicate z 0) = ofNat z := by
  simpa using o_append_replicate_zero [] z

@[simp] theorem ord_replicate_zero (z : Nat) : ord (List.replicate z 0) = 1 + ofNat z := by
  simpa using ord_append_replicate_zero [] z

/-- Lemma 4.0(iii): `o W ≤ ord W`, with equality when `W` starts with a nonzero letter. -/
theorem o_eq_ord_of_cons_pos (k : Nat) (xs : Worm) : o ((k + 1) :: xs) = ord ((k + 1) :: xs) := by
  rw [o_eq, ord_eq, blocks]
  have hemp : (headBlock ((k + 1) :: xs)).isEmpty = false := rfl
  simp [hemp]

theorem o_le_ord (W : Worm) : o W ≤ ord W := by
  cases W with
  | nil => exact le_of_lt (omegaPow_pos 0)
  | cons x xs =>
    cases x with
    | zero =>
      rw [o_eq (0 :: xs), ord_eq (0 :: xs)]
      simp only [headBlock_zero_cons, List.isEmpty_nil, ↓reduceIte, tailBlocks_zero_cons,
                 blocks_zero_cons, List.foldl_cons, zero_add, theta_nil]
      rw [foldl_add_shift _ (blocks xs) (omegaPow 0)]
      exact le_add_left _ _
    | succ k =>
      rw [o_eq_ord_of_cons_pos]
      exact le_refl _

theorem o_pos_of_ne_nil : {W : Worm} → W ≠ [] → (0 : E0) < o W
  | [], hne => absurd rfl hne
  | 0 :: xs, _ => by
    rw [o_eq (0 :: xs)]
    simp only [headBlock_zero_cons, List.isEmpty_nil, ↓reduceIte, tailBlocks_zero_cons,
               blocks, List.foldl_cons, zero_add]
    rw [foldl_add_shift]
    exact lt_of_lt_of_le (omegaPow_pos _) (le_add_right _ _)
  | (k + 1) :: xs, _ => by
    rw [o_eq ((k + 1) :: xs)]
    have hemp : (headBlock ((k + 1) :: xs)).isEmpty = false := rfl
    rw [if_neg (by simp [hemp]), foldl_add_shift]
    exact lt_of_lt_of_le (omegaPow_pos _) (le_add_right _ _)

/-- Lemma 4.0(iv): Nonempty zero-free `Y` has `ord Y = o Y = ω^{θ(Y)} ≥ ω` (limit!). -/
theorem o_and_ord_of_isZeroFree {Y : Worm} (hne : Y ≠ []) (hzf : isZeroFree Y = true) :
    o Y = omegaPow (theta Y) ∧ ord Y = omegaPow (theta Y) ∧
    (1 : E0) ≤ theta Y ∧ omega ≤ ord Y ∧ (ord Y).isLimit = true := by
  have hemp : Y.isEmpty = false := by cases Y with | nil => exact absurd rfl hne | cons _ _ => rfl
  have ho : o Y = omegaPow (theta Y) := by
    rw [o_eq Y, headBlock_of_isZeroFree Y hzf, tailBlocks_of_isZeroFree Y hzf]
    simp [hemp]
  have hord : ord Y = omegaPow (theta Y) := by
    rw [ord_eq Y, blocks_of_isZeroFree hzf]
    simp
  have hdec_ne : decrWorm Y ≠ [] := by
    cases Y with | nil => exact absurd rfl hne | cons _ _ => intro h; nomatch h
  have hθ_pos : (0 : E0) < theta Y := o_pos_of_ne_nil hdec_ne
  have h1_le : (1 : E0) ≤ theta Y := by
    have := succ_le_of_lt hθ_pos
    rwa [zero_add] at this
  have hom_le : omega ≤ ord Y := by
    rw [hord]; exact omegaPow_le_iff.mpr h1_le
  have hlim : (ord Y).isLimit = true := by
    rw [hord]; exact isLimit_omegaPow_of_ne_zero (ne_of_gt hθ_pos)
  exact ⟨ho, hord, h1_le, hom_le, hlim⟩

/-- Lemma 4.0(v): `o [k] = tau (k + 1)` for all `k ≥ 0`, and `ord [k] = tau (k + 1)` for `k ≥ 1`. -/
theorem o_singleton : (k : Nat) → o [k] = tau (k + 1)
  | 0 => by
    change oAux 0 [0] = omegaPow 0
    rfl
  | k + 1 => by
    have hzf : isZeroFree [k + 1] = true := rfl
    rw [(o_and_ord_of_isZeroFree (cons_ne_nil_worm (k + 1) []) hzf).1]
    simp only [theta, decrWorm_cons, Nat.add_sub_cancel, decrWorm_nil, o_singleton k, tau_succ]

theorem ord_singleton_pos {k : Nat} (hk : 1 ≤ k) : ord [k] = tau (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 m, ← o_eq_ord_of_cons_pos m [], o_singleton]

/-! ## 4. Monotonicity Lemmas 4.1–4.3 and Ordinal Descent Lemma 4.4 -/

theorem isZeroFree_snoc_succ {W : Worm} (hW : isZeroFree W = true) (k : Nat) :
    isZeroFree (W ++ [k + 1]) = true := by
  rw [isZeroFree_append, hW]
  simp [isZeroFree]

/-- Lemma 4.1: Appending any letter strictly raises `o` and `ord`. -/
theorem o_lt_append_letter : (a : Nat) → (W : Worm) → o W < o (W ++ [a])
  | 0, W => by
    rw [o_snoc_zero]
    exact lt_add_of_pos_right (o W) (omegaPow_pos 0)
  | b + 1, W => by
    rcases zero_decomp W with hzf | ⟨P, D, hD, rfl⟩
    · cases W with
      | nil =>
        simp only [List.nil_append, o_nil]
        exact o_pos_of_ne_nil (cons_ne_nil_worm (b + 1) [])
      | cons w ws =>
        have hzf2 : isZeroFree ((w :: ws) ++ [b + 1]) = true := isZeroFree_snoc_succ hzf b
        rw [(o_and_ord_of_isZeroFree (cons_ne_nil_worm w ws) hzf).1,
            (o_and_ord_of_isZeroFree (append_singleton_ne_nil (w :: ws) (b + 1)) hzf2).1]
        apply omegaPow_strictMono
        unfold theta
        rw [decrWorm_append]
        simp only [decrWorm_cons, Nat.add_sub_cancel, decrWorm_nil]
        exact o_lt_append_letter b (decrWorm (w :: ws))
    · have hsep : P ++ [0] ++ D ++ [b + 1] = P ++ [0] ++ (D ++ [b + 1]) := by
        simp [List.append_assoc]
      rw [hsep, o_append_zero, o_append_zero]
      apply add_lt_add_left _ (o P)
      have hzf2 : isZeroFree (D ++ [b + 1]) = true := isZeroFree_snoc_succ hD b
      cases D with
      | nil =>
        simp only [List.nil_append, ord_nil]
        simp only [List.nil_append] at hzf2
        obtain ⟨_, _, _, hom_le, _⟩ := o_and_ord_of_isZeroFree (cons_ne_nil_worm (b + 1) []) hzf2
        exact lt_of_lt_of_le (ofNat_lt_omega 1) hom_le
      | cons d ds =>
        rw [(o_and_ord_of_isZeroFree (cons_ne_nil_worm d ds) hD).2.1,
            (o_and_ord_of_isZeroFree (append_singleton_ne_nil (d :: ds) (b + 1)) hzf2).2.1]
        apply omegaPow_strictMono
        unfold theta
        rw [decrWorm_append]
        simp only [decrWorm_cons, Nat.add_sub_cancel, decrWorm_nil]
        exact o_lt_append_letter b (decrWorm (d :: ds))

theorem ord_lt_append_letter (a : Nat) (X : Worm) : ord X < ord (X ++ [a]) :=
  o_lt_append_letter a (0 :: X)

theorem o_le_of_prefix (U : Worm) : (V : Worm) → o U ≤ o (U ++ V)
  | [] => by simp; exact le_refl _
  | v :: vs => by
    have hcons : U ++ (v :: vs) = (U ++ [v]) ++ vs := by simp
    rw [hcons]
    exact le_trans (le_of_lt (o_lt_append_letter v U)) (o_le_of_prefix (U ++ [v]) vs)

theorem o_lt_of_proper_prefix (U : Worm) {V : Worm} (hV : V ≠ []) : o U < o (U ++ V) := by
  cases V with
  | nil => exact absurd rfl hV
  | cons v vs =>
    have hcons : U ++ (v :: vs) = (U ++ [v]) ++ vs := by simp
    rw [hcons]
    exact lt_of_lt_of_le (o_lt_append_letter v U) (o_le_of_prefix (U ++ [v]) vs)

/-- Lemma 4.2: Lowering the last letter strictly lowers `o` and `ord`. -/
theorem o_lt_snoc_succ : (b : Nat) → (W : Worm) → o (W ++ [b]) < o (W ++ [b + 1])
  | 0, W => by
    rcases zero_decomp W with hzf | ⟨P, D, hD, rfl⟩
    · cases W with
      | nil =>
        simp only [List.nil_append, o_singleton]
        exact tau_strictMono (by decide : 1 < 2)
      | cons w ws =>
        have hzf1 : isZeroFree ((w :: ws) ++ [1]) = true := isZeroFree_snoc_succ hzf 0
        rw [o_snoc_zero, (o_and_ord_of_isZeroFree (cons_ne_nil_worm w ws) hzf).1,
            (o_and_ord_of_isZeroFree (append_singleton_ne_nil (w :: ws) 1) hzf1).1]
        have hθ1 : theta ((w :: ws) ++ [1]) = theta (w :: ws) + 1 := by
          unfold theta; rw [decrWorm_append]; exact o_snoc_zero (decrWorm (w :: ws))
        rw [hθ1]
        apply add_lt_omegaPow
        · exact omegaPow_strictMono (lt_add_of_pos_right _ (omegaPow_pos 0))
        · exact omegaPow_strictMono (lt_of_le_of_lt (zero_le _) (lt_add_of_pos_right _ (omegaPow_pos 0)))
    · have hsep0 : P ++ [0] ++ D ++ [0] = P ++ [0] ++ (D ++ [0]) := by simp [List.append_assoc]
      have hsep1 : P ++ [0] ++ D ++ [1] = P ++ [0] ++ (D ++ [1]) := by simp [List.append_assoc]
      rw [hsep0, hsep1, o_append_zero, o_append_zero]
      apply add_lt_add_left _ (o P)
      cases D with
      | nil =>
        rw [ord_snoc_zero, ord_nil]
        simp only [List.nil_append, ord_singleton_pos (Nat.le_refl 1)]
        exact ofNat_lt_omega 2
      | cons d ds =>
        have hzf1 : isZeroFree ((d :: ds) ++ [1]) = true := isZeroFree_snoc_succ hD 0
        rw [ord_snoc_zero, (o_and_ord_of_isZeroFree (cons_ne_nil_worm d ds) hD).2.1,
            (o_and_ord_of_isZeroFree (append_singleton_ne_nil (d :: ds) 1) hzf1).2.1]
        have hθ1 : theta ((d :: ds) ++ [1]) = theta (d :: ds) + 1 := by
          unfold theta; rw [decrWorm_append]; exact o_snoc_zero (decrWorm (d :: ds))
        rw [hθ1]
        apply add_lt_omegaPow
        · exact omegaPow_strictMono (lt_add_of_pos_right _ (omegaPow_pos 0))
        · exact omegaPow_strictMono (lt_of_le_of_lt (zero_le _) (lt_add_of_pos_right _ (omegaPow_pos 0)))
  | b + 1, W => by
    rcases zero_decomp W with hzf | ⟨P, D, hD, rfl⟩
    · have hzf1 : isZeroFree (W ++ [b + 1]) = true := isZeroFree_snoc_succ hzf b
      have hzf2 : isZeroFree (W ++ [b + 2]) = true := isZeroFree_snoc_succ hzf (b + 1)
      rw [(o_and_ord_of_isZeroFree (append_singleton_ne_nil W (b + 1)) hzf1).1,
          (o_and_ord_of_isZeroFree (append_singleton_ne_nil W (b + 2)) hzf2).1]
      apply omegaPow_strictMono
      unfold theta
      rw [decrWorm_append, decrWorm_append]
      simp only [decrWorm_cons, Nat.add_sub_cancel, decrWorm_nil]
      exact o_lt_snoc_succ b (decrWorm W)
    · have hsep1 : P ++ [0] ++ D ++ [b + 1] = P ++ [0] ++ (D ++ [b + 1]) := by simp [List.append_assoc]
      have hsep2 : P ++ [0] ++ D ++ [b + 2] = P ++ [0] ++ (D ++ [b + 2]) := by simp [List.append_assoc]
      rw [hsep1, hsep2, o_append_zero, o_append_zero]
      apply add_lt_add_left _ (o P)
      have hzf1 : isZeroFree (D ++ [b + 1]) = true := isZeroFree_snoc_succ hD b
      have hzf2 : isZeroFree (D ++ [b + 2]) = true := isZeroFree_snoc_succ hD (b + 1)
      rw [(o_and_ord_of_isZeroFree (append_singleton_ne_nil D (b + 1)) hzf1).2.1,
          (o_and_ord_of_isZeroFree (append_singleton_ne_nil D (b + 2)) hzf2).2.1]
      apply omegaPow_strictMono
      unfold theta
      rw [decrWorm_append, decrWorm_append]
      simp only [decrWorm_cons, Nat.add_sub_cancel, decrWorm_nil]
      exact o_lt_snoc_succ b (decrWorm D)

theorem o_lt_snoc_of_lt (W : Worm) {u a : Nat} (h : u < a) :
    o (W ++ [u]) < o (W ++ [a]) := by
  induction h with
  | refl => exact o_lt_snoc_succ u W
  | @step m _ ih => exact lt_trans ih (o_lt_snoc_succ m W)

theorem snoc_decomp : (Y : Worm) → Y ≠ [] →
    ∃ init : Worm, Y = init ++ [lastVal Y] ∧ wormPred Y = init ++ [lastVal Y - 1]
  | [], hne => absurd rfl hne
  | [c], _ => ⟨[], rfl, rfl⟩
  | x :: y :: ys, _ => by
    obtain ⟨init, hy, hwp⟩ := snoc_decomp (y :: ys) (fun h => nomatch h)
    refine ⟨x :: init, ?_, ?_⟩
    · change x :: y :: ys = x :: (init ++ [lastVal (y :: ys)])
      rw [← hy]
    · change x :: wormPred (y :: ys) = x :: (init ++ [lastVal (y :: ys) - 1])
      rw [← hwp]

theorem o_wormPred_lt {Y : Worm} (hY : isStripped Y = true) :
    o (wormPred Y) < o Y ∧ ord (wormPred Y) < ord Y := by
  obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY
  obtain ⟨init, hYeq, hWPeq⟩ := snoc_decomp Y hne
  let c := lastVal Y
  have hc : lastVal Y = c := rfl
  rw [hc] at hYeq hWPeq hlast
  have hlt : c - 1 < c := by omega
  refine ⟨?_, ?_⟩
  · rw [hWPeq, hYeq]; exact o_lt_snoc_of_lt init hlt
  · unfold ord
    have h1 : (0 :: wormPred Y) = (0 :: init) ++ [c - 1] := by
      rw [hWPeq]; rfl
    have h2 : (0 :: Y) = (0 :: init) ++ [c] := by
      rw [hYeq]; rfl
    rw [h1, h2]
    exact o_lt_snoc_of_lt (0 :: init) hlt

/-! ### Helper for Case `lastVal A = 1` in Lemma 4.4 -/

theorem foldl_lt_omegaPow {θ : E0} : (Bs : List Worm) → {init : E0} →
    init < omegaPow θ → (∀ B ∈ Bs, theta B < θ) →
    Bs.foldl (fun acc B => acc + omegaPow (theta B)) init < omegaPow θ
  | [], _, hinit, _ => hinit
  | B :: rest, init, hinit, hBs => by
    simp only [List.foldl_cons]
    have hB : omegaPow (theta B) < omegaPow θ := omegaPow_strictMono (hBs B (.head rest))
    exact foldl_lt_omegaPow rest (add_lt_omegaPow hinit hB) (fun C hC => hBs C (.tail B hC))

theorem take_succ_eq_snoc : (A : Worm) → {k : Nat} → k < A.length →
    A.take (k + 1) = A.take k ++ [A.getD k 0]
  | [], _, hk => nomatch hk
  | a :: _, 0, _ => rfl
  | a :: as, k + 1, hk => by
    simp only [List.take_succ_cons, List.cons_append]
    congr 1
    exact take_succ_eq_snoc as (Nat.lt_of_succ_lt_succ hk)

theorem isZeroFree_take : (k : Nat) → {A : Worm} → isZeroFree A = true →
    isZeroFree (A.take k) = true
  | 0, _, _ => rfl
  | _ + 1, [], _ => rfl
  | k + 1, a :: as, hA => by
    simp only [isZeroFree, Bool.and_eq_true] at hA
    simp [List.take_succ_cons, isZeroFree, hA.1, isZeroFree_take k hA.2]

theorem decrWorm_take (k : Nat) (A : Worm) :
    decrWorm (A.take k) = (decrWorm A).take k := by
  simp [decrWorm, List.map_take]

theorem theta_prefix_snoc_le {A' : Worm} (hA' : isZeroFree A' = true)
    {k v : Nat} (hk : k < A'.length) (hv1 : 1 ≤ v) (hv : v ≤ A'.getD k 0) :
    theta (A'.take k ++ [v]) ≤ theta A' := by
  unfold theta
  rw [decrWorm_append, decrWorm_take]
  simp only [decrWorm_cons, decrWorm_nil]
  have ha_pos : 1 ≤ A'.getD k 0 := mem_pos_of_isZeroFree hA' k hk
  have h1 : o ((decrWorm A').take k ++ [v - 1]) ≤ o ((decrWorm A').take k ++ [A'.getD k 0 - 1]) := by
    rcases Nat.eq_or_lt_of_le hv with rfl | hlt
    · exact le_refl _
    · exact le_of_lt (o_lt_snoc_of_lt _ (by omega : v - 1 < A'.getD k 0 - 1))
  have hk_dec : k < (decrWorm A').length := by simpa using hk
  have htake_eq : (decrWorm A').take k ++ [A'.getD k 0 - 1] = (decrWorm A').take (k + 1) := by
    rw [take_succ_eq_snoc (decrWorm A') hk_dec, getD_decrWorm A' hk]
  rw [htake_eq] at h1
  have hsplit : decrWorm A' = (decrWorm A').take (k + 1) ++ (decrWorm A').drop (k + 1) :=
    (List.take_append_drop (k + 1) (decrWorm A')).symm
  have h2 : o ((decrWorm A').take (k + 1)) ≤ o (decrWorm A') := by
    conv => rhs; rw [hsplit]
    exact o_le_of_prefix _ _
  exact le_trans h1 h2

theorem theta_take_le {A' : Worm} {k : Nat} (_hk : k ≤ A'.length) :
    theta (A'.take k) ≤ theta A' := by
  unfold theta
  rw [decrWorm_take]
  have hsplit : decrWorm A' = (decrWorm A').take k ++ (decrWorm A').drop k :=
    (List.take_append_drop k (decrWorm A')).symm
  conv => rhs; rw [hsplit]
  exact o_le_of_prefix _ _

theorem truncStream_shift_period (L : Worm) (hL : L ≠ []) (idx : Nat) :
    (n : Nat) →
    truncStream (periodic L) (idx + L.length) n = truncStream (periodic L) idx n := by
  intro n
  have hper : ∀ j, periodic L (j + L.length) = periodic L j := by
    intro j; unfold periodic; rw [Nat.add_mod_right]
  conv => lhs; rw [truncStream]
  conv => rhs; rw [truncStream]
  rw [hper idx]
  by_cases h : n ≤ periodic L idx
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have hdec : n - (periodic L idx + 1) < n := by omega
    have hidx : idx + L.length + 1 = (idx + 1) + L.length := by omega
    rw [hidx, truncStream_shift_period L hL (idx + 1) (n - (periodic L idx + 1))]
termination_by n => n

theorem tailCand_blocks_theta_le {A' : Worm} (hA' : isZeroFree A' = true) :
    (n k : Nat) → k ≤ A'.length →
    ∀ B ∈ blocks (A'.take k ++ truncStream (periodic (A' ++ [0])) k n),
    theta B ≤ theta A' := by
  intro n k hk
  rcases Nat.eq_or_lt_of_le hk with rfl | hk_lt
  · have htake : A'.take A'.length = A' := List.take_length
    rw [htake]
    have hf0 : periodic (A' ++ [0]) A'.length = 0 := by
      unfold periodic
      have hlt : A'.length < (A' ++ [0]).length := by simp
      rw [Nat.mod_eq_of_lt hlt]
      exact getD_append_right A' [0] 0
    by_cases hn0 : n = 0
    · subst hn0
      rw [truncStream, if_pos (by omega)]
      have hbl : blocks (A' ++ [0]) = [A', []] := by
        simpa [blocks_of_isZeroFree hA'] using blocks_append_zero A' []
      rw [hbl]
      intro B hB
      rcases List.mem_cons.mp hB with rfl | hB2
      · exact le_refl _
      · rcases List.mem_cons.mp hB2 with rfl | hB3
        · rw [theta_nil]; exact zero_le _
        · nomatch hB3
    · rw [truncStream, if_neg (by omega), hf0]
      have hlen : A'.length + 1 = 0 + (A' ++ [0]).length := by simp
      rw [hlen, truncStream_shift_period (A' ++ [0]) (by simp) 0 (n - 1)]
      have happ : A' ++ (0 :: truncStream (periodic (A' ++ [0])) 0 (n - 1)) =
                  A' ++ [0] ++ truncStream (periodic (A' ++ [0])) 0 (n - 1) := by
        simp [List.append_assoc]
      rw [happ, blocks_append_zero, blocks_of_isZeroFree hA']
      intro B hB
      rcases List.mem_append.mp hB with hB1 | hB2
      · rcases List.mem_singleton.mp hB1 with rfl; exact le_refl _
      · have hdec : n - 1 < n := by omega
        have ih := tailCand_blocks_theta_le hA' (n - 1) 0 (Nat.zero_le _)
        simpa using ih B hB2
  · have hf_eq : periodic (A' ++ [0]) k = A'.getD k 0 := by
      unfold periodic
      have hlt : k < (A' ++ [0]).length := by simp; omega
      rw [Nat.mod_eq_of_lt hlt, getD_append_left A' [0] hk_lt]
    by_cases hle : n ≤ periodic (A' ++ [0]) k
    · rw [truncStream, if_pos hle]
      rw [hf_eq] at hle
      cases n with
      | zero =>
        have hzf_tk : isZeroFree (A'.take k) = true := isZeroFree_take k hA'
        have hbl : blocks (A'.take k ++ [0]) = [A'.take k, []] := by
          simpa [blocks_of_isZeroFree hzf_tk] using blocks_append_zero (A'.take k) []
        rw [hbl]
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB2
        · exact theta_take_le (Nat.le_of_lt hk_lt)
        · rcases List.mem_cons.mp hB2 with rfl | hB3
          · rw [theta_nil]; exact zero_le _
          · nomatch hB3
      | succ m =>
        have hzf_snoc : isZeroFree (A'.take k ++ [m + 1]) = true := by
          simp [isZeroFree_append, isZeroFree_take k hA', isZeroFree]
        rw [blocks_of_isZeroFree hzf_snoc]
        intro B hB
        rcases List.mem_singleton.mp hB with rfl
        exact theta_prefix_snoc_le hA' hk_lt (Nat.succ_pos m) hle
    · rw [truncStream, if_neg hle]
      have hdec : n - (periodic (A' ++ [0]) k + 1) < n := by omega
      rw [hf_eq]
      have hcons : A'.take k ++ (A'.getD k 0 :: truncStream (periodic (A' ++ [0])) (k + 1) (n - (A'.getD k 0 + 1))) =
                   A'.take (k + 1) ++ truncStream (periodic (A' ++ [0])) (k + 1) (n - (A'.getD k 0 + 1)) := by
        rw [take_succ_eq_snoc A' hk_lt, List.append_assoc]; rfl
      rw [hcons]
      exact tailCand_blocks_theta_le hA' (n - (A'.getD k 0 + 1)) (k + 1) hk_lt
termination_by n _ => n

/-- Lemma 4.4: Every candidate of a stripped worm strictly lowers both `ord` and `o`. -/
theorem ord_and_o_cand_lt_aux : (h : Nat) → ∀ (Y : Worm), maxLetter Y ≤ h →
    isStripped Y = true → ∀ (n : Nat), ord (cand Y n) < ord Y ∧ o (cand Y n) < o Y := by
  intro h
  induction h with
  | zero =>
    intro Y hm hY _
    obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY
    obtain ⟨init, hYeq, _⟩ := snoc_decomp Y hne
    let c := lastVal Y
    have hc : lastVal Y = c := rfl
    rw [hc] at hYeq hlast
    have hmem : c ∈ Y := by
      rw [hYeq]
      exact List.mem_append_right init (.head [])
    have := mem_le_maxLetter hmem
    omega
  | succ h ih =>
    intro Y hm hY n
    -- Step 1: Reduce to zero-free last block if `Y` contains `0`.
    suffices hzf_case : ∀ (A : Worm), maxLetter A ≤ h + 1 → isZeroFree A = true →
        isStripped A = true → ∀ (m : Nat), ord (cand A m) < ord A by
      rcases zero_decomp Y with hzf | ⟨P, A, hA_zf, rfl⟩
      · obtain ⟨hne, _⟩ := isStripped_iff.mp hY
        obtain ⟨hoA, hordA, _⟩ := o_and_ord_of_isZeroFree hne hzf
        have hlt_ord : ord (cand Y n) < ord Y := hzf_case Y hm hzf hY n
        refine ⟨hlt_ord, ?_⟩
        rw [hoA, ← hordA]
        exact lt_of_le_of_lt (o_le_ord _) hlt_ord
      · obtain ⟨hneY, hlastY⟩ := isStripped_iff.mp hY
        have hAne : A ≠ [] := by
          intro hnil; subst hnil
          have hlast0 : lastVal (P ++ [0]) = 0 := lastVal_append_nonempty P [0] (fun hc => nomatch hc)
          simp only [List.append_nil] at hlastY
          omega
        have hA_strip : isStripped A = true := by
          rw [isStripped_iff]
          refine ⟨hAne, ?_⟩
          rwa [lastVal_append_nonempty (P ++ [0]) A hAne] at hlastY
        have hmA : maxLetter A ≤ h + 1 := by
          apply Nat.le_trans _ hm
          -- A is headBlock of A, which is in blocks (P ++ [0] ++ A)
          have hmemA : A ∈ blocks (P ++ [0] ++ A) := by
            rw [blocks_append_zero, blocks_of_isZeroFree hA_zf]
            exact List.mem_append_right _ (.head [])
          exact blocks_maxLetter_le (P ++ [0] ++ A) hmemA
        have hltA : ord (cand A n) < ord A := hzf_case A hmA hA_zf hA_strip n
        rw [cand_prefix_intact P hA_strip n]
        refine ⟨?_, ?_⟩
        · rw [ord_append_zero, ord_append_zero]
          exact add_lt_add_left hltA (ord P)
        · rw [o_append_zero, o_append_zero]
          exact add_lt_add_left hltA (o P)
    -- Step 2: Zero-free stripped `A`.
    intro A hmA hA_zf hA_strip m
    obtain ⟨hAne, hAlast⟩ := isStripped_iff.mp hA_strip
    obtain ⟨_, hordA, h1_le_θA, _, _⟩ := o_and_ord_of_isZeroFree hAne hA_zf
    rw [hordA, ord_eq (cand A m)]
    apply foldl_lt_omegaPow (blocks (cand A m)) (omegaPow_pos (theta A))
    intro D hD
    rcases Nat.lt_or_ge (lastVal A) 2 with hc1 | hc2
    · -- Case `lastVal A = 1`:
      have hc_eq : lastVal A = 1 := by omega
      obtain ⟨A', hAeq, _⟩ := snoc_decomp A hAne
      rw [hc_eq] at hAeq
      have hA'_zf : isZeroFree A' = true := by
        rw [hAeq, isZeroFree_append] at hA_zf
        simp only [Bool.and_eq_true] at hA_zf; exact hA_zf.1
      have hθA : theta A = theta A' + 1 := by
        rw [hAeq]; simp [theta, decrWorm_append]
      rw [hθA]
      rw [hAeq] at hD
      rw [(cand_append_one hA'_zf m).1, blocks_append_zero, blocks_of_isZeroFree hA'_zf] at hD
      have hle_A' : theta D ≤ theta A' := by
        rcases List.mem_append.mp hD with hD1 | hD2
        · rcases List.mem_singleton.mp hD1 with rfl; exact le_refl _
        · have := tailCand_blocks_theta_le hA'_zf m 0 (Nat.zero_le _) D
          simpa [tailCand] using this hD2
      exact lt_of_le_of_lt hle_A' (lt_add_of_pos_right _ (omegaPow_pos 0))
    · -- Case `lastVal A ≥ 2`:
      have hdec_lt : maxLetter (decrWorm A) ≤ h := by
        have := maxLetter_decrWorm_lt hAne hA_zf
        omega
      have hdec_strip : isStripped (decrWorm A) = true := isStripped_decrWorm hAne hc2
      rcases cand_lift_dichotomy hA_zf hc2 m with ⟨k, hk⟩ | hwp0 | ⟨k, hk0⟩
      · rw [hk, blocks_of_isZeroFree (isZeroFree_incrWorm _)] at hD
        rcases List.mem_singleton.mp hD with rfl
        unfold theta
        rw [decrWorm_incrWorm]
        exact (ih (decrWorm A) hdec_lt hdec_strip k).2
      · have hwp_zf : isZeroFree (wormPred A) = true := isZeroFree_wormPred hA_zf hc2
        rw [hwp0, show blocks (wormPred A ++ [0]) = [wormPred A, []] by
              simpa [blocks_of_isZeroFree hwp_zf] using blocks_append_zero (wormPred A) []] at hD
        rcases List.mem_cons.mp hD with rfl | hD2
        · unfold theta
          rw [← wormPred_decrWorm A hA_zf hc2]
          exact (o_wormPred_lt hdec_strip).1
        · rcases List.mem_cons.mp hD2 with rfl | hD3
          · rw [theta_nil]; exact lt_of_lt_of_le (omegaPow_pos 0) h1_le_θA
          · nomatch hD3
      · rw [hk0, show blocks (incrWorm (cand (decrWorm A) k) ++ [0]) =
              [incrWorm (cand (decrWorm A) k), []] by
              simpa [blocks_of_isZeroFree (isZeroFree_incrWorm _)] using
                blocks_append_zero (incrWorm (cand (decrWorm A) k)) []] at hD
        rcases List.mem_cons.mp hD with rfl | hD2
        · unfold theta
          rw [decrWorm_incrWorm]
          exact (ih (decrWorm A) hdec_lt hdec_strip k).2
        · rcases List.mem_cons.mp hD2 with rfl | hD3
          · rw [theta_nil]; exact lt_of_lt_of_le (omegaPow_pos 0) h1_le_θA
          · nomatch hD3

theorem ord_cand_lt {Y : Worm} (hY : isStripped Y = true) (n : Nat) :
    ord (cand Y n) < ord Y :=
  (ord_and_o_cand_lt_aux (maxLetter Y) Y (Nat.le_refl _) hY n).1

theorem o_cand_lt {Y : Worm} (hY : isStripped Y = true) (n : Nat) :
    o (cand Y n) < o Y :=
  (ord_and_o_cand_lt_aux (maxLetter Y) Y (Nat.le_refl _) hY n).2

/-! ## 5. Theorem 1: Every Battle Terminates & Infinite Beeping -/

theorem ord_step_lt {Y : Worm} {z : Nat} (hY : isStripped Y = true) (n : Nat) :
    ord (cand Y n) < ord (Y ++ List.replicate z 0) := by
  rw [ord_append_replicate_zero]
  exact lt_of_lt_of_le (ord_cand_lt hY n) (le_add_right (ord Y) (ofNat z))

/-- Computable number of non-beep steps from `X` until the first all-zero worm `0^ζ`. -/
def battleLen (base stride : Nat) (X : Worm) : Nat :=
  let res := splitTrailingZeros X
  if h : res.1 = [] then 0
  else
    have hspec := splitTrailingZeros_spec X
    have hstrip : isStripped res.1 = true := by
      rcases hspec.2 with ⟨heq, _⟩ | ⟨hs, _⟩
      · exact absurd heq h
      · exact hs
    have hlt : ord (cand res.1 (stride * res.2 + base)) < ord X := by
      conv => rhs; rw [hspec.1]
      exact ord_step_lt hstrip (stride * res.2 + base)
    1 + battleLen base stride (cand res.1 (stride * res.2 + base))
termination_by ord X

/-- Computable terminal zero-run length `ζ = Φ_X(0)` reached at the end of the battle from `X`. -/
def battlePhi (base stride : Nat) (X : Worm) : Nat :=
  let res := splitTrailingZeros X
  if h : res.1 = [] then res.2
  else
    have hspec := splitTrailingZeros_spec X
    have hstrip : isStripped res.1 = true := by
      rcases hspec.2 with ⟨heq, _⟩ | ⟨hs, _⟩
      · exact absurd heq h
      · exact hs
    have hlt : ord (cand res.1 (stride * res.2 + base)) < ord X := by
      conv => rhs; rw [hspec.1]
      exact ord_step_lt hstrip (stride * res.2 + base)
    battlePhi base stride (cand res.1 (stride * res.2 + base))
termination_by ord X

theorem battleLen_and_Phi_spec (base stride restartAdd : Nat) (X : Worm) :
    let L := battleLen base stride X
    let ζ := battlePhi base stride X
    (∀ s < L, (wormStep base stride restartAdd (wormRun base stride restartAdd X s)).1 = false ∧
              isAllZero (wormRun base stride restartAdd X s) = false) ∧
    wormRun base stride restartAdd X L = List.replicate ζ 0 ∧
    wormStep base stride restartAdd (wormRun base stride restartAdd X L) = (true, [ζ + restartAdd]) := by
  have hspec := splitTrailingZeros_spec X
  rcases hsp : splitTrailingZeros X with ⟨Y, z⟩
  rw [hsp] at hspec
  by_cases hY : Y = []
  · subst hY
    have hL : battleLen base stride X = 0 := by rw [battleLen]; simp [hsp]
    have hζ : battlePhi base stride X = z := by rw [battlePhi]; simp [hsp]
    dsimp only
    rw [hL, hζ]
    refine ⟨(fun _ hs => nomatch hs), ?_, ?_⟩
    · simpa [wormRun] using hspec.1
    · simp [wormRun, wormStep, hsp]
  · have hstrip : isStripped Y = true ∧ isAllZero X = false := by
      rcases hspec.2 with ⟨heq, _⟩ | hs
      · exact absurd heq hY
      · exact hs
    have hlt : ord (cand Y (stride * z + base)) < ord X := by
      conv => rhs; rw [hspec.1]
      exact ord_step_lt hstrip.1 (stride * z + base)
    have hL : battleLen base stride X = 1 + battleLen base stride (cand Y (stride * z + base)) := by
      rw [battleLen]; simp [hsp, hY]
    have hζ : battlePhi base stride X = battlePhi base stride (cand Y (stride * z + base)) := by
      rw [battlePhi]; simp [hsp, hY]
    have hemp : Y.isEmpty = false := by cases Y with | nil => exact absurd rfl hY | cons _ _ => rfl
    have hstep0 : wormStep base stride restartAdd X = (false, cand Y (stride * z + base)) := by
      simp [wormStep, hsp, hemp]
    have hrun_shift : ∀ m, wormRun base stride restartAdd X (m + 1) =
        wormRun base stride restartAdd (cand Y (stride * z + base)) m := by
      intro m
      induction m with
      | zero => simp [wormRun, hstep0]
      | succ m ihm =>
        change (wormStep base stride restartAdd (wormRun base stride restartAdd X (m + 1))).2 =
               (wormStep base stride restartAdd (wormRun base stride restartAdd (cand Y (stride * z + base)) m)).2
        rw [ihm]
    obtain ⟨ih_pre, ih_end, ih_beep⟩ :=
      battleLen_and_Phi_spec base stride restartAdd (cand Y (stride * z + base))
    dsimp only
    rw [hL, hζ]
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      cases s with
      | zero => simp [wormRun, hstep0, hstrip.2]
      | succ m =>
        rw [hrun_shift m]
        exact ih_pre m (by omega)
    · rw [Nat.add_comm 1 _, hrun_shift]
      exact ih_end
    · rw [Nat.add_comm 1 _, hrun_shift]
      exact ih_beep
termination_by ord X

/-- **Theorem 1a (`worm_battle_terminates`)**: From any worm `X`, `wormRun` reaches a beep in finitely many steps. -/
theorem worm_battle_terminates (base stride restartAdd : Nat) (X : Worm) :
    ∃ L ζ : Nat,
      (∀ s < L, (wormStep base stride restartAdd (wormRun base stride restartAdd X s)).1 = false) ∧
      wormRun base stride restartAdd X L = List.replicate ζ 0 ∧
      wormStep base stride restartAdd (wormRun base stride restartAdd X L) = (true, [ζ + restartAdd]) := by
  have h := battleLen_and_Phi_spec base stride restartAdd X
  exact ⟨battleLen base stride X, battlePhi base stride X,
    fun s hs => (h.1 s hs).1, h.2.1, h.2.2⟩

/-- **Theorem 1b (`worm_beeps_infinitely`)**: From any initial worm `X`, the infinite worm run emits infinitely many beeps. -/
theorem worm_beeps_infinitely (base stride restartAdd : Nat) (X : Worm) :
    ∀ N : Nat, ∃ s : Nat, N ≤ s ∧
      (wormStep base stride restartAdd (wormRun base stride restartAdd X s)).1 = true := by
  intro N
  have hrun_add : ∀ a b, wormRun base stride restartAdd (wormRun base stride restartAdd X a) b =
      wormRun base stride restartAdd X (a + b) := by
    intro a b
    induction b with
    | zero => rfl
    | succ b ih => simp [wormRun, ih]
  let XN := wormRun base stride restartAdd X N
  let L := battleLen base stride XN
  have hspec := battleLen_and_Phi_spec base stride restartAdd XN
  refine ⟨N + L, Nat.le_add_right N L, ?_⟩
  rw [← hrun_add N L, hspec.2.2]

/-! ### Exact Beep Epoch Indexing (`beepStepIdx`, `beepZeroLen`) -/

/-- Exact worm-step index `s_b` of the `b`-th beep (`0`-indexed) starting from `X_0`. -/
def beepStepIdx (base stride restartAdd : Nat) (X0 : Worm) : Nat → Nat
  | 0 => battleLen base stride X0
  | b + 1 =>
    let sb := beepStepIdx base stride restartAdd X0 b
    sb + 1 + battleLen base stride (wormRun base stride restartAdd X0 (sb + 1))

/-- Zero-run length `ζ_b` at the `b`-th beep (`wormRun X0 (s_b) = 0^{ζ_b}`). -/
def beepZeroLen (base stride restartAdd : Nat) (X0 : Worm) (b : Nat) : Nat :=
  (wormRun base stride restartAdd X0 (beepStepIdx base stride restartAdd X0 b)).length

theorem wormRun_add (base stride restartAdd : Nat) (X : Worm) (a : Nat) : (b : Nat) →
    wormRun base stride restartAdd (wormRun base stride restartAdd X a) b =
    wormRun base stride restartAdd X (a + b)
  | 0 => rfl
  | b + 1 => by simp [wormRun, wormRun_add base stride restartAdd X a b]

theorem beepStepIdx_spec (base stride restartAdd : Nat) (X0 : Worm) :
    (b : Nat) →
    let sb := beepStepIdx base stride restartAdd X0 b
    let ζb := beepZeroLen base stride restartAdd X0 b
    wormRun base stride restartAdd X0 sb = List.replicate ζb 0 ∧
    wormStep base stride restartAdd (wormRun base stride restartAdd X0 sb) = (true, [ζb + restartAdd]) ∧
    wormRun base stride restartAdd X0 (sb + 1) = [ζb + restartAdd] ∧
    (b = 0 → ∀ s < sb, (wormStep base stride restartAdd (wormRun base stride restartAdd X0 s)).1 = false) ∧
    (∀ b', b = b' + 1 →
      let sp := beepStepIdx base stride restartAdd X0 b'
      ∀ s, sp + 1 ≤ s → s < sb →
      (wormStep base stride restartAdd (wormRun base stride restartAdd X0 s)).1 = false)
  | 0 => by
    have h0 := battleLen_and_Phi_spec base stride restartAdd X0
    dsimp only [beepStepIdx, beepZeroLen]
    have hlen : battlePhi base stride X0 =
        (wormRun base stride restartAdd X0 (battleLen base stride X0)).length := by
      rw [h0.2.1, List.length_replicate]
    rw [← hlen]
    refine ⟨h0.2.1, h0.2.2, ?_, (fun _ s hs => (h0.1 s hs).1), (fun _ h => nomatch h)⟩
    simp [wormRun, h0.2.2]
  | b + 1 => by
    let sb := beepStepIdx base stride restartAdd X0 b
    let Xnext := wormRun base stride restartAdd X0 (sb + 1)
    let L := battleLen base stride Xnext
    let ζ := battlePhi base stride Xnext
    have hnext := battleLen_and_Phi_spec base stride restartAdd Xnext
    have hsb1 : beepStepIdx base stride restartAdd X0 (b + 1) = sb + 1 + L := rfl
    have hrun_end : wormRun base stride restartAdd X0 (sb + 1 + L) = List.replicate ζ 0 := by
      rw [← wormRun_add base stride restartAdd X0 (sb + 1) L]
      exact hnext.2.1
    have hζ_eq : beepZeroLen base stride restartAdd X0 (b + 1) = ζ := by
      unfold beepZeroLen
      rw [hsb1, hrun_end, List.length_replicate]
    have hstep_end : wormStep base stride restartAdd (wormRun base stride restartAdd X0 (sb + 1 + L)) =
        (true, [ζ + restartAdd]) := by
      rw [← wormRun_add base stride restartAdd X0 (sb + 1) L]
      exact hnext.2.2
    have hrun_after : wormRun base stride restartAdd X0 (sb + 1 + L + 1) = [ζ + restartAdd] := by
      change (wormStep base stride restartAdd (wormRun base stride restartAdd X0 (sb + 1 + L))).2 = _
      rw [hstep_end]
    dsimp only
    rw [hsb1, hζ_eq]
    refine ⟨hrun_end, hstep_end, hrun_after, (fun h => nomatch h), ?_⟩
    intro b' hb' s hlo hhi
    injection hb' with heq; subst heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hlo
    rw [← wormRun_add base stride restartAdd X0 (sb + 1) m]
    exact (hnext.1 m (by omega)).1

end BeeperPA.Worm

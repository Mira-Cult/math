import BuchholzBeeper.Prelude
import BuchholzBeeper.Machine59.Capsules

/-!
# Contour Encoding, Zipper Tape Geometry, Role Combinators, & Hydra Phase Contracts

1. Exact contour bit-encoding `contour : OT → List Bool` and physical 2-way tape `tapeOf`
   matching `verify-paired-detour59.cjs` lines 107–110, together with the 2-bit pair
   alphabet `Pr` (`pN = 10`, `pU = 11`, `pO = 01`, `pG = 00`) and `contourPairs`.
2. Role-level zipper configurations `RKR` / `RKL`, custody-checked mark-free execution
   combinators `REv` / `REvPos`, generic 2-step pair scanners `scanPairsR` / `scanPairsL`,
   universal closed-subtree skipping (`scopeSkipFullP` / `scopeSkipFullOT`),
   universal `Src` pair-copying (`srcCopyLoop`), and trailing-`J` normalization (`tailNormalize`).
3. Settled checkpoints `NormalCheckpoint`, `FusedZeroCheckpoint`, and `AtCheckpoint`,
   plus complete algebraic Hydra decomposition theorems (`hydra_omega_decomp`,
   `hydra_zero_decomp`, `RejItem`, `hydra_pos_decomp`) and `PosCompareHandoff`.
-/

set_option autoImplicit false

namespace BuchholzBeeper.Machine59

open PALogic.Spec
open BuchholzOrdinals
open scoped BuchholzOrdinals.StrictCondBare

/-! ## 1. Pair Alphabet `Pr`, `contour`, and `contourPairs` -/

inductive Pr where
  | pN | pU | pO | pG
  deriving DecidableEq, Repr

def fb : Pr → Bool
  | .pN | .pU => true
  | .pO | .pG => false

def sb : Pr → Bool
  | .pU | .pO => true
  | .pN | .pG => false

def cells : List Pr → List Bool
  | []      => []
  | p :: ps => fb p :: sb p :: cells ps

def rc (W : List Pr) : List Bool :=
  (cells W).reverse

def NU (p : Pr) : Prop := p = .pN ∨ p = .pU

def AllNU : List Pr → Prop
  | []      => True
  | p :: ps => NU p ∧ AllNU ps

@[simp] theorem cells_nil : cells [] = [] := rfl
@[simp] theorem cells_cons (p : Pr) (ps : List Pr) :
    cells (p :: ps) = fb p :: sb p :: cells ps := rfl

theorem cells_append : (W1 W2 : List Pr) →
    cells (W1 ++ W2) = cells W1 ++ cells W2
  | [], _       => rfl
  | p :: ps, W2 => by simp [cells_append ps W2]

@[simp] theorem cells_length : (W : List Pr) → (cells W).length = 2 * W.length
  | []      => rfl
  | _ :: ps => by simp [cells_length ps]; omega

@[simp] theorem rc_nil : rc [] = [] := rfl

theorem rc_singleton (p : Pr) : rc [p] = [sb p, fb p] := rfl

theorem rc_append (W1 W2 : List Pr) : rc (W1 ++ W2) = rc W2 ++ rc W1 := by
  unfold rc
  rw [cells_append, List.reverse_append]

theorem rc_cons (p : Pr) (W : List Pr) : rc (p :: W) = rc W ++ [sb p, fb p] := by
  change rc ([p] ++ W) = rc W ++ [sb p, fb p]
  rw [rc_append, rc_singleton]

theorem rc_snoc (W : List Pr) (p : Pr) : rc (W ++ [p]) = sb p :: fb p :: rc W := by
  rw [rc_append, rc_singleton]
  rfl

theorem replicate_snoc {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (x :: ·) ih

theorem replicate_add_eq {α : Type} : (a b : Nat) → (x : α) →
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x
  | 0, _, _     => by simp
  | a + 1, b, x => by
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [List.replicate_succ, List.cons_append, replicate_add_eq a b x, this, List.replicate_succ]

theorem rc_replicate_snoc (n : Nat) (p : Pr) :
    rc (List.replicate (n + 1) p) = sb p :: fb p :: rc (List.replicate n p) := by
  rw [replicate_snoc, rc_snoc]

theorem AllNU_singleton_pU : AllNU [.pU] := ⟨.inr rfl, trivial⟩
theorem AllNU_singleton_pN : AllNU [.pN] := ⟨.inl rfl, trivial⟩
theorem AllNU_pair_pU_pN : AllNU [.pU, .pN] := ⟨.inr rfl, ⟨.inl rfl, trivial⟩⟩

theorem AllNU_append : {W1 W2 : List Pr} → AllNU W1 → AllNU W2 → AllNU (W1 ++ W2)
  | [], _, _, h2            => h2
  | _ :: _, _, ⟨hp, h1⟩, h2 => ⟨hp, AllNU_append h1 h2⟩

theorem AllNU_replicate_pN : (n : Nat) → AllNU (List.replicate n .pN)
  | 0     => trivial
  | n + 1 => ⟨.inl rfl, AllNU_replicate_pN n⟩

theorem AllNU_replicate_pU : (n : Nat) → AllNU (List.replicate n .pU)
  | 0     => trivial
  | n + 1 => ⟨.inr rfl, AllNU_replicate_pU n⟩

theorem fb_of_NU {p : Pr} (h : NU p) : fb p = true := by
  rcases h with rfl | rfl <;> rfl

/-- `k` trailing closing tokens `J = [.pU, .pN]` (`"1110"`). -/
def jTags : Nat → List Pr
  | 0     => []
  | k + 1 => .pU :: .pN :: jTags k

theorem jTags_add : (a b : Nat) → jTags (a + b) = jTags a ++ jTags b
  | 0, b     => by simp [jTags]
  | a + 1, b => by
    have h : a + 1 + b = (a + b) + 1 := by omega
    rw [h, jTags, jTags_add a b]
    rfl

theorem jTags_length : (k : Nat) → (jTags k).length = 2 * k
  | 0     => rfl
  | k + 1 => by simp [jTags, jTags_length k]; omega

theorem jTags_succ_snoc (k : Nat) : jTags (k + 1) = jTags k ++ [.pU, .pN] := by
  rw [jTags_add k 1]; rfl

theorem AllNU_jTags : (k : Nat) → AllNU (jTags k)
  | 0     => trivial
  | k + 1 => ⟨.inr rfl, ⟨.inl rfl, AllNU_jTags k⟩⟩

/-! ### Exact Contour Bit-Encoding (`verify-paired-detour59.cjs` lines 107–109) -/

def numFin : Nat → List Bool
  | 0     => [true, false, true, false]
  | h + 1 => [true, false, true, false] ++ numFin h

def numBits : Label → List Bool
  | .omega => []
  | .fin h => numFin h

mutual
def fullP : PTerm → List Bool
  | .D v b => [true, true] ++ numBits v ++ fullOT b ++ [true, true, true, false]

def fullOT : List PTerm → List Bool
  | []      => []
  | x :: xs => fullP x ++ fullOT xs
end

mutual
def contourP : PTerm → List Bool
  | .D v b => [true, true] ++ numBits v ++ contour b

/-- Active tree contour leaving the rightmost spine open (`verify-paired-detour59.cjs` line 109). -/
def contour : OT → List Bool
  | []           => []
  | [x]          => contourP x
  | x :: y :: ys => fullP x ++ contour (y :: ys)
end

/-! ### Pair-Level Contour Representation (`contourPairs`) -/

def numPairs : Label → List Pr
  | .omega => []
  | .fin h => List.replicate (2 * (h + 1)) .pN

mutual
def fullPairsP : PTerm → List Pr
  | .D v b => [.pU] ++ numPairs v ++ fullPairsOT b ++ [.pU, .pN]

def fullPairsOT : List PTerm → List Pr
  | []      => []
  | x :: xs => fullPairsP x ++ fullPairsOT xs
end

mutual
def contourPairsP : PTerm → List Pr
  | .D v b => [.pU] ++ numPairs v ++ contourPairs b

def contourPairs : OT → List Pr
  | []           => []
  | [x]          => contourPairsP x
  | x :: y :: ys => fullPairsP x ++ contourPairs (y :: ys)
end

theorem numFin_eq_cells : (h : Nat) →
    numFin h = cells (List.replicate (2 * (h + 1)) .pN)
  | 0 => rfl
  | h + 1 => by
    have h2 : 2 * (h + 1 + 1) = 2 + 2 * (h + 1) := by omega
    have hrep := (replicate_add_eq 2 (2 * (h + 1)) Pr.pN).symm
    rw [numFin, numFin_eq_cells h, h2, hrep, cells_append]
    rfl

theorem numBits_eq_cells : (v : Label) → numBits v = cells (numPairs v)
  | .omega => rfl
  | .fin h => numFin_eq_cells h

theorem AllNU_numPairs : (v : Label) → AllNU (numPairs v)
  | .omega => trivial
  | .fin h => AllNU_replicate_pN (2 * (h + 1))

mutual
theorem fullP_eq_cells : (t : PTerm) → fullP t = cells (fullPairsP t)
  | .D v b => by
    simp only [fullP, fullPairsP, numBits_eq_cells v, fullOT_eq_cells b, cells_append, List.append_assoc]
    rfl

theorem fullOT_eq_cells : (ts : List PTerm) → fullOT ts = cells (fullPairsOT ts)
  | []      => rfl
  | x :: xs => by simp only [fullOT, fullPairsOT, fullP_eq_cells x, fullOT_eq_cells xs, cells_append]
end

mutual
theorem contourP_eq_cells : (t : PTerm) → contourP t = cells (contourPairsP t)
  | .D v b => by
    simp only [contourP, contourPairsP, numBits_eq_cells v, contour_eq_cells b, cells_append, List.append_assoc]
    rfl

theorem contour_eq_cells : (a : OT) → contour a = cells (contourPairs a)
  | []           => rfl
  | [x]          => contourP_eq_cells x
  | x :: y :: ys => by
    simp only [contour, contourPairs, fullP_eq_cells x, contour_eq_cells (y :: ys), cells_append]
end

mutual
theorem AllNU_fullPairsP : (t : PTerm) → AllNU (fullPairsP t)
  | .D v b =>
    AllNU_append
      (AllNU_append (AllNU_append AllNU_singleton_pU (AllNU_numPairs v)) (AllNU_fullPairsOT b))
      AllNU_pair_pU_pN

theorem AllNU_fullPairsOT : (ts : List PTerm) → AllNU (fullPairsOT ts)
  | []      => trivial
  | x :: xs => AllNU_append (AllNU_fullPairsP x) (AllNU_fullPairsOT xs)
end

mutual
theorem AllNU_contourPairsP : (t : PTerm) → AllNU (contourPairsP t)
  | .D v b =>
    AllNU_append (AllNU_append AllNU_singleton_pU (AllNU_numPairs v)) (AllNU_contourPairs b)

theorem AllNU_contourPairs : (a : OT) → AllNU (contourPairs a)
  | []           => trivial
  | [x]          => AllNU_contourPairsP x
  | x :: y :: ys => AllNU_append (AllNU_fullPairsP x) (AllNU_contourPairs (y :: ys))
end

theorem fullPairsOT_append : (xs ys : List PTerm) →
    fullPairsOT (xs ++ ys) = fullPairsOT xs ++ fullPairsOT ys
  | [], _       => rfl
  | x :: xs, ys => by simp only [List.cons_append, fullPairsOT, fullPairsOT_append xs ys, List.append_assoc]

theorem contourPairs_append_nonempty : (xs : List PTerm) → {ys : List PTerm} → ys ≠ [] →
    contourPairs (xs ++ ys) = fullPairsOT xs ++ contourPairs ys
  | [], _, _ => rfl
  | x :: xs', ys, hne => by
    simp only [List.cons_append, fullPairsOT]
    cases htail : xs' ++ ys with
    | nil => exact absurd (List.append_eq_nil_iff.mp htail).2 hne
    | cons z zs =>
      simp only [contourPairs]
      rw [← htail, contourPairs_append_nonempty xs' hne, List.append_assoc]

theorem contourPairs_towerOmega : (d : Nat) → contourPairs (towerOmega d) = List.replicate d .pU
  | 0     => rfl
  | d + 1 => by
    simp only [towerOmega, contourPairs, contourPairsP, numPairs, contourPairs_towerOmega d]
    rfl

theorem contourPairs_seed (d : Nat) :
    contourPairs (seed d) = [.pU, .pN, .pN] ++ List.replicate d .pU := by
  simp only [seed, contourPairs, contourPairsP, numPairs, contourPairs_towerOmega d]
  rfl

/-! ## 2. Physical Tape `tapeOf` & Zipper Configurations `RKR` / `RKL` -/

/-- Exact 2-way binary tape from `verify-paired-detour59.cjs` line 110:
    `true` at `o + j` when `s[j] = true`, and `p` stock `1`s at `o - 2 - 2*p + 2*j` (`0 ≤ j < p`). -/
def tapeOf (s : List Bool) (p : Nat) (o : Int) (x : Int) : Bool :=
  if o ≤ x then
    s.getD (x - o).toNat false
  else
    (List.range p).any (fun j => decide (x = o - 2 - 2 * (p : Int) + 2 * (j : Int)))

def zipperTape (b : Int) (lr r : List Bool) (x : Int) : Bool :=
  if b ≤ x then r.getD (x - b).toNat false
  else lr.getD (b - 1 - x).toNat false

def RKR (role : Role) (b : Int) (lr r : List Bool) : RConfig :=
  { role := role, head := b, tape := zipperTape b lr r }

def RKL (role : Role) (b : Int) (lr r : List Bool) : RConfig :=
  { role := role, head := b - 1, tape := zipperTape b lr r }

theorem getD_append_false : (L : List Bool) → (i : Nat) →
    (L ++ [false]).getD i false = L.getD i false
  | [], 0          => rfl
  | [], _ + 1      => rfl
  | _ :: _, 0      => rfl
  | _ :: xs, i + 1 => getD_append_false xs i

theorem getD_append_replicate_false : (L : List Bool) → (n i : Nat) →
    (L ++ List.replicate n false).getD i false = L.getD i false
  | L, 0, i => by simp
  | L, n + 1, i => by
    rw [replicate_snoc, ← List.append_assoc, getD_append_false, getD_append_replicate_false L n i]

theorem zipperTape_padL (b : Int) (lr r : List Bool) :
    zipperTape b (lr ++ [false]) r = zipperTape b lr r := by
  funext x
  unfold zipperTape
  split
  · rfl
  · exact getD_append_false lr (b - 1 - x).toNat

theorem zipperTape_padR (b : Int) (lr r : List Bool) :
    zipperTape b lr (r ++ [false]) = zipperTape b lr r := by
  funext x
  unfold zipperTape
  split
  · exact getD_append_false r (x - b).toNat
  · rfl

theorem zipperTape_padR_rep (b : Int) (lr r : List Bool) (n : Nat) :
    zipperTape b lr (r ++ List.replicate n false) = zipperTape b lr r := by
  funext x
  unfold zipperTape
  split
  · exact getD_append_replicate_false r n (x - b).toNat
  · rfl

theorem RKR_padL (role : Role) (b : Int) (lr r : List Bool) :
    RKR role b (lr ++ [false]) r = RKR role b lr r := by
  simp [RKR, zipperTape_padL]

theorem RKR_padR (role : Role) (b : Int) (lr r : List Bool) :
    RKR role b lr (r ++ [false]) = RKR role b lr r := by
  simp [RKR, zipperTape_padR]

theorem RKR_padR_rep (role : Role) (b : Int) (lr r : List Bool) (n : Nat) :
    RKR role b lr (r ++ List.replicate n false) = RKR role b lr r := by
  simp [RKR, zipperTape_padR_rep]

theorem RKL_padL (role : Role) (b : Int) (lr r : List Bool) :
    RKL role b (lr ++ [false]) r = RKL role b lr r := by
  simp [RKL, zipperTape_padL]

theorem RKL_padR (role : Role) (b : Int) (lr r : List Bool) :
    RKL role b lr (r ++ [false]) = RKL role b lr r := by
  simp [RKL, zipperTape_padR]

theorem RKL_padR_rep (role : Role) (b : Int) (lr r : List Bool) (n : Nat) :
    RKL role b lr (r ++ List.replicate n false) = RKL role b lr r := by
  simp [RKL, zipperTape_padR_rep]

theorem zipperTape_shift (b : Int) (x : Bool) (lr r : List Bool) :
    zipperTape (b + 1) (x :: lr) r = zipperTape b lr (x :: r) := by
  funext p
  unfold zipperTape
  by_cases hp1 : b + 1 ≤ p
  · have hp0 : b ≤ p := by omega
    have hidx : (p - b).toNat = (p - (b + 1)).toNat + 1 := by omega
    rw [if_pos hp1, if_pos hp0, hidx]; rfl
  · by_cases hp0 : b ≤ p
    · have heq : p = b := by omega
      subst heq
      rw [if_neg hp1, if_pos (Int.le_refl p)]
      have hz1 : (p + 1 - 1 - p).toNat = 0 := by omega
      have hz2 : (p - p).toNat = 0 := by omega
      rw [hz1, hz2]; rfl
    · rw [if_neg hp1, if_neg hp0]
      have hidx : (b + 1 - 1 - p).toNat = (b - 1 - p).toNat + 1 := by omega
      rw [hidx]; rfl

theorem zipperTape_shift_list : (xs : List Bool) → (b : Int) → (lr r : List Bool) →
    zipperTape (b + ↑xs.length) (xs.reverse ++ lr) r = zipperTape b lr (xs ++ r)
  | [], b, lr, r => by simp
  | x :: xs, b, lr, r => by
    simp only [List.length_cons, List.reverse_cons, List.append_assoc,
      List.cons_append, List.nil_append]
    have hb : b + ↑(xs.length + 1) = (b + 1) + ↑xs.length := by omega
    rw [hb, zipperTape_shift_list xs (b + 1) (x :: lr) r, zipperTape_shift]

theorem zipperTape_shift_cells (W : List Pr) (b : Int) (lr r : List Bool) :
    zipperTape (b + 2 * ↑W.length) (rc W ++ lr) r = zipperTape b lr (cells W ++ r) := by
  have hlen : (b + ↑(cells W).length : Int) = b + 2 * ↑W.length := by
    rw [cells_length]; omega
  rw [← hlen]
  exact zipperTape_shift_list (cells W) b lr r

theorem RKL_cons (role : Role) (b : Int) (x : Bool) (lr r : List Bool) :
    RKL role b (x :: lr) r = RKR role (b - 1) lr (x :: r) := by
  unfold RKL RKR
  congr 1
  have hb : b = (b - 1) + 1 := by omega
  conv => lhs; rw [hb]
  exact zipperTape_shift (b - 1) x lr r

theorem zipperTape_at_head (b : Int) (lr : List Bool) (x : Bool) (r : List Bool) :
    zipperTape b lr (x :: r) b = x := by
  unfold zipperTape
  rw [if_pos (Int.le_refl b)]
  have hz : (b - b).toNat = 0 := by omega
  rw [hz]; rfl

theorem zipperTape_write_head (b : Int) (lr : List Bool) (x w : Bool) (r : List Bool) :
    setTape (zipperTape b lr (x :: r)) b w = zipperTape b lr (w :: r) := by
  funext p
  unfold setTape
  by_cases hpb : p = b
  · subst hpb
    rw [if_pos rfl, zipperTape_at_head]
  · rw [if_neg hpb]
    unfold zipperTape
    by_cases hle : b ≤ p
    · rw [if_pos hle, if_pos hle]
      have hidx : (p - b).toNat = (p - b - 1).toNat + 1 := by omega
      rw [hidx]; rfl
    · rw [if_neg hle, if_neg hle]

private theorem rc_rep_pN_getD : (p d : Nat) →
    (rc (List.replicate p .pN)).getD d false = decide (d % 2 = 1 ∧ d / 2 < p)
  | 0, d => by simp
  | p + 1, 0 => by rw [rc_replicate_snoc]; simp [sb]
  | p + 1, 1 => by rw [rc_replicate_snoc]; simp [fb]
  | p + 1, d + 2 => by
    rw [rc_replicate_snoc]
    change (rc (List.replicate p .pN)).getD d false = decide ((d + 2) % 2 = 1 ∧ (d + 2) / 2 < p + 1)
    rw [rc_rep_pN_getD p d]
    have hm : (d + 2) % 2 = d % 2 := Nat.add_mod_right d 2
    have hd : (d + 2) / 2 = d / 2 + 1 := by omega
    rw [hm, hd]
    exact decide_eq_decide.mpr ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩

theorem tapeOf_eq_zipperTape (s : List Bool) (p : Nat) (o : Int) :
    tapeOf s p o = zipperTape o ([false, false] ++ rc (List.replicate p .pN)) s := by
  funext x
  unfold tapeOf zipperTape
  by_cases hle : o ≤ x
  · rw [if_pos hle, if_pos hle]
  · rw [if_neg hle, if_neg hle]
    have hlt : x < o := by omega
    generalize hd : (o - 1 - x).toNat = d
    have hx : x = o - 1 - (d : Int) := by omega
    cases d with
    | zero =>
      change ((List.range p).any fun j => decide (x = o - 2 - 2 * ↑p + 2 * ↑j)) = false
      rw [Bool.eq_false_iff]
      intro hany
      rw [List.any_eq_true] at hany
      rcases hany with ⟨j, hj, heq⟩
      rw [List.mem_range] at hj
      rw [decide_eq_true_eq] at heq
      omega
    | succ d1 =>
      cases d1 with
      | zero =>
        change ((List.range p).any fun j => decide (x = o - 2 - 2 * ↑p + 2 * ↑j)) = false
        rw [Bool.eq_false_iff]
        intro hany
        rw [List.any_eq_true] at hany
        rcases hany with ⟨j, hj, heq⟩
        rw [List.mem_range] at hj
        rw [decide_eq_true_eq] at heq
        omega
      | succ d' =>
        change (List.range p).any (fun j => decide (x = o - 2 - 2 * ↑p + 2 * ↑j)) =
          (rc (List.replicate p .pN)).getD d' false
        rw [rc_rep_pN_getD p d']
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨j, hj, heq⟩
          rw [List.mem_range] at hj
          rw [decide_eq_true_eq] at heq
          omega
        · rintro ⟨hmod, hdiv⟩
          refine ⟨p - 1 - d' / 2, ?_, ?_⟩
          · rw [List.mem_range]; omega
          · rw [decide_eq_true_eq]; omega

theorem initRConfig_tape_eq : initRConfig.tape = tapeOf [] 0 2 := by
  funext x
  unfold initRConfig tapeOf
  dsimp only
  split <;> simp

/-! ## 3. Role Execution Combinators `REv` / `REvPos` & Custody-Safe Steps -/

def REv (rc : RConfig) (P : RConfig → Prop) : Prop :=
  ∃ (n : Nat) (rc' : RConfig), RStepsNoMark n rc rc' ∧ P rc'

def REvPos (rc : RConfig) (P : RConfig → Prop) : Prop :=
  ∃ (n : Nat) (rc' : RConfig), 0 < n ∧ RStepsNoMark n rc rc' ∧ P rc'

theorem rev_done {rc : RConfig} {P : RConfig → Prop} (hP : P rc) : REv rc P :=
  ⟨0, rc, .refl rc, hP⟩

theorem rev_of_pos {rc : RConfig} {P : RConfig → Prop} (h : REvPos rc P) : REv rc P := by
  rcases h with ⟨n, rc', _, hs, hp⟩
  exact ⟨n, rc', hs, hp⟩

theorem rev_bind {rc : RConfig} {Q P : RConfig → Prop}
    (h1 : REv rc Q) (h2 : ∀ rc1, Q rc1 → REv rc1 P) : REv rc P := by
  rcases h1 with ⟨n1, rc1, hs1, hq⟩
  rcases h2 rc1 hq with ⟨n2, rc2, hs2, hp⟩
  exact ⟨n1 + n2, rc2, hs1.trans hs2, hp⟩

theorem revPos_bind_left {rc : RConfig} {Q P : RConfig → Prop}
    (h1 : REvPos rc Q) (h2 : ∀ rc1, Q rc1 → REv rc1 P) : REvPos rc P := by
  rcases h1 with ⟨n1, rc1, hn1, hs1, hq⟩
  rcases h2 rc1 hq with ⟨n2, rc2, hs2, hp⟩
  exact ⟨n1 + n2, rc2, by omega, hs1.trans hs2, hp⟩

theorem revPos_bind_right {rc : RConfig} {Q P : RConfig → Prop}
    (h1 : REv rc Q) (h2 : ∀ rc1, Q rc1 → REvPos rc1 P) : REvPos rc P := by
  rcases h1 with ⟨n1, rc1, hs1, hq⟩
  rcases h2 rc1 hq with ⟨n2, rc2, hn2, hs2, hp⟩
  exact ⟨n1 + n2, rc2, by omega, hs1.trans hs2, hp⟩

/-- Non-custody, non-mark role step lookup (reduces by `rfl` to solve `(w, dir, r')`!). -/
def safeStep (role : Role) (x : Bool) : Option (Bool × Dir × Role) :=
  if (role == .RenewTestT && !x) || role == .EndCaseV || role == .RecoverHFinalV || role == .ZeroTail2 then
    none
  else
    namedStep role x

private theorem safeStep_unpack {role r' : Role} {x w : Bool} {dir : Dir}
    (hok : safeStep role x = some (w, dir, r')) :
    namedStep role x = some (w, dir, r') ∧
    ¬ (role = .RenewTestT ∧ x = false) ∧
    (role != .EndCaseV && role != .RecoverHFinalV && role != .ZeroTail2) = true := by
  unfold safeStep at hok
  split at hok
  · nomatch hok
  · next hcond =>
    simp only [Bool.or_eq_false_iff, Bool.not_eq_true] at hcond
    refine ⟨hok, ?_, ?_⟩
    · rintro ⟨rfl, rfl⟩; simp at hcond
    · simp only [Bool.and_eq_true, bne_iff_ne]
      exact ⟨⟨beq_eq_false_iff_ne.mp hcond.1.1.2, beq_eq_false_iff_ne.mp hcond.1.2⟩,
        beq_eq_false_iff_ne.mp hcond.2⟩

theorem pos_step_raw {rc rc1 : RConfig} {P : RConfig → Prop}
    (hs : rStep rc = some rc1)
    (hnm : ¬ (rc.role = .RenewTestT ∧ rc.tape rc.head = false))
    (hcust : CustodyOk rc)
    (hk : REv rc1 P) : REvPos rc P := by
  rcases hk with ⟨n, rc2, hsteps, hp⟩
  exact ⟨n + 1, rc2, by omega, .step hs hnm hcust hsteps, hp⟩

theorem posRR {role r' : Role} {b : Int} {lr r : List Bool} {x w : Bool} {P : RConfig → Prop}
    (hok : safeStep role x = some (w, .R, r'))
    (hk : REv (RKR r' (b + 1) (w :: lr) r) P) :
    REvPos (RKR role b lr (x :: r)) P := by
  obtain ⟨hns, hnm, hne⟩ := safeStep_unpack hok
  have hs : rStep (RKR role b lr (x :: r)) = some (RKR r' (b + 1) (w :: lr) r) := by
    unfold rStep RKR; dsimp only
    rw [zipperTape_at_head, hns]; dsimp only [Dir.stepHead]
    rw [zipperTape_write_head, ← zipperTape_shift]
  refine pos_step_raw hs ?_ (custodyOk_of_nonEntry hne) hk
  dsimp only [RKR]; rw [zipperTape_at_head]; exact hnm

theorem posRL {role r' : Role} {b : Int} {lr r : List Bool} {x w : Bool} {P : RConfig → Prop}
    (hok : safeStep role x = some (w, .L, r'))
    (hk : REv (RKL r' b lr (w :: r)) P) :
    REvPos (RKR role b lr (x :: r)) P := by
  obtain ⟨hns, hnm, hne⟩ := safeStep_unpack hok
  have hs : rStep (RKR role b lr (x :: r)) = some (RKL r' b lr (w :: r)) := by
    unfold rStep RKR RKL; dsimp only
    rw [zipperTape_at_head, hns]; dsimp only [Dir.stepHead]
    rw [zipperTape_write_head]
  refine pos_step_raw hs ?_ (custodyOk_of_nonEntry hne) hk
  dsimp only [RKR]; rw [zipperTape_at_head]; exact hnm

theorem posLR {role r' : Role} {b : Int} {lr r : List Bool} {x w : Bool} {P : RConfig → Prop}
    (hok : safeStep role x = some (w, .R, r'))
    (hk : REv (RKR r' b (w :: lr) r) P) :
    REvPos (RKL role b (x :: lr) r) P := by
  rw [RKL_cons]
  have hb : (b - 1) + 1 = b := by omega
  exact posRR hok (by rwa [hb])

theorem posLL {role r' : Role} {b : Int} {lr r : List Bool} {x w : Bool} {P : RConfig → Prop}
    (hok : safeStep role x = some (w, .L, r'))
    (hk : REv (RKL r' (b - 1) lr (w :: r)) P) :
    REvPos (RKL role b (x :: lr) r) P := by
  rw [RKL_cons]
  exact posRL hok hk

theorem evRR {role r' : Role} {b : Int} {lr r : List Bool} {x w : Bool} {P : RConfig → Prop}
    (hok : safeStep role x = some (w, .R, r'))
    (hk : REv (RKR r' (b + 1) (w :: lr) r) P) :
    REv (RKR role b lr (x :: r)) P := rev_of_pos (posRR hok hk)

theorem evRL {role r' : Role} {b : Int} {lr r : List Bool} {x w : Bool} {P : RConfig → Prop}
    (hok : safeStep role x = some (w, .L, r'))
    (hk : REv (RKL r' b lr (w :: r)) P) :
    REv (RKR role b lr (x :: r)) P := rev_of_pos (posRL hok hk)

theorem evLR {role r' : Role} {b : Int} {lr r : List Bool} {x w : Bool} {P : RConfig → Prop}
    (hok : safeStep role x = some (w, .R, r'))
    (hk : REv (RKR r' b (w :: lr) r) P) :
    REv (RKL role b (x :: lr) r) P := rev_of_pos (posLR hok hk)

theorem evLL {role r' : Role} {b : Int} {lr r : List Bool} {x w : Bool} {P : RConfig → Prop}
    (hok : safeStep role x = some (w, .L, r'))
    (hk : REv (RKL r' (b - 1) lr (w :: r)) P) :
    REv (RKL role b (x :: lr) r) P := rev_of_pos (posLL hok hk)

/-! ### Dedicated Custody-Checked Step Lemmas (`EndCaseV`, `RecoverHFinalV`, `ZeroTail2`) -/

theorem posRL_EndCaseV_0 {b : Int} {lr r : List Bool} {P : RConfig → Prop}
    (hk : REv (RKL .EndPos0 b (true :: lr) (false :: r)) P) :
    REvPos (RKR .EndCaseV b (true :: lr) (false :: r)) P := by
  have hs : rStep (RKR .EndCaseV b (true :: lr) (false :: r)) =
      some (RKL .EndPos0 b (true :: lr) (false :: r)) := by
    unfold rStep RKR RKL; dsimp only
    rw [zipperTape_at_head]; dsimp only [namedStep, Dir.stepHead]
    rw [zipperTape_write_head]
  refine pos_step_raw hs (fun ⟨h, _⟩ => nomatch h) ⟨?_, ?_, ?_⟩ hk
  · intro _ _
    dsimp only [RKR, zipperTape]
    rw [if_neg (by omega)]
    have hz : (b - 1 - (b - 1)).toNat = 0 := by omega
    rw [hz]; rfl
  · intro h; nomatch h
  · intro h; nomatch h

theorem posRR_EndCaseV_1 {b : Int} {lr r : List Bool} {P : RConfig → Prop}
    (hk : REv (RKR .FindDone (b + 1) (true :: lr) r) P) :
    REvPos (RKR .EndCaseV b lr (true :: r)) P := by
  have hs : rStep (RKR .EndCaseV b lr (true :: r)) =
      some (RKR .FindDone (b + 1) (true :: lr) r) := by
    unfold rStep RKR; dsimp only
    rw [zipperTape_at_head]; dsimp only [namedStep, Dir.stepHead]
    rw [zipperTape_write_head, ← zipperTape_shift]
  refine pos_step_raw hs (fun ⟨h, _⟩ => nomatch h) ⟨?_, ?_, ?_⟩ hk
  · intro _ h0
    dsimp only [RKR] at h0
    rw [zipperTape_at_head] at h0
    nomatch h0
  · intro h; nomatch h
  · intro h; nomatch h

theorem posLL_RecoverHFinalV_0 {b : Int} {lr r : List Bool} {P : RConfig → Prop}
    (hk : REv (RKL .RecoverHBack0 (b - 1) lr (false :: r)) P) :
    REvPos (RKL .RecoverHFinalV b (false :: lr) r) P := by
  rw [RKL_cons]
  have hs : rStep (RKR .RecoverHFinalV (b - 1) lr (false :: r)) =
      some (RKL .RecoverHBack0 (b - 1) lr (false :: r)) := by
    unfold rStep RKR RKL; dsimp only
    rw [zipperTape_at_head]; dsimp only [namedStep, Dir.stepHead]
    rw [zipperTape_write_head]
  refine pos_step_raw hs (fun ⟨h, _⟩ => nomatch h) ⟨?_, ?_, ?_⟩ hk
  · intro h; nomatch h
  · intro _ h1
    dsimp only [RKR] at h1
    rw [zipperTape_at_head] at h1
    nomatch h1
  · intro h; nomatch h

theorem posLL_RecoverHFinalV_1_nonbare {b : Int} {lr r : List Bool} {P : RConfig → Prop}
    (hk : REv (RKL .HoldOpenT (b - 1) (true :: lr) (true :: r)) P) :
    REvPos (RKL .RecoverHFinalV b (true :: true :: lr) r) P := by
  rw [RKL_cons]
  have hs : rStep (RKR .RecoverHFinalV (b - 1) (true :: lr) (true :: r)) =
      some (RKL .HoldOpenT (b - 1) (true :: lr) (true :: r)) := by
    unfold rStep RKR RKL; dsimp only
    rw [zipperTape_at_head]; dsimp only [namedStep, Dir.stepHead]
    rw [zipperTape_write_head]
  refine pos_step_raw hs (fun ⟨h, _⟩ => nomatch h) ⟨?_, ?_, ?_⟩ hk
  · intro h; nomatch h
  · intro _ _ hm1
    dsimp only [RKR, zipperTape] at hm1
    rw [if_neg (by omega)] at hm1
    have hz : (b - 1 - 1 - (b - 1 - 1)).toNat = 0 := by omega
    rw [hz] at hm1
    nomatch hm1
  · intro h; nomatch h

theorem posLL_RecoverHFinalV_1_bare {b : Int} {lr r : List Bool} {P : RConfig → Prop}
    (hk : REv (RKL .HoldOpenT (b - 1) (false :: lr) (true :: true :: false :: r)) P) :
    REvPos (RKL .RecoverHFinalV b (true :: false :: lr) (true :: false :: r)) P := by
  rw [RKL_cons]
  have hs : rStep (RKR .RecoverHFinalV (b - 1) (false :: lr) (true :: true :: false :: r)) =
      some (RKL .HoldOpenT (b - 1) (false :: lr) (true :: true :: false :: r)) := by
    unfold rStep RKR RKL; dsimp only
    rw [zipperTape_at_head]; dsimp only [namedStep, Dir.stepHead]
    rw [zipperTape_write_head]
  refine pos_step_raw hs (fun ⟨h, _⟩ => nomatch h) ⟨?_, ?_, ?_⟩ hk
  · intro h; nomatch h
  · intro _ _ _
    dsimp only [RKR, zipperTape]
    constructor
    · rw [if_pos (by omega)]
      have h1 : (b - 1 + 1 - (b - 1)).toNat = 1 := by omega
      rw [h1]; rfl
    · rw [if_pos (by omega)]
      have h2 : (b - 1 + 2 - (b - 1)).toNat = 2 := by omega
      rw [h2]; rfl
  · intro h; nomatch h

theorem posRR_ZeroTail2_0 {b : Int} {lr r : List Bool} {P : RConfig → Prop}
    (hk : REv (RKR .ZeroTail3 (b + 1) (true :: lr) (false :: false :: r)) P) :
    REvPos (RKR .ZeroTail2 b lr (false :: false :: false :: r)) P := by
  have hs : rStep (RKR .ZeroTail2 b lr (false :: false :: false :: r)) =
      some (RKR .ZeroTail3 (b + 1) (true :: lr) (false :: false :: r)) := by
    unfold rStep RKR; dsimp only
    rw [zipperTape_at_head]; dsimp only [namedStep, Dir.stepHead]
    rw [zipperTape_write_head, ← zipperTape_shift]
  refine pos_step_raw hs (fun ⟨h, _⟩ => nomatch h) ⟨?_, ?_, ?_⟩ hk
  · intro h; nomatch h
  · intro h; nomatch h
  · intro _ _
    dsimp only [RKR, zipperTape]
    constructor
    · rw [if_pos (by omega)]
      have h1 : (b + 1 - b).toNat = 1 := by omega
      rw [h1]; rfl
    · rw [if_pos (by omega)]
      have h2 : (b + 2 - b).toNat = 2 := by omega
      rw [h2]; rfl

/-! ## 4. Generic 2-Step Pair Scanners & Universal Subroutines -/

/-- Generic 2-step rightward pair scanner over any `W : List Pr` with `AllNU W`. -/
theorem scanPairsR (rEven rOdd : Role) {P : RConfig → Prop} {W : List Pr}
    (hW : AllNU W) (b : Int) (lr r : List Bool)
    (hk : REv (RKR rEven (b + 2 * ↑W.length) (rc W ++ lr) r) P)
    (h1 : safeStep rEven true = some (true, .R, rOdd) := by rfl)
    (h20 : safeStep rOdd false = some (false, .R, rEven) := by rfl)
    (h21 : safeStep rOdd true = some (true, .R, rEven) := by rfl) :
    REv (RKR rEven b lr (cells W ++ r)) P := by
  induction W generalizing b lr with
  | nil => simpa using hk
  | cons p ps ih =>
    rcases hW with ⟨hp, hps⟩
    simp only [cells_cons, List.cons_append]
    rw [fb_of_NU hp]
    refine evRR h1 ?_
    have hb2 : b + 1 + 1 = b + 2 := by omega
    have hstep2 : REv (RKR rEven (b + 2) (sb p :: true :: lr) (cells ps ++ r)) P →
        REv (RKR rOdd (b + 1) (true :: lr) (sb p :: cells ps ++ r)) P := by
      cases sb p
      · exact fun h => evRR h20 (by rwa [hb2])
      · exact fun h => evRR h21 (by rwa [hb2])
    apply hstep2
    refine ih hps (b + 2) (sb p :: true :: lr) ?_
    have hb : (b + 2) + 2 * ↑ps.length = b + 2 * ↑(p :: ps).length := by simp; omega
    have hrc : rc ps ++ (sb p :: true :: lr) = rc (p :: ps) ++ lr := by
      rw [rc_cons, List.append_assoc, ← fb_of_NU hp]; rfl
    rwa [hb, hrc]

/-- Generic 2-step leftward pair scanner over any `W : List Pr` with `AllNU W`. -/
theorem scanPairsL (rOdd rEven : Role) {P : RConfig → Prop} {W : List Pr}
    (hW : AllNU W) (b : Int) (lr r : List Bool)
    (hk : REv (RKL rOdd (b - 2 * ↑W.length) lr (cells W ++ r)) P)
    (h10 : safeStep rOdd false = some (false, .L, rEven) := by rfl)
    (h11 : safeStep rOdd true = some (true, .L, rEven) := by rfl)
    (h2 : safeStep rEven true = some (true, .L, rOdd) := by rfl) :
    REv (RKL rOdd b (rc W ++ lr) r) P := by
  induction W generalizing lr r with
  | nil => simpa using hk
  | cons p ps ih =>
    rcases hW with ⟨hp, hps⟩
    rw [rc_cons, List.append_assoc]
    refine ih hps ([sb p, fb p] ++ lr) r ?_
    dsimp only [List.cons_append, List.nil_append]
    have hstep1 : REv (RKL rEven (b - 2 * ↑ps.length - 1) (fb p :: lr) (sb p :: cells ps ++ r)) P →
        REv (RKL rOdd (b - 2 * ↑ps.length) (sb p :: fb p :: lr) (cells ps ++ r)) P := by
      cases sb p
      · exact fun h => evLL h10 h
      · exact fun h => evLL h11 h
    apply hstep1
    rw [fb_of_NU hp]
    refine evLL h2 ?_
    have hb : b - 2 * ↑ps.length - 1 - 1 = b - 2 * ↑(p :: ps).length := by simp; omega
    have hc : true :: (sb p :: cells ps ++ r) = cells (p :: ps) ++ r := by
      simp [cells_cons, fb_of_NU hp]
    rwa [hb, hc]

/-- `ScopeV` skips `k` numeric double-pairs `List.replicate (2 * k) .pN` (`"1010"^k`). -/
theorem scopeSkipEvenPN {P : RConfig → Prop} :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    REv (RKL .ScopeV b lr (cells (List.replicate (2 * k) .pN) ++ r)) P →
    REv (RKL .ScopeV (b + 4 * ↑k) (rc (List.replicate (2 * k) .pN) ++ lr) r) P
  | 0, b, lr, r, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    have hrep : 2 * (k + 1) = 2 * k + 2 := by omega
    have hsplit := (replicate_add_eq (2 * k) 2 Pr.pN).symm
    rw [hrep, hsplit, rc_append, List.append_assoc]
    change REv (RKL .ScopeV (b + 4 * ↑(k + 1))
      (false :: true :: false :: true :: (rc (List.replicate (2 * k) .pN) ++ lr)) r) P
    refine evLL rfl <| evLL rfl <| evLL rfl <| evLL rfl ?_
    have hb : b + 4 * ↑(k + 1) - 1 - 1 - 1 - 1 = b + 4 * ↑k := by omega
    rw [hb]
    refine scopeSkipEvenPN k b lr (true :: false :: true :: false :: r) ?_
    have hc : cells (List.replicate (2 * k) .pN) ++ (true :: false :: true :: false :: r) =
        cells (List.replicate (2 * (k + 1)) .pN) ++ r := by
      rw [hrep, hsplit, cells_append, List.append_assoc]; rfl
    rwa [hc]

theorem scopeSkipNum {P : RConfig → Prop} :
    (v : Label) → (b : Int) → (lr r : List Bool) →
    REv (RKL .ScopeV b lr (cells (numPairs v) ++ r)) P →
    REv (RKL .ScopeV (b + 2 * ↑(numPairs v).length) (rc (numPairs v) ++ lr) r) P
  | .omega, b, lr, r, hk => by simpa [numPairs] using hk
  | .fin h, b, lr, r, hk => by
    have hlen : (2 * ↑(numPairs (.fin h)).length : Int) = 4 * ↑(h + 1) := by
      simp [numPairs]; omega
    rw [hlen]
    exact scopeSkipEvenPN (h + 1) b lr r hk

/-! ### Universal Closed-Subtree Skip (`scopeSkipFullP` / `scopeSkipFullOT`) -/

mutual
theorem scopeSkipFullP {P : RConfig → Prop} :
    (t : PTerm) → (b : Int) → (lr r : List Bool) →
    REv (RKL .ScopeV b lr (cells (fullPairsP t) ++ r)) P →
    REvPos (RKL .ScopeV (b + 2 * ↑(fullPairsP t).length) (rc (fullPairsP t) ++ lr) r) P
  | .D v ch, b, lr, r, hk => by
    have hfp : fullPairsP (.D v ch) = ([.pU] ++ numPairs v ++ fullPairsOT ch) ++ [.pU, .pN] := by
      simp [fullPairsP, List.append_assoc]
    have hrc : rc (fullPairsP (.D v ch)) ++ lr =
        false :: true :: true :: true ::
          (rc (fullPairsOT ch) ++ (rc (numPairs v) ++ ([true, true] ++ lr))) := by
      rw [hfp, rc_append, rc_append, rc_append]
      simp [rc_singleton, List.append_assoc]; rfl
    rw [hrc]
    -- 4 steps leasing closing `J = [.pU, .pN]` to `[.pO, .pN]` (`01 10`)
    refine posLL rfl <| evLL rfl <| evLL rfl <| evLL rfl ?_
    let mid := numPairs v ++ fullPairsOT ch
    have hmidNU : AllNU mid := AllNU_append (AllNU_numPairs v) (AllNU_fullPairsOT ch)
    have hb1 : b + 2 * ↑(fullPairsP (.D v ch)).length - 1 - 1 - 1 - 1 =
        (b + 2 + 2 * ↑(numPairs v).length) + 2 * ↑(fullPairsOT ch).length := by
      simp [fullPairsP]; omega
    rw [hb1]
    -- Recursively skip `fullPairsOT ch`
    refine scopeSkipFullOT ch (b + 2 + 2 * ↑(numPairs v).length)
      (rc (numPairs v) ++ ([true, true] ++ lr)) (false :: true :: true :: false :: r) ?_
    have hb2 : b + 2 + 2 * ↑(numPairs v).length = (b + 2) + 2 * ↑(numPairs v).length := by omega
    rw [hb2]
    -- Skip `numPairs v`
    refine scopeSkipNum v (b + 2) ([true, true] ++ lr)
      (cells (fullPairsOT ch) ++ (false :: true :: true :: false :: r)) ?_
    dsimp only [List.cons_append, List.nil_append]
    -- At opening `.pU` (`[true, true] ++ lr`) of `D v ch`
    refine evLL rfl <| evLR rfl ?_
    have hb3 : b + 2 - 1 = b + 1 := by omega
    rw [hb3]
    refine evRR rfl ?_
    have hb4 : b + 1 + 1 = b + 2 := by omega
    have hcells_mid : cells (numPairs v) ++ (cells (fullPairsOT ch) ++ (false :: true :: true :: false :: r)) =
        cells mid ++ (false :: true :: true :: false :: r) := by
      simp [mid, cells_append, List.append_assoc]
    rw [hb4, hcells_mid]
    -- Scan right over `mid` with `SeekScopeDebt`
    refine scanPairsR .SeekScopeDebt .SeekScopeDebtstep0 hmidNU (b + 2) (true :: false :: lr)
      (false :: true :: true :: false :: r) ?_
    -- Repay closing `.pO` (`01 10` -> `11 10`)
    refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
    have hb5 : b + 2 + 2 * ↑mid.length + 1 + 1 - 1 - 1 = (b + 2) + 2 * ↑mid.length := by omega
    rw [hb5]
    -- Scan left over `mid` with `LeaseLeftstep0 / LeaseLeft`
    refine scanPairsL .LeaseLeftstep0 .LeaseLeft hmidNU (b + 2 + 2 * ↑mid.length) (true :: false :: lr)
      (true :: true :: true :: false :: r) ?_
    have hb6 : (b + 2 + 2 * ↑mid.length) - 2 * ↑mid.length = b + 2 := by omega
    rw [hb6]
    -- Repay opening `.pO` and exit to `ScopeV` at `b`
    refine evLL rfl <| evLR rfl <| evRL rfl <| evLL rfl ?_
    have hb7 : b + 2 - 1 - 1 = b := by omega
    have hfin : true :: true :: (cells mid ++ (true :: true :: true :: false :: r)) =
        cells (fullPairsP (.D v ch)) ++ r := by
      simp [fullPairsP, mid, cells_append, cells_cons, fb, sb, List.append_assoc]
    rwa [hb7, hfin]

theorem scopeSkipFullOT {P : RConfig → Prop} :
    (ts : List PTerm) → (b : Int) → (lr r : List Bool) →
    REv (RKL .ScopeV b lr (cells (fullPairsOT ts) ++ r)) P →
    REv (RKL .ScopeV (b + 2 * ↑(fullPairsOT ts).length) (rc (fullPairsOT ts) ++ lr) r) P
  | [], b, lr, r, hk => by simpa [fullPairsOT] using hk
  | t :: ts, b, lr, r, hk => by
    have hfot : fullPairsOT (t :: ts) = fullPairsP t ++ fullPairsOT ts := rfl
    rw [hfot, rc_append, List.append_assoc]
    have hb : b + 2 * ↑(fullPairsP t ++ fullPairsOT ts).length =
        (b + 2 * ↑(fullPairsP t).length) + 2 * ↑(fullPairsOT ts).length := by
      rw [List.length_append]; omega
    rw [hb]
    refine scopeSkipFullOT ts (b + 2 * ↑(fullPairsP t).length) (rc (fullPairsP t) ++ lr) r ?_
    refine rev_of_pos (scopeSkipFullP t b lr (cells (fullPairsOT ts) ++ r) ?_)
    rwa [← List.append_assoc, ← cells_append, ← hfot]
end

/-! ## 5. Rightmost Leaf, Spine Depth, Checkpoints, & Tail Normalizer -/

mutual
def rightmostLeafP : PTerm → Label
  | .D v []        => v
  | .D _ (x :: xs) => rightmostLeafNE (x :: xs)

def rightmostLeafNE : List PTerm → Label
  | []           => .omega
  | [x]          => rightmostLeafP x
  | _ :: y :: ys => rightmostLeafNE (y :: ys)
end

def rightmostLeafOT : OT → Option Label
  | []      => none
  | x :: xs => some (rightmostLeafNE (x :: xs))

mutual
def rightSpineDepthP : PTerm → Nat
  | .D _ []        => 1
  | .D _ (x :: xs) => rightSpineDepthOT (x :: xs) + 1

def rightSpineDepthOT : List PTerm → Nat
  | []           => 0
  | [x]          => rightSpineDepthP x
  | _ :: y :: ys => rightSpineDepthOT (y :: ys)
end

def checkpointRole (a : OT) : Role :=
  match rightmostLeafOT a with
  | some .omega => .Omega0
  | _           => .TailFirstTag

/-- Settled normal checkpoint on `(a, p)` at origin `o` (`verify-paired-detour59.cjs` line 114). -/
def NormalCheckpoint (rc : RConfig) (a : OT) (p : Nat) (o : Int) : Prop :=
  rc.role = checkpointRole a ∧
  rc.head = o + ↑(contour a).length - 2 ∧
  rc.tape = tapeOf (contour a) p o

/-- Algebraic witness that `a` is an internal `0`-cut (`.D v (b0 ++ [.D (.fin 0) []])` on the
    rightmost spine), giving both the contour decomposition before/after leaf erasure and the
    fan-2 output contour equation up to `jTags`. -/
def InternalZeroSpec (a : OT) (outerPref : List Pr) (v : Label) (b0 : List PTerm) : Prop :=
  a ≠ [] ∧
  otDom a = .fan2 ∧
  stepConstOT a ≠ [] ∧
  AllNU outerPref ∧
  contourPairs a = outerPref ++ ([.pU] ++ numPairs v ++ fullPairsOT b0) ++ [.pU, .pN, .pN] ∧
  outerPref ++ fullPairsP (.D v b0) ++ ([.pU] ++ numPairs v ++ fullPairsOT b0) =
    contourPairs (stepConstOT a) ++ jTags (rightSpineDepthOT b0)

/-- Fused `positive-bare` / erased-leaf internal `0`-cut checkpoint (`ScopeV` at `o + |w| - 1`
    on `w = cells (outerPref ++ [.pU] ++ numPairs v ++ fullPairsOT b0)`). -/
def FusedZeroCheckpoint (rc : RConfig) (a : OT) (p : Nat) (o : Int) : Prop :=
  ∃ (outerPref : List Pr) (v : Label) (b0 : List PTerm),
    InternalZeroSpec a outerPref v b0 ∧
    let w := cells (outerPref ++ ([.pU] ++ numPairs v ++ fullPairsOT b0))
    rc.role = .ScopeV ∧
    rc.head = o + ↑w.length - 1 ∧
    rc.tape = tapeOf w p o

/-- Full role-level checkpoint predicate (`Even p` + normal or fused-zero checkpoint). -/
def AtCheckpoint (rc : RConfig) (a : OT) (p : Nat) : Prop :=
  p % 2 = 0 ∧ ∃ o : Int, NormalCheckpoint rc a p o ∨ FusedZeroCheckpoint rc a p o

theorem atCheckpoint_safe {rc : RConfig} {a : OT} {p : Nat}
    (h : AtCheckpoint rc a p) : isCapEndForbidden rc.role = false := by
  rcases h with ⟨_, o, hnorm | hfused⟩
  · rw [hnorm.1]
    unfold checkpointRole
    cases rightmostLeafOT a with
    | none => rfl
    | some lbl => cases lbl <;> rfl
  · rcases hfused with ⟨_, _, _, _, hr, _, _⟩
    rw [hr]; rfl

theorem atCheckpoint_nil_iff {rc : RConfig} {p : Nat} :
    AtCheckpoint rc [] p ↔ p % 2 = 0 ∧ ∃ o : Int, NormalCheckpoint rc [] p o := by
  unfold AtCheckpoint
  constructor
  · rintro ⟨hp, o, hn | ⟨_, _, _, hspec, _⟩⟩
    · exact ⟨hp, o, hn⟩
    · exact absurd rfl hspec.1
  · rintro ⟨hp, o, hn⟩
    exact ⟨hp, o, .inl hn⟩

/-! ### Structure of `rc (contourPairs a)` at the Rightmost Leaf & `tailNormalize` -/

def RcTailProp (lbl : Label) (W : List Pr) : Prop :=
  match lbl with
  | .omega => ∃ rest, rc W = true :: true :: rest
  | .fin _ => ∃ rest, rc W = false :: true :: false :: true :: rest

theorem rcTailProp_append_right {lbl : Label} {W1 W2 : List Pr}
    (h : RcTailProp lbl W2) : RcTailProp lbl (W1 ++ W2) := by
  cases lbl with
  | omega =>
    rcases h with ⟨rest, hrest⟩
    exact ⟨rest ++ rc W1, by rw [rc_append, hrest]; rfl⟩
  | fin _ =>
    rcases h with ⟨rest, hrest⟩
    exact ⟨rest ++ rc W1, by rw [rc_append, hrest]; rfl⟩

mutual
theorem contourPairsP_rc_tail : (t : PTerm) → RcTailProp (rightmostLeafP t) (contourPairsP t)
  | .D v [] => by
    cases v with
    | omega => exact ⟨[], rfl⟩
    | fin h =>
      dsimp only [rightmostLeafP, RcTailProp, contourPairsP, numPairs, contourPairs]
      have h2 : 2 * (h + 1) = 2 * h + 2 := by omega
      have hsplit := (replicate_add_eq (2 * h) 2 Pr.pN).symm
      rw [List.append_nil, List.singleton_append, rc_cons, h2, hsplit, rc_append]
      exact ⟨rc (List.replicate (2 * h) .pN) ++ [true, true], rfl⟩
  | .D v (x :: xs) => by
    simp only [rightmostLeafP, contourPairsP, List.append_assoc]
    exact rcTailProp_append_right (rcTailProp_append_right
      (contourPairsNE_rc_tail (x :: xs) (List.cons_ne_nil _ _)))

theorem contourPairsNE_rc_tail : (ts : List PTerm) → ts ≠ [] →
    RcTailProp (rightmostLeafNE ts) (contourPairs ts)
  | [], h           => absurd rfl h
  | [x], _          => contourPairsP_rc_tail x
  | x :: y :: ys, _ => by
    dsimp only [rightmostLeafNE, contourPairs]
    exact rcTailProp_append_right (contourPairsNE_rc_tail (y :: ys) (List.cons_ne_nil _ _))
end

/-- Strip `k` trailing `J = [.pU, .pN]` pairs starting from `RKL .TailV`. -/
theorem stripJTags {P : RConfig → Prop} :
    (k : Nat) → (b : Int) → (lr : List Bool) →
    REv (RKL .TailV b lr []) P →
    REv (RKL .TailV (b + 4 * ↑k) (rc (jTags k) ++ lr) []) P
  | 0, b, lr, hk => by simpa [jTags] using hk
  | k + 1, b, lr, hk => by
    rw [jTags_succ_snoc, rc_append, List.append_assoc]
    change REv (RKL .TailV (b + 4 * ↑(k + 1))
      (false :: true :: true :: true :: (rc (jTags k) ++ lr)) []) P
    refine evLL rfl <| evLL rfl <| evLL rfl <| evLL rfl ?_
    have hb : b + 4 * ↑(k + 1) - 1 - 1 - 1 - 1 = b + 4 * ↑k := by omega
    rw [hb]
    have hpad : RKL .TailV (b + 4 * ↑k) (rc (jTags k) ++ lr) [false, false, false, false] =
        RKL .TailV (b + 4 * ↑k) (rc (jTags k) ++ lr) [] :=
      RKL_padR_rep .TailV (b + 4 * ↑k) (rc (jTags k) ++ lr) [] 4
    rw [hpad]
    exact stripJTags k b lr hk

/-- Universal `FindDone` + `jTags k` normalizer: from `RKR .FindDone` anywhere inside
    `contourPairs a' ++ jTags k` (`a' ≠ []`), scans right to blank exterior, strips `jTags k`,
    and settles at `NormalCheckpoint rc' a' p o`! -/
theorem tailNormalize {a' : OT} (hne : a' ≠ []) (k p : Nat) (o : Int)
    (wLeft wRight : List Pr)
    (hsplit : wLeft ++ wRight = contourPairs a' ++ jTags k) :
    REvPos
      (RKR .FindDone (o + 2 * ↑wLeft.length)
        (rc wLeft ++ ([false, false] ++ rc (List.replicate p .pN))) (cells wRight))
      (fun rc' => NormalCheckpoint rc' a' p o) := by
  have hall : AllNU (contourPairs a' ++ jTags k) :=
    AllNU_append (AllNU_contourPairs a') (AllNU_jTags k)
  have hwRight : AllNU wRight := by
    have h1 : ∀ {u v : List Pr}, AllNU (u ++ v) → AllNU v := by
      intro u v h
      induction u with
      | nil => exact h
      | cons _ _ ih => exact ih h.2
    exact h1 (hsplit ▸ hall)
  have hpad2 : RKR .FindDone (o + 2 * ↑wLeft.length)
      (rc wLeft ++ ([false, false] ++ rc (List.replicate p .pN))) (cells wRight) =
    RKR .FindDone (o + 2 * ↑wLeft.length)
      (rc wLeft ++ ([false, false] ++ rc (List.replicate p .pN))) (cells wRight ++ [false, false]) :=
    (RKR_padR_rep _ _ _ _ 2).symm
  rw [hpad2]
  refine revPos_bind_right
    (scanPairsR .FindDone .FindDonestep0 hwRight (o + 2 * ↑wLeft.length)
      (rc wLeft ++ ([false, false] ++ rc (List.replicate p .pN))) [false, false]
      (rev_done rfl)) ?_
  intro _ rfl
  have hrc_tot : rc wRight ++ (rc wLeft ++ ([false, false] ++ rc (List.replicate p .pN))) =
      rc (jTags k) ++ (rc (contourPairs a') ++ ([false, false] ++ rc (List.replicate p .pN))) := by
    rw [← List.append_assoc, ← rc_append, hsplit, rc_append, List.append_assoc]
  have hpos_tot : o + 2 * ↑wLeft.length + 2 * ↑wRight.length =
      o + 2 * ↑(contourPairs a').length + 4 * ↑k := by
    have hl := congrArg List.length hsplit
    simp only [List.length_append, jTags_length] at hl
    omega
  rw [hrc_tot, hpos_tot]
  -- FindDone(0) -> TailBeforeV(0) -> TailEraseX(0) -> TailV
  refine posRR rfl <| evRL rfl <| evLL rfl ?_
  have hb1 : o + 2 * ↑(contourPairs a').length + 4 * ↑k + 1 - 1 =
      (o + 2 * ↑(contourPairs a').length) + 4 * ↑k := by omega
  rw [hb1]
  have hpad_tv : RKL .TailV ((o + 2 * ↑(contourPairs a').length) + 4 * ↑k)
      (rc (jTags k) ++ (rc (contourPairs a') ++ ([false, false] ++ rc (List.replicate p .pN))))
      [false, false] =
    RKL .TailV ((o + 2 * ↑(contourPairs a').length) + 4 * ↑k)
      (rc (jTags k) ++ (rc (contourPairs a') ++ ([false, false] ++ rc (List.replicate p .pN)))) [] :=
    RKL_padR_rep _ _ _ [] 2
  rw [hpad_tv]
  refine stripJTags k (o + 2 * ↑(contourPairs a').length)
    (rc (contourPairs a') ++ ([false, false] ++ rc (List.replicate p .pN))) ?_
  cases a' with
  | nil => exact absurd rfl hne
  | cons x xs =>
    have htail := contourPairsNE_rc_tail (x :: xs) (List.cons_ne_nil _ _)
    dsimp only [NormalCheckpoint, checkpointRole, rightmostLeafOT]
    cases hlbl : rightmostLeafNE (x :: xs) <;> rw [hlbl] at htail
    · -- `.fin _` leaf: `rc (contourPairs (x :: xs))` starts with `false :: true :: ...`
      rcases htail with ⟨rest, hrest⟩
      rw [hrest, List.cons_append]
      refine evLL rfl (rev_done ?_)
      dsimp only [RKL]
      refine ⟨rfl, ?_, ?_⟩
      · rw [contour_eq_cells, cells_length]; omega
      · rw [tapeOf_eq_zipperTape, contour_eq_cells]
        have hsh := zipperTape_shift_cells (contourPairs (x :: xs)) o
          ([false, false] ++ rc (List.replicate p .pN)) []
        rw [List.append_nil] at hsh
        rw [← hsh, hrest, List.cons_append]
        have hb : o + 2 * ↑(contourPairs (x :: xs)).length =
            (o + 2 * ↑(contourPairs (x :: xs)).length - 1) + 1 := by omega
        conv => rhs; rw [hb]
        exact (zipperTape_shift _ false _ []).symm
    · -- `.omega` leaf: `rc (contourPairs (x :: xs))` starts with `true :: true :: rest`
      rcases htail with ⟨rest, hrest⟩
      rw [hrest, List.cons_append]
      refine evLL rfl (rev_done ?_)
      dsimp only [RKL]
      refine ⟨rfl, ?_, ?_⟩
      · rw [contour_eq_cells, cells_length]; omega
      · rw [tapeOf_eq_zipperTape, contour_eq_cells]
        have hsh := zipperTape_shift_cells (contourPairs (x :: xs)) o
          ([false, false] ++ rc (List.replicate p .pN)) []
        rw [List.append_nil] at hsh
        rw [← hsh, hrest, List.cons_append]
        have hb : o + 2 * ↑(contourPairs (x :: xs)).length =
            (o + 2 * ↑(contourPairs (x :: xs)).length - 1) + 1 := by omega
        conv => rhs; rw [hb]
        exact (zipperTape_shift _ true _ []).symm

/-! ## 6. Universal `Src` Pair-Copier (`srcCopyLoop`) -/

/-- One pair-copy cycle from `RKR .Src` across fixed `E = [false, true]` followed by `m0 :: mRest ++ out`
    (with `NU m0`), advancing `done` and `out` by `[q]`. -/
theorem srcCopyOne {q m0 : Pr} {rem' done mRest out : List Pr} {ePos : Int} {leftBase : List Bool}
    {P : RConfig → Prop}
    (hq : NU q) (hrem' : AllNU rem') (hm0 : NU m0) (hmRest : AllNU mRest) (hout : AllNU out)
    (hk : REv
      (RKR .Src (ePos - 2 * ↑rem'.length) (rc (done ++ [q]) ++ leftBase)
        (cells rem' ++ [false, true] ++ cells (m0 :: mRest) ++ cells (out ++ [q]))) P) :
    REvPos
      (RKR .Src (ePos - 2 * ↑(q :: rem').length) (rc done ++ leftBase)
        (cells (q :: rem') ++ [false, true] ++ cells (m0 :: mRest) ++ cells out)) P := by
  have hmo_NU : AllNU ((m0 :: mRest) ++ out) := AllNU_append ⟨hm0, hmRest⟩ hout
  have hrest_NU : AllNU (mRest ++ out) := AllNU_append hmRest hout
  rcases hq with rfl | rfl
  · -- Copy `.pN = (1, 0)` via `Out0`
    rw [← RKR_padR_rep _ _ _ _ 3]
    have hcellsN : cells (.pN :: rem') ++ [false, true] ++ cells (m0 :: mRest) ++ cells out ++ List.replicate 3 false =
        true :: false :: (cells rem' ++ ([false, true] ++ cells (m0 :: mRest) ++ (cells out ++ [false, false, false]))) := by
      simp [cells_cons, fb, sb, List.replicate, List.append_assoc]
    rw [hcellsN]
    refine posRR rfl <| evRR rfl ?_
    have hb0 : ePos - 2 * ↑(Pr.pN :: rem').length + 1 + 1 = ePos - 2 * ↑rem'.length := by simp; omega
    rw [hb0]
    refine scanPairsR .Out0 .Out0step0 hrem' (ePos - 2 * ↑rem'.length)
      (false :: false :: (rc done ++ leftBase))
      ([false, true] ++ cells (m0 :: mRest) ++ (cells out ++ [false, false, false])) ?_
    have hbE : ePos - 2 * ↑rem'.length + 2 * ↑rem'.length = ePos := by omega
    rw [hbE]
    simp only [List.cons_append, List.nil_append, cells_cons, fb_of_NU hm0]
    refine evRR rfl <| evRR rfl <| evRR rfl ?_
    have hbE4 : ePos + 1 + 1 + 1 + 1 = ePos + 4 := by omega
    have hstepM0 : REv (RKR .Out0 (ePos + 4)
        (sb m0 :: true :: true :: false :: (rc rem' ++ (false :: false :: (rc done ++ leftBase))))
        (cells (mRest ++ out) ++ [false, false, false])) P →
      REv (RKR .Out0step0 (ePos + 1 + 1 + 1)
        (true :: true :: false :: (rc rem' ++ (false :: false :: (rc done ++ leftBase))))
        (sb m0 :: (cells mRest ++ (cells out ++ [false, false, false])))) P := by
      rw [cells_append, List.append_assoc]
      cases sb m0
      · exact fun h => evRR rfl (by rwa [hbE4])
      · exact fun h => evRR rfl (by rwa [hbE4])
    apply hstepM0
    refine scanPairsR .Out0 .Out0step0 hrest_NU (ePos + 4)
      (sb m0 :: true :: true :: false :: (rc rem' ++ (false :: false :: (rc done ++ leftBase))))
      [false, false, false] ?_
    -- At blank exterior: Out0(0) -> OutGate0(0) -> ProbeH0(0) -> CommitZeroV(0) -> FillOutputT(0) -> ReturnFromNewTile0
    refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
    have hbRet : ePos + 4 + 2 * ↑(mRest ++ out).length + 1 + 1 - 1 - 1 =
        (ePos + 2) + 2 * ↑((m0 :: mRest) ++ out).length := by simp [List.length_append]; omega
    have hrcRet : rc (mRest ++ out) ++ (sb m0 :: true :: true :: false :: (rc rem' ++ (false :: false :: (rc done ++ leftBase)))) =
        rc ((m0 :: mRest) ++ out) ++ (true :: false :: (rc rem' ++ (false :: false :: (rc done ++ leftBase)))) := by
      simp [List.cons_append, rc_cons, fb_of_NU hm0, List.append_assoc]
    rw [hbRet, hrcRet]
    refine scanPairsL .ReturnFromNewTile0 .BackToEnd hmo_NU ((ePos + 2) + 2 * ↑((m0 :: mRest) ++ out).length)
      (true :: false :: (rc rem' ++ (false :: false :: (rc done ++ leftBase))))
      [true, false, false] ?_
    have hbBackE : (ePos + 2 + 2 * ↑((m0 :: mRest) ++ out).length) - 2 * ↑((m0 :: mRest) ++ out).length =
        ePos + 2 := by omega
    rw [hbBackE]
    -- ReturnFromNewTile0(1) -> BackToEnd(0) -> BackModeV(1) -> WalkPastFixedE(1) -> BeforeEOwner0
    refine evLL rfl <| evLR rfl <| evRL rfl <| evLL rfl ?_
    have hbBef : ePos + 2 - 1 - 1 = ePos := by omega
    rw [hbBef]
    refine scanPairsL .BeforeEOwner0 .BackToLoan hrem' ePos (false :: false :: (rc done ++ leftBase))
      (false :: true :: (cells ((m0 :: mRest) ++ out) ++ [true, false, false])) ?_
    -- Repay `.pN` loan: BeforeEOwner0(0) -> BackToLoan(0) -> FollowingRepaid0(0) -> Src
    refine evLL rfl <| evLR rfl <| evRR rfl ?_
    have hbFin : ePos - 2 * ↑rem'.length - 1 + 1 = ePos - 2 * ↑rem'.length := by omega
    rw [hbFin]
    have hrcFin : false :: true :: (rc done ++ leftBase) = rc (done ++ [.pN]) ++ leftBase := by
      rw [rc_snoc]; rfl
    have hcellsFin : cells rem' ++ (false :: true :: (cells ((m0 :: mRest) ++ out) ++ [true, false, false])) =
        (cells rem' ++ [false, true] ++ cells (m0 :: mRest) ++ cells (out ++ [.pN])) ++ [false] := by
      simp [cells_append, cells_cons, fb, sb, List.append_assoc]
    rw [hrcFin, hcellsFin, RKR_padR]
    exact hk
  · -- Copy `.pU = (1, 1)` via `Out1`
    rw [← RKR_padR_rep _ _ _ _ 3]
    have hcellsU : cells (.pU :: rem') ++ [false, true] ++ cells (m0 :: mRest) ++ cells out ++ List.replicate 3 false =
        true :: true :: (cells rem' ++ ([false, true] ++ cells (m0 :: mRest) ++ (cells out ++ [false, false, false]))) := by
      simp [cells_cons, fb, sb, List.replicate, List.append_assoc]
    rw [hcellsU]
    refine posRR rfl <| evRR rfl ?_
    have hb0 : ePos - 2 * ↑(Pr.pU :: rem').length + 1 + 1 = ePos - 2 * ↑rem'.length := by simp; omega
    rw [hb0]
    refine scanPairsR .Out1 .Out1step0 hrem' (ePos - 2 * ↑rem'.length)
      (true :: false :: (rc done ++ leftBase))
      ([false, true] ++ cells (m0 :: mRest) ++ (cells out ++ [false, false, false])) ?_
    have hbE : ePos - 2 * ↑rem'.length + 2 * ↑rem'.length = ePos := by omega
    rw [hbE]
    simp only [List.cons_append, List.nil_append, cells_cons, fb_of_NU hm0]
    refine evRR rfl <| evRR rfl <| evRR rfl ?_
    have hbE4 : ePos + 1 + 1 + 1 + 1 = ePos + 4 := by omega
    have hstepM0 : REv (RKR .Out1 (ePos + 4)
        (sb m0 :: true :: true :: false :: (rc rem' ++ (true :: false :: (rc done ++ leftBase))))
        (cells (mRest ++ out) ++ [false, false, false])) P →
      REv (RKR .Out1step0 (ePos + 1 + 1 + 1)
        (true :: true :: false :: (rc rem' ++ (true :: false :: (rc done ++ leftBase))))
        (sb m0 :: (cells mRest ++ (cells out ++ [false, false, false])))) P := by
      rw [cells_append, List.append_assoc]
      cases sb m0
      · exact fun h => evRR rfl (by rwa [hbE4])
      · exact fun h => evRR rfl (by rwa [hbE4])
    apply hstepM0
    refine scanPairsR .Out1 .Out1step0 hrest_NU (ePos + 4)
      (sb m0 :: true :: true :: false :: (rc rem' ++ (true :: false :: (rc done ++ leftBase))))
      [false, false, false] ?_
    -- At blank exterior: Out1(0) -> PeekOneV(0) -> OneZeroNextT(0) -> PayPreissuedV(1) -> FillOutputT(0) -> ReturnFromNewTile0
    refine evRR rfl <| evRR rfl <| evRL rfl <| evLL rfl <| evLL rfl ?_
    have hbRet : ePos + 4 + 2 * ↑(mRest ++ out).length + 1 + 1 - 1 - 1 =
        (ePos + 2) + 2 * ↑((m0 :: mRest) ++ out).length := by simp [List.length_append]; omega
    have hrcRet : rc (mRest ++ out) ++ (sb m0 :: true :: true :: false :: (rc rem' ++ (true :: false :: (rc done ++ leftBase)))) =
        rc ((m0 :: mRest) ++ out) ++ (true :: false :: (rc rem' ++ (true :: false :: (rc done ++ leftBase)))) := by
      simp [List.cons_append, rc_cons, fb_of_NU hm0, List.append_assoc]
    rw [hbRet, hrcRet]
    refine scanPairsL .ReturnFromNewTile0 .BackToEnd hmo_NU ((ePos + 2) + 2 * ↑((m0 :: mRest) ++ out).length)
      (true :: false :: (rc rem' ++ (true :: false :: (rc done ++ leftBase))))
      [true, true, false] ?_
    have hbBackE : (ePos + 2 + 2 * ↑((m0 :: mRest) ++ out).length) - 2 * ↑((m0 :: mRest) ++ out).length =
        ePos + 2 := by omega
    rw [hbBackE]
    refine evLL rfl <| evLR rfl <| evRL rfl <| evLL rfl ?_
    have hbBef : ePos + 2 - 1 - 1 = ePos := by omega
    rw [hbBef]
    refine scanPairsL .BeforeEOwner0 .BackToLoan hrem' ePos (true :: false :: (rc done ++ leftBase))
      (false :: true :: (cells ((m0 :: mRest) ++ out) ++ [true, true, false])) ?_
    -- Repay `.pU` loan: BeforeEOwner0(1) -> BackToLoan(0) -> FollowingRepaid0(1) -> Src
    refine evLL rfl <| evLR rfl <| evRR rfl ?_
    have hbFin : ePos - 2 * ↑rem'.length - 1 + 1 = ePos - 2 * ↑rem'.length := by omega
    rw [hbFin]
    have hrcFin : true :: true :: (rc done ++ leftBase) = rc (done ++ [.pU]) ++ leftBase := by
      rw [rc_snoc]; rfl
    have hcellsFin : cells rem' ++ (false :: true :: (cells ((m0 :: mRest) ++ out) ++ [true, true, false])) =
        (cells rem' ++ [false, true] ++ cells (m0 :: mRest) ++ cells (out ++ [.pU])) ++ [false] := by
      simp [cells_append, cells_cons, fb, sb, List.append_assoc]
    rw [hrcFin, hcellsFin, RKR_padR]
    exact hk

/-- Copy an entire `rem : List Pr` (`AllNU rem`) from `RKR .Src` up to fixed `E = [false, true]`,
    stopping at `RKR .Src ePos` ready for `Src(0) -> SrcEndV`! -/
theorem srcCopyLoop {P : RConfig → Prop} :
    {rem : List Pr} → AllNU rem →
    {done mRest out : List Pr} → {m0 : Pr} → {ePos : Int} → {leftBase : List Bool} →
    AllNU done → NU m0 → AllNU mRest → AllNU out →
    REv (RKR .Src ePos (rc (done ++ rem) ++ leftBase)
      ([false, true] ++ cells (m0 :: mRest) ++ cells (out ++ rem))) P →
    REv (RKR .Src (ePos - 2 * ↑rem.length) (rc done ++ leftBase)
      (cells rem ++ [false, true] ++ cells (m0 :: mRest) ++ cells out)) P
  | [], _, _, _, _, _, _, _, _, _, _, _, hk => by
    simpa using hk
  | q :: rem', ⟨hq, hrem'⟩, done, mRest, out, m0, ePos, leftBase, hdone, hm0, hmRest, hout, hk => by
    refine rev_of_pos (srcCopyOne hq hrem' hm0 hmRest hout ?_)
    have hdone' : AllNU (done ++ [q]) := AllNU_append hdone ⟨hq, trivial⟩
    have hout' : AllNU (out ++ [q]) := AllNU_append hout ⟨hq, trivial⟩
    refine srcCopyLoop hrem' hdone' hm0 hmRest hout' ?_
    simpa [List.append_assoc] using hk

/-! ## 7. Algebraic Hydra Step Classification & Decomposition Theorems -/

mutual
theorem pDom_of_rightmostLeaf : (t : PTerm) →
    (rightmostLeafP t = .omega ↔ pDom t = .omega) ∧
    (rightmostLeafP t = .fin 0 → pDom t = .one ∨ pDom t = .fan2) ∧
    (∀ u : Nat, rightmostLeafP t = .fin (u + 1) → pDom t = .fan2 ∨ pDom t = .typed u)
  | .D v [] => by
    cases v with
    | omega => simp [rightmostLeafP, pDom]
    | fin h =>
      cases h with
      | zero => simp [rightmostLeafP, pDom]
      | succ u => simp [rightmostLeafP, pDom]
  | .D v (x :: xs) => by
    obtain ⟨ihOm, ih0, ihPos⟩ := neDom_of_rightmostLeaf (x :: xs) (List.cons_ne_nil _ _)
    simp only [rightmostLeafP, pDom]
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · intro h; rw [ihOm.mp h]
      · intro h
        cases hd : otDom (x :: xs) <;> rw [hd] at h
        · nomatch h
        · nomatch h
        · nomatch h
        · exact ihOm.mpr hd
        · cases v <;> simp at h; split at h <;> nomatch h
    · intro h0
      rcases ih0 h0 with hd | hd <;> rw [hd] <;> exact .inr rfl
    · intro u hu
      rcases ihPos u hu with hd | hd
      · rw [hd]; exact .inl rfl
      · rw [hd]
        cases v with
        | omega => exact .inr rfl
        | fin v0 =>
          by_cases hv : v0 ≤ u
          · simp [hv]
          · simp [hv]

theorem neDom_of_rightmostLeaf : (ts : List PTerm) → ts ≠ [] →
    (rightmostLeafNE ts = .omega ↔ otDom ts = .omega) ∧
    (rightmostLeafNE ts = .fin 0 → otDom ts = .one ∨ otDom ts = .fan2) ∧
    (∀ u : Nat, rightmostLeafNE ts = .fin (u + 1) → otDom ts = .fan2 ∨ otDom ts = .typed u)
  | [], h           => absurd rfl h
  | [x], _          => pDom_of_rightmostLeaf x
  | _ :: y :: ys, _ => neDom_of_rightmostLeaf (y :: ys) (List.cons_ne_nil _ _)
end

theorem hydra_step_classify {a a' : OT} {p p' : Nat} {isOm : Bool}
    (hs : hydraStep a p = some (a', p', isOm)) :
    a ≠ [] ∧
    ((rightmostLeafOT a = some .omega ∧ otDom a = .omega ∧ a' = stepOmegaOT (p / 2) a ∧ p' = p + 2 ∧ isOm = true) ∨
     (rightmostLeafOT a = some (.fin 0) ∧ a' = stepConstOT a ∧ p' = p ∧ isOm = false) ∨
     (∃ u : Nat, rightmostLeafOT a = some (.fin (u + 1)) ∧ otDom a = .fan2 ∧ a' = stepConstOT a ∧ p' = p ∧ isOm = false)) := by
  cases a with
  | nil => simp [hydraStep, otDom] at hs
  | cons x xs =>
    refine ⟨List.cons_ne_nil _ _, ?_⟩
    obtain ⟨hOm, h0, hPos⟩ := neDom_of_rightmostLeaf (x :: xs) (List.cons_ne_nil _ _)
    unfold hydraStep at hs
    cases hlbl : rightmostLeafNE (x :: xs)
    · -- `.fin h`
      rename_i h
      cases h with
      | zero =>
        rcases h0 hlbl with hd | hd <;> rw [hd] at hs <;> injection hs with ht
        · injection ht with ha' ht2; injection ht2 with hp' hisOm
          exact .inr (.inl ⟨by simp [rightmostLeafOT, hlbl], ha'.symm, hp'.symm, hisOm.symm⟩)
        · injection ht with ha' ht2; injection ht2 with hp' hisOm
          exact .inr (.inl ⟨by simp [rightmostLeafOT, hlbl], ha'.symm, hp'.symm, hisOm.symm⟩)
      | succ u =>
        rcases hPos u hlbl with hd | hd
        · rw [hd] at hs; injection hs with ht
          injection ht with ha' ht2; injection ht2 with hp' hisOm
          exact .inr (.inr ⟨u, by simp [rightmostLeafOT, hlbl], hd, ha'.symm, hp'.symm, hisOm.symm⟩)
        · rw [hd] at hs; nomatch hs
    · -- `.omega`
      have hd := hOm.mp hlbl
      rw [hd] at hs; injection hs with ht
      injection ht with ha' ht2; injection ht2 with hp' hisOm
      exact .inl ⟨by simp [rightmostLeafOT, hlbl], hd, ha'.symm, hp'.symm, hisOm.symm⟩

/-! ### 7A. Omega Step Decomposition -/

theorem stepOmega_nonempty : (k : Nat) → {a : OT} → a ≠ [] → stepOmegaOT k a ≠ []
  | _, [x], _ => by cases x with | D _ b => cases b <;> simp [stepOmegaOT, stepOmegaP]
  | _, _ :: _ :: _, _ => by simp [stepOmegaOT]

mutual
theorem contourPairsP_stepOmega (k : Nat) : (t : PTerm) →
    rightmostLeafP t = .omega →
    contourPairs (stepOmegaP k t) = contourPairsP t ++ numPairs (.fin k)
  | .D v [], h => by
    dsimp only [rightmostLeafP] at h
    subst h
    simp [stepOmegaP, contourPairs, contourPairsP, numPairs]
  | .D v (x :: xs), h => by
    dsimp only [rightmostLeafP] at h
    simp only [stepOmegaP, contourPairs, contourPairsP,
      contourPairsNE_stepOmega k (x :: xs) (List.cons_ne_nil _ _) h, List.append_assoc]

theorem contourPairsNE_stepOmega (k : Nat) : (ts : List PTerm) → ts ≠ [] →
    rightmostLeafNE ts = .omega →
    contourPairs (stepOmegaOT k ts) = contourPairs ts ++ numPairs (.fin k)
  | [], hne, _       => absurd rfl hne
  | [x], _, h        => contourPairsP_stepOmega k x h
  | x :: y :: ys, _, h => by
    dsimp only [rightmostLeafNE] at h
    have hne : stepOmegaOT k (y :: ys) ≠ [] := stepOmega_nonempty k (List.cons_ne_nil _ _)
    rw [stepOmegaOT]
    cases hres : stepOmegaOT k (y :: ys) with
    | nil => exact absurd hres hne
    | cons z zs =>
      simp only [contourPairs, ← hres,
        contourPairsNE_stepOmega k (y :: ys) (List.cons_ne_nil _ _) h, List.append_assoc]
end

mutual
private theorem omega_split_P : (t : PTerm) →
    rightmostLeafP t = .omega →
    (t = .D .omega [] ∧ contourPairsP t = [.pU]) ∨
    (∃ mid : List Pr, AllNU mid ∧ contourPairsP t = (.pU :: mid) ++ [.pU])
  | .D v [], hl => by
    dsimp only [rightmostLeafP] at hl
    subst hl
    exact .inl ⟨rfl, rfl⟩
  | .D v (x :: xs), hl => by
    dsimp only [rightmostLeafP] at hl
    rcases omega_split_NE (x :: xs) (List.cons_ne_nil _ _) hl with h1 | ⟨mid, hmid, hcp⟩
    · refine .inr ⟨numPairs v, AllNU_numPairs v, ?_⟩
      simp [contourPairsP, h1]
    · refine .inr ⟨numPairs v ++ (.pU :: mid),
        AllNU_append (AllNU_numPairs v) ⟨.inr rfl, hmid⟩, ?_⟩
      simp [contourPairsP, hcp, List.append_assoc]

private theorem omega_split_NE : (ts : List PTerm) → ts ≠ [] →
    rightmostLeafNE ts = .omega →
    contourPairs ts = [.pU] ∨
    (∃ mid : List Pr, AllNU mid ∧ contourPairs ts = (.pU :: mid) ++ [.pU])
  | [], hne, _       => absurd rfl hne
  | [x], _, hl       => by
    dsimp only [rightmostLeafNE, contourPairs] at hl ⊢
    rcases omega_split_P x hl with ⟨_, hcp⟩ | ⟨mid, hmid, hcp⟩
    · exact .inl hcp
    · exact .inr ⟨mid, hmid, hcp⟩
  | x :: y :: ys, _, hl => by
    dsimp only [rightmostLeafNE] at hl
    have hfp : ∃ fpRest, fullPairsP x = .pU :: fpRest ∧ AllNU fpRest := by
      cases x with
      | D vx bx =>
        exact ⟨numPairs vx ++ fullPairsOT bx ++ [.pU, .pN], rfl, (AllNU_fullPairsP (.D vx bx)).2⟩
    rcases hfp with ⟨fpRest, hfpEq, hfpNU⟩
    rcases omega_split_NE (y :: ys) (List.cons_ne_nil _ _) hl with h1 | ⟨mid, hmid, hcp⟩
    · refine .inr ⟨fpRest, hfpNU, ?_⟩
      simp [contourPairs, hfpEq, h1]
    · refine .inr ⟨fpRest ++ (.pU :: mid), AllNU_append hfpNU ⟨.inr rfl, hmid⟩, ?_⟩
      simp [contourPairs, hfpEq, hcp, List.append_assoc]
end

theorem hydra_omega_decomp {a : OT} (hin : InT0 a) (hom : rightmostLeafOT a = some .omega) :
    stepOmegaOT (0) a ≠ [] ∧
    ∃ mid : List Pr,
      AllNU mid ∧
      contourPairs a = (.pU :: mid) ++ [.pU] ∧
      ∀ k : Nat, stepOmegaOT k a ≠ [] ∧
        contourPairs (stepOmegaOT k a) = (.pU :: mid) ++ [.pU] ++ numPairs (.fin k) := by
  cases a with
  | nil => nomatch hom
  | cons x xs =>
    dsimp only [rightmostLeafOT] at hom
    injection hom with hl
    have hneA : x :: xs ≠ [] := List.cons_ne_nil _ _
    have hstep : ∀ k, contourPairs (stepOmegaOT k (x :: xs)) = contourPairs (x :: xs) ++ numPairs (.fin k) :=
      fun k => contourPairsNE_stepOmega k (x :: xs) hneA hl
    refine ⟨stepOmega_nonempty 0 hneA, ?_⟩
    cases xs with
    | nil =>
      rcases omega_split_P x hl with ⟨rfl, _⟩ | ⟨mid, hmid, hcp⟩
      · exact absurd (hin (.D .omega []) (.head [])) id
      · exact ⟨mid, hmid, hcp, fun k => ⟨stepOmega_nonempty k hneA, by rw [hstep k]; dsimp only [contourPairs]; rw [hcp]⟩⟩
    | cons y ys =>
      rcases omega_split_NE (x :: y :: ys) hneA hl with h1 | ⟨mid, hmid, hcp⟩
      · -- Impossible since `fullPairsP x` has length ≥ 3
        cases x with
        | D vx bx =>
          have hlen := congrArg List.length h1
          simp [contourPairs, fullPairsP] at hlen
      · exact ⟨mid, hmid, hcp, fun k => ⟨stepOmega_nonempty k hneA, by rw [hstep k, hcp]⟩⟩

/-! ### 7B. Zero Step (`rightmostLeafOT a = some (.fin 0)`) Decomposition -/

mutual
theorem fullPairsP_eq_contour_jTags : (t : PTerm) →
    fullPairsP t = contourPairsP t ++ jTags (rightSpineDepthP t)
  | .D v [] => by
    change [.pU] ++ numPairs v ++ [] ++ [.pU, .pN] =
      ([.pU] ++ numPairs v ++ []) ++ [.pU, .pN]
    simp
  | .D v (x :: xs) => by
    have ih := fullPairsNE_eq_contour_jTags (x :: xs) (List.cons_ne_nil _ _)
    have hd : rightSpineDepthP (.D v (x :: xs)) = rightSpineDepthOT (x :: xs) + 1 := rfl
    rw [hd, jTags_succ_snoc]
    simp only [fullPairsP, contourPairsP, ih, List.append_assoc]

theorem fullPairsNE_eq_contour_jTags : (ts : List PTerm) → ts ≠ [] →
    fullPairsOT ts = contourPairs ts ++ jTags (rightSpineDepthOT ts)
  | [], hne          => absurd rfl hne
  | [x], _           => by
    change fullPairsP x ++ [] = contourPairsP x ++ jTags (rightSpineDepthP x)
    rw [List.append_nil]
    exact fullPairsP_eq_contour_jTags x
  | x :: y :: ys, _  => by
    have ih := fullPairsNE_eq_contour_jTags (y :: ys) (List.cons_ne_nil _ _)
    change fullPairsP x ++ fullPairsOT (y :: ys) =
      (fullPairsP x ++ contourPairs (y :: ys)) ++ jTags (rightSpineDepthOT (y :: ys))
    rw [ih, List.append_assoc]
end

theorem fullPairsOT_eq_contour_jTags {xs : List PTerm} (hne : xs ≠ []) :
    fullPairsOT xs = contourPairs xs ++ jTags (rightSpineDepthOT xs) :=
  fullPairsNE_eq_contour_jTags xs hne

theorem dropLast_append_singleton {α : Type} : (xs : List α) → (z : α) →
    dropLast (xs ++ [z]) = xs
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: ys, z => congrArg (x :: ·) (dropLast_append_singleton (y :: ys) z)

theorem stepConstOT_append_rootZero : (xs : List PTerm) →
    stepConstOT (xs ++ [.D (.fin 0) []]) = xs
  | [] => rfl
  | [_] => rfl
  | x :: y :: ys => congrArg (x :: ·) (stepConstOT_append_rootZero (y :: ys))

theorem contourPairs_stepConstOT_cons {x : PTerm} {ys : List PTerm}
    (hne : stepConstOT ys ≠ []) :
    contourPairs (x :: stepConstOT ys) = fullPairsP x ++ contourPairs (stepConstOT ys) := by
  cases hsc : stepConstOT ys with
  | nil => exact absurd hsc hne
  | cons _ _ => rfl

mutual
theorem zero_decomp_P : (t : PTerm) →
    rightmostLeafP t = .fin 0 →
    (t = .D (.fin 0) [] ∧ pDom t = .one) ∨
    (pDom t = .fan2 ∧ stepConstP t ≠ [] ∧
      ∃ (outerPref : List Pr) (v : Label) (b0 : List PTerm),
        AllNU outerPref ∧
        contourPairsP t = outerPref ++ ([.pU] ++ numPairs v ++ fullPairsOT b0) ++ [.pU, .pN, .pN] ∧
        outerPref ++ fullPairsP (.D v b0) ++ ([.pU] ++ numPairs v ++ fullPairsOT b0) =
          contourPairs (stepConstP t) ++ jTags (rightSpineDepthOT b0))
  | .D v [], h => by
    dsimp only [rightmostLeafP] at h
    subst h
    exact .inl ⟨rfl, rfl⟩
  | .D v (x :: xs), h => by
    dsimp only [rightmostLeafP] at h
    rcases zero_decomp_NE (x :: xs) (List.cons_ne_nil _ _) h with ⟨b0, hb0Eq, hdom1⟩ |
      ⟨hdom2, hscNe, outerPref, w, b0, houterNU, hcp, hstep⟩
    · refine .inr ⟨by simp [pDom, hdom1], by simp [stepConstP, hdom1], [], v, b0, trivial, ?_, ?_⟩
      · rw [hb0Eq]
        simp [contourPairsP, contourPairs_append_nonempty b0 (List.cons_ne_nil _ _),
          contourPairs, numPairs, List.append_assoc]
      · have hdl : dropLast (x :: xs) = b0 := by
          rw [hb0Eq, dropLast_append_singleton]
        simp only [stepConstP, hdom1, hdl, List.nil_append, contourPairs, contourPairsP]
        cases b0 with
        | nil =>
          simp [fullPairsOT, contourPairs, rightSpineDepthOT, jTags]
        | cons z zs =>
          rw [fullPairsNE_eq_contour_jTags (z :: zs) (List.cons_ne_nil _ _)]
          simp [List.append_assoc]
    · refine .inr ⟨by simp [pDom, hdom2], by simp [stepConstP, hdom2],
        [.pU] ++ numPairs v ++ outerPref, w, b0,
        AllNU_append (AllNU_append AllNU_singleton_pU (AllNU_numPairs v)) houterNU, ?_, ?_⟩
      · simp only [contourPairsP, hcp, List.append_assoc]
      · simp only [stepConstP, hdom2, contourPairs, contourPairsP]
        have hstep' := congrArg (([.pU] ++ numPairs v) ++ ·) hstep
        simpa [List.append_assoc] using hstep'

theorem zero_decomp_NE : (ts : List PTerm) → ts ≠ [] →
    rightmostLeafNE ts = .fin 0 →
    (∃ b0 : List PTerm, ts = b0 ++ [.D (.fin 0) []] ∧ otDom ts = .one) ∨
    (otDom ts = .fan2 ∧ stepConstOT ts ≠ [] ∧
      ∃ (outerPref : List Pr) (v : Label) (b0 : List PTerm),
        AllNU outerPref ∧
        contourPairs ts = outerPref ++ ([.pU] ++ numPairs v ++ fullPairsOT b0) ++ [.pU, .pN, .pN] ∧
        outerPref ++ fullPairsP (.D v b0) ++ ([.pU] ++ numPairs v ++ fullPairsOT b0) =
          contourPairs (stepConstOT ts) ++ jTags (rightSpineDepthOT b0))
  | [], hne, _ => absurd rfl hne
  | [x], _, h => by
    dsimp only [rightmostLeafNE] at h
    rcases zero_decomp_P x h with ⟨rfl, hdom1⟩ | ⟨hdom2, hscNe, outerPref, v, b0, hNU, hcp, hst⟩
    · exact .inl ⟨[], rfl, hdom1⟩
    · refine .inr ⟨hdom2, ?_, outerPref, v, b0, hNU, hcp, ?_⟩
      · simp [stepConstOT, hdom2, hscNe]
      · simp only [stepConstOT, hdom2]
        exact hst
  | x :: y :: ys, _, h => by
    dsimp only [rightmostLeafNE] at h
    rcases zero_decomp_NE (y :: ys) (List.cons_ne_nil _ _) h with ⟨b0, hb0Eq, hdom1⟩ |
      ⟨hdom2, hscNe, outerPref, v, b0, hNU, hcp, hst⟩
    · exact .inl ⟨x :: b0, congrArg (x :: ·) hb0Eq, hdom1⟩
    · refine .inr ⟨hdom2, by simp [stepConstOT], fullPairsP x ++ outerPref, v, b0,
        AllNU_append (AllNU_fullPairsP x) hNU, ?_, ?_⟩
      · simp only [contourPairs, hcp, List.append_assoc]
      · simp only [stepConstOT]
        rw [contourPairs_stepConstOT_cons hscNe]
        have hst' := congrArg (fullPairsP x ++ ·) hst
        simpa [List.append_assoc] using hst'
end

/-- Complete decomposition of any `0`-cut (`rightmostLeafOT a = some (.fin 0)`):
    either an outer root `0`-delete `a = xs ++ [.D (.fin 0) []]` (`stepConstOT a = xs`),
    or an internal `0`-cut witnessing `InternalZeroSpec a outerPref v b0`. -/
theorem hydra_zero_decomp {a : OT} (h0 : rightmostLeafOT a = some (.fin 0)) :
    (∃ xs : List PTerm,
      a = xs ++ [.D (.fin 0) []] ∧
      stepConstOT a = xs ∧
      contourPairs a = fullPairsOT xs ++ [.pU, .pN, .pN] ∧
      (xs ≠ [] → fullPairsOT xs = contourPairs xs ++ jTags (rightSpineDepthOT xs))) ∨
    (∃ (outerPref : List Pr) (v : Label) (b0 : List PTerm),
      InternalZeroSpec a outerPref v b0) := by
  cases a with
  | nil => nomatch h0
  | cons x xs =>
    dsimp only [rightmostLeafOT] at h0
    injection h0 with hl
    rcases zero_decomp_NE (x :: xs) (List.cons_ne_nil _ _) hl with ⟨b0, hb0Eq, _⟩ |
      ⟨hdom2, hscNe, outerPref, v, b0, hNU, hcp, hst⟩
    · left
      refine ⟨b0, hb0Eq, ?_, ?_, fun hne => fullPairsOT_eq_contour_jTags hne⟩
      · rw [hb0Eq, stepConstOT_append_rootZero]
      · rw [hb0Eq, contourPairs_append_nonempty b0 (List.cons_ne_nil _ _)]
        rfl
    · right
      exact ⟨outerPref, v, b0, List.cons_ne_nil _ _, hdom2, hscNe, hNU, hcp, hst⟩

/-! ### 7C. Positive Step (`rightmostLeafOT a = some (.fin (u + 1))`) Decomposition -/

/-- One rejected scope item between the accepted donor `.D (.fin v)` (`v ≤ u`) and the
    active leaf `.D (.fin (u + 1)) []`: either a closed left sibling `t`, an open `Ω`
    ancestor, or an open finite ancestor `.D (.fin w0)` with `u + 1 ≤ w0`. -/
inductive RejItem (u : Nat) where
  | closedSib : PTerm → RejItem u
  | openOmega : RejItem u
  | openGe    : (w0 : Nat) → u + 1 ≤ w0 → RejItem u

def RejItem.pairs {u : Nat} : RejItem u → List Pr
  | .closedSib t => fullPairsP t
  | .openOmega   => [.pU]
  | .openGe w0 _ => [.pU] ++ numPairs (.fin w0)

def rejItemsPairs {u : Nat} : List (RejItem u) → List Pr
  | []           => []
  | item :: rest => item.pairs ++ rejItemsPairs rest

theorem rejItemsPairs_append {u : Nat} : (xs ys : List (RejItem u)) →
    rejItemsPairs (xs ++ ys) = rejItemsPairs xs ++ rejItemsPairs ys
  | [], _       => rfl
  | x :: xs, ys => by simp [rejItemsPairs, rejItemsPairs_append xs ys, List.append_assoc]

theorem RejItem.allNU {u : Nat} : (item : RejItem u) → AllNU item.pairs
  | .closedSib t => AllNU_fullPairsP t
  | .openOmega   => AllNU_singleton_pU
  | .openGe w0 _ => AllNU_append AllNU_singleton_pU (AllNU_numPairs (.fin w0))

theorem AllNU_rejItemsPairs {u : Nat} : (items : List (RejItem u)) → AllNU (rejItemsPairs items)
  | []           => trivial
  | item :: rest => AllNU_append item.allNU (AllNU_rejItemsPairs rest)

theorem RejItem.starts_pU {u : Nat} : (item : RejItem u) →
    ∃ tail : List Pr, item.pairs = .pU :: tail ∧ AllNU tail
  | .closedSib (.D v b) =>
    ⟨numPairs v ++ fullPairsOT b ++ [.pU, .pN], rfl, (AllNU_fullPairsP (.D v b)).2⟩
  | .openOmega => ⟨[], rfl, trivial⟩
  | .openGe w0 _ => ⟨numPairs (.fin w0), rfl, AllNU_numPairs (.fin w0)⟩

theorem rejItemsPairs_cons_pU {u : Nat} (item : RejItem u) (rest : List (RejItem u)) :
    ∃ dpRest : List Pr,
      rejItemsPairs (item :: rest) = .pU :: dpRest ∧ AllNU dpRest := by
  obtain ⟨tail, htail, hNU⟩ := item.starts_pU
  exact ⟨tail ++ rejItemsPairs rest,
    by simp [rejItemsPairs, htail, List.cons_append],
    AllNU_append hNU (AllNU_rejItemsPairs rest)⟩

theorem subTypedOT_nonempty_of_z {z : OT} (hz : z ≠ []) :
    (x : PTerm) → (xs : List PTerm) → subTypedOT z (x :: xs) ≠ []
  | .D _ [], []       => hz
  | .D _ (_ :: _), [] => List.cons_ne_nil _ _
  | _, _ :: _         => List.cons_ne_nil _ _

private def UncaughtSpec (u : Nat) (ts : List PTerm) : Prop :=
  ∃ items : List (RejItem u),
    contourPairs ts = rejItemsPairs items ++ ([.pU] ++ numPairs (.fin (u + 1))) ∧
    (∀ {z : OT}, z ≠ [] → contourPairs (subTypedOT z ts) = rejItemsPairs items ++ contourPairs z) ∧
    ((items = [] ∧ subTypedOT [] ts = [] ∧ ts = [.D (.fin (u + 1)) []]) ∨
     (items ≠ [] ∧ subTypedOT [] ts ≠ [] ∧
      ∃ k : Nat, rejItemsPairs items = contourPairs (subTypedOT [] ts) ++ jTags k))

private def CaughtSpec (u : Nat) (a : OT) : Prop :=
  a ≠ [] ∧ otDom a = .fan2 ∧ stepConstOT a ≠ [] ∧
  ∃ (outerPref : List Pr) (v : Nat) (items : List (RejItem u)),
    v ≤ u ∧
    AllNU outerPref ∧
    contourPairs a = outerPref ++ ([.pU] ++ numPairs (.fin v)) ++
      rejItemsPairs items ++ ([.pU] ++ numPairs (.fin (u + 1))) ∧
    ((items = [] ∧ InternalZeroSpec (stepConstOT a) (outerPref ++ ([.pU] ++ numPairs (.fin v))) (.fin u) []) ∨
     (items ≠ [] ∧ ∃ k : Nat,
      outerPref ++ ([.pU] ++ numPairs (.fin v)) ++ rejItemsPairs items ++
        ([.pU] ++ numPairs (.fin u)) ++ rejItemsPairs items =
      contourPairs (stepConstOT a) ++ jTags k))

private theorem caughtSpec_wrap_D {u : Nat} (v : Label) {x : PTerm} {xs : List PTerm}
    (hc : CaughtSpec u (x :: xs)) : CaughtSpec u [.D v (x :: xs)] := by
  rcases hc with ⟨_, hdom, _, outerPref, v0, items, hv0, hNU, hcp, hbranch⟩
  refine ⟨List.cons_ne_nil _ _, by simp [otDom, pDom, hdom], by simp [stepConstOT, pDom, stepConstP, hdom],
    [.pU] ++ numPairs v ++ outerPref, v0, items, hv0,
    AllNU_append (AllNU_append AllNU_singleton_pU (AllNU_numPairs v)) hNU,
    by simp [contourPairs, contourPairsP, hcp, List.append_assoc], ?_⟩
  have hscEq : stepConstOT [.D v (x :: xs)] = [.D v (stepConstOT (x :: xs))] := by
    simp [stepConstOT, pDom, stepConstP, hdom]
  rcases hbranch with ⟨rfl, hiz⟩ | ⟨hne, k, heq⟩
  · left
    refine ⟨rfl, ?_⟩
    rcases hiz with ⟨hscNeZ, hdomZ, _, hNUZ, hcpZ, hstZ⟩
    rw [hscEq]
    cases hsc : stepConstOT (x :: xs) with
    | nil => exact absurd hsc hscNeZ
    | cons z zs =>
      rw [hsc] at hdomZ hcpZ hstZ
      refine ⟨List.cons_ne_nil _ _, by simp [otDom, pDom, hdomZ], by simp [stepConstOT, pDom, stepConstP, hdomZ],
        by rw [List.append_assoc]; exact AllNU_append (AllNU_append AllNU_singleton_pU (AllNU_numPairs v)) hNUZ,
        by simp [contourPairs, contourPairsP, hcpZ, List.append_assoc], ?_⟩
      simp only [stepConstOT, pDom, stepConstP, hdomZ, contourPairs, contourPairsP]
      have hstZ' := congrArg (([.pU] ++ numPairs v) ++ ·) hstZ
      simpa [List.append_assoc] using hstZ'
  · right
    refine ⟨hne, k, ?_⟩
    rw [hscEq]
    simp only [contourPairs, contourPairsP]
    have heq' := congrArg (([.pU] ++ numPairs v) ++ ·) heq
    simpa [List.append_assoc] using heq'

private theorem caughtSpec_cons {u : Nat} (x : PTerm) {y : PTerm} {ys : List PTerm}
    (hc : CaughtSpec u (y :: ys)) : CaughtSpec u (x :: y :: ys) := by
  rcases hc with ⟨_, hdom, hscNe, outerPref, v0, items, hv0, hNU, hcp, hbranch⟩
  have hscEq : stepConstOT (x :: y :: ys) = x :: stepConstOT (y :: ys) := rfl
  refine ⟨List.cons_ne_nil _ _, hdom, List.cons_ne_nil _ _,
    fullPairsP x ++ outerPref, v0, items, hv0,
    AllNU_append (AllNU_fullPairsP x) hNU,
    by simp [contourPairs, hcp, List.append_assoc], ?_⟩
  rcases hbranch with ⟨rfl, hiz⟩ | ⟨hne, k, heq⟩
  · left
    refine ⟨rfl, ?_⟩
    rcases hiz with ⟨_, hdomZ, hscNeZ, hNUZ, hcpZ, hstZ⟩
    rw [hscEq]
    have hdomCons : otDom (x :: stepConstOT (y :: ys)) = .fan2 := by
      cases hsc : stepConstOT (y :: ys) with
      | nil => exact absurd hsc hscNe
      | cons _ _ => rw [hsc] at hdomZ; exact hdomZ
    have hscCons : stepConstOT (x :: stepConstOT (y :: ys)) = x :: stepConstOT (stepConstOT (y :: ys)) := by
      cases hsc : stepConstOT (y :: ys) with
      | nil => exact absurd hsc hscNe
      | cons _ _ => rfl
    refine ⟨List.cons_ne_nil _ _, hdomCons,
      by rw [hscCons]; exact List.cons_ne_nil _ _,
      by rw [List.append_assoc]; exact AllNU_append (AllNU_fullPairsP x) hNUZ,
      by rw [contourPairs_stepConstOT_cons hscNe, hcpZ]; simp [List.append_assoc], ?_⟩
    rw [hscCons, contourPairs_stepConstOT_cons hscNeZ]
    have hstZ' := congrArg (fullPairsP x ++ ·) hstZ
    simpa [List.append_assoc] using hstZ'
  · right
    refine ⟨hne, k, ?_⟩
    rw [hscEq, contourPairs_stepConstOT_cons hscNe]
    have heq' := congrArg (fullPairsP x ++ ·) heq
    simpa [List.append_assoc] using heq'

mutual
private theorem pos_decomp_P (u : Nat) : (t : PTerm) →
    rightmostLeafP t = .fin (u + 1) →
    (pDom t = .typed u ∧ UncaughtSpec u [t]) ∨
    CaughtSpec u [t]
  | .D v [], h => by
    dsimp only [rightmostLeafP] at h
    subst h
    left
    refine ⟨rfl, [], ?_, ?_, .inl ⟨rfl, rfl, rfl⟩⟩
    · simp [rejItemsPairs, contourPairs, contourPairsP]
    · intro z _; simp [rejItemsPairs, subTypedOT, subTypedP]
  | .D v (x :: xs), h => by
    dsimp only [rightmostLeafP] at h
    rcases pos_decomp_NE u (x :: xs) (List.cons_ne_nil _ _) h with ⟨hdomU, items, hcp, hsub, hcases⟩ | hcaught
    · cases v with
      | omega =>
        left
        refine ⟨by simp [pDom, hdomU], .openOmega :: items, ?_, ?_, ?_⟩
        · simp [rejItemsPairs, RejItem.pairs, contourPairs, contourPairsP, numPairs, hcp]
        · intro z hz
          simp [rejItemsPairs, RejItem.pairs, subTypedOT, subTypedP, contourPairs, contourPairsP,
            numPairs, hsub hz]
        · right
          refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
          rcases hcases with ⟨rfl, hb0Nil, _⟩ | ⟨_, _, k, hk⟩
          · refine ⟨0, ?_⟩
            simp [rejItemsPairs, RejItem.pairs, subTypedOT, subTypedP, hb0Nil,
              contourPairs, contourPairsP, numPairs, jTags]
          · refine ⟨k, ?_⟩
            simp [rejItemsPairs, RejItem.pairs, subTypedOT, subTypedP,
              contourPairs, contourPairsP, numPairs, hk]
      | fin v0 =>
        by_cases hv0 : v0 ≤ u
        · -- Catching donor `.D (.fin v0) (x :: xs)`!
          right
          have hpDom : pDom (.D (.fin v0) (x :: xs)) = .fan2 := by
            simp [pDom, hdomU, hv0]
          refine ⟨List.cons_ne_nil _ _, hpDom, by simp [stepConstOT, hpDom, stepConstP, hdomU],
            [], v0, items, hv0, trivial,
            by simp [contourPairs, contourPairsP, hcp, List.append_assoc], ?_⟩
          rcases hcases with ⟨rfl, hb0Nil, htsEq⟩ | ⟨hne, hb0Ne, k, hk⟩
          · -- `bare` case (`items = []`, `x :: xs = [.D (.fin (u + 1)) []]`)!
            left
            refine ⟨rfl, ?_⟩
            have hscEq : stepConstOT [.D (.fin v0) (x :: xs)] =
                [.D (.fin v0) [.D (.fin u) oneOT]] := by
              rw [htsEq]
              simp [stepConstOT, pDom, otDom, stepConstP, hv0, subTypedOT, subTypedP]
            rw [hscEq]
            refine ⟨List.cons_ne_nil _ _, rfl, List.cons_ne_nil _ _,
              by simpa using AllNU_append AllNU_singleton_pU (AllNU_numPairs (.fin v0)), ?_, ?_⟩
            · simp [oneOT, contourPairs, contourPairsP, fullPairsOT, numPairs, List.append_assoc]
            · simp [oneOT, stepConstOT, pDom, otDom, stepConstP, dropLast,
                contourPairs, contourPairsP, fullPairsP, fullPairsOT, rightSpineDepthOT, jTags, List.append_assoc]
          · -- `nonbare` case (`items ≠ []`, `b0 = subTypedOT [] (x :: xs) ≠ []`)!
            right
            refine ⟨hne, k, ?_⟩
            have hb0Empty : (subTypedOT [] (x :: xs)).isEmpty = false := by
              cases hne0 : subTypedOT [] (x :: xs) with
              | nil => exact absurd hne0 hb0Ne
              | cons _ _ => rfl
            let z : OT := [.D (.fin u) (subTypedOT [] (x :: xs))]
            have hscEq : stepConstOT [.D (.fin v0) (x :: xs)] =
                [.D (.fin v0) (subTypedOT z (x :: xs))] := by
              simp [stepConstOT, hpDom, stepConstP, hdomU, hb0Empty, z]
            rw [hscEq]
            simp only [contourPairs, contourPairsP, hsub (List.cons_ne_nil _ _), z]
            calc
              [] ++ ([.pU] ++ numPairs (.fin v0)) ++ rejItemsPairs items ++
                  ([.pU] ++ numPairs (.fin u)) ++ rejItemsPairs items
                = ([.pU] ++ numPairs (.fin v0)) ++ rejItemsPairs items ++
                    ([.pU] ++ numPairs (.fin u)) ++ (contourPairs (subTypedOT [] (x :: xs)) ++ jTags k) := by
                  rw [hk]; simp [List.append_assoc]
              _ = ([.pU] ++ numPairs (.fin v0) ++
                    (rejItemsPairs items ++ ([.pU] ++ numPairs (.fin u) ++ contourPairs (subTypedOT [] (x :: xs))))) ++
                  jTags k := by
                  simp [List.append_assoc]
        · -- `u + 1 ≤ v0`: rejected finite ancestor!
          have hw0 : u + 1 ≤ v0 := by omega
          left
          refine ⟨by simp [pDom, hdomU, hv0], .openGe v0 hw0 :: items, ?_, ?_, ?_⟩
          · simp [rejItemsPairs, RejItem.pairs, contourPairs, contourPairsP, hcp, List.append_assoc]
          · intro z hz
            simp [rejItemsPairs, RejItem.pairs, subTypedOT, subTypedP, contourPairs, contourPairsP,
              hsub hz, List.append_assoc]
          · right
            refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
            rcases hcases with ⟨rfl, hb0Nil, _⟩ | ⟨_, _, k, hk⟩
            · refine ⟨0, ?_⟩
              simp [rejItemsPairs, RejItem.pairs, subTypedOT, subTypedP, hb0Nil,
                contourPairs, contourPairsP, jTags]
            · refine ⟨k, ?_⟩
              simp [rejItemsPairs, RejItem.pairs, subTypedOT, subTypedP,
                contourPairs, contourPairsP, hk, List.append_assoc]
    · right
      exact caughtSpec_wrap_D v hcaught

private theorem pos_decomp_NE (u : Nat) : (ts : List PTerm) → ts ≠ [] →
    rightmostLeafNE ts = .fin (u + 1) →
    (otDom ts = .typed u ∧ UncaughtSpec u ts) ∨
    CaughtSpec u ts
  | [], hne, _  => absurd rfl hne
  | [x], _, h   => pos_decomp_P u x h
  | x :: y :: ys, _, h => by
    dsimp only [rightmostLeafNE] at h
    rcases pos_decomp_NE u (y :: ys) (List.cons_ne_nil _ _) h with ⟨hdomU, items, hcp, hsub, hcases⟩ | hcaught
    · left
      refine ⟨hdomU, .closedSib x :: items, ?_, ?_, ?_⟩
      · simp [rejItemsPairs, RejItem.pairs, contourPairs, hcp, List.append_assoc]
      · intro z hz
        have hneSub := subTypedOT_nonempty_of_z hz y ys
        have hconsCp : contourPairs (x :: subTypedOT z (y :: ys)) =
            fullPairsP x ++ contourPairs (subTypedOT z (y :: ys)) := by
          cases h1 : subTypedOT z (y :: ys) with
          | nil => exact absurd h1 hneSub
          | cons _ _ => rfl
        simp [rejItemsPairs, RejItem.pairs, subTypedOT, hconsCp, hsub hz, List.append_assoc]
      · right
        refine ⟨List.cons_ne_nil _ _, List.cons_ne_nil _ _, ?_⟩
        rcases hcases with ⟨rfl, hb0Nil, _⟩ | ⟨_, hb0Ne, k, hk⟩
        · refine ⟨rightSpineDepthP x, ?_⟩
          simp [rejItemsPairs, RejItem.pairs, subTypedOT, hb0Nil,
            contourPairs, fullPairsP_eq_contour_jTags x]
        · refine ⟨k, ?_⟩
          have hconsCp : contourPairs (x :: subTypedOT [] (y :: ys)) =
              fullPairsP x ++ contourPairs (subTypedOT [] (y :: ys)) := by
            cases h1 : subTypedOT [] (y :: ys) with
            | nil => exact absurd h1 hb0Ne
            | cons _ _ => rfl
          simp [rejItemsPairs, RejItem.pairs, subTypedOT, hconsCp, hk, List.append_assoc]
    · right
      exact caughtSpec_cons x hcaught
end

/-- Complete decomposition of any valid positive finite step (`otDom a = .fan2` and
    `rightmostLeafOT a = some (.fin (u + 1))`). -/
theorem hydra_pos_decomp {a : OT} {u : Nat}
    (hdom : otDom a = .fan2)
    (hlbl : rightmostLeafOT a = some (.fin (u + 1))) :
    stepConstOT a ≠ [] ∧
    ∃ (outerPref : List Pr) (v : Nat) (items : List (RejItem u)),
      v ≤ u ∧
      AllNU outerPref ∧
      contourPairs a = outerPref ++ ([.pU] ++ numPairs (.fin v)) ++
        rejItemsPairs items ++ ([.pU] ++ numPairs (.fin (u + 1))) ∧
      ((items = [] ∧ InternalZeroSpec (stepConstOT a) (outerPref ++ ([.pU] ++ numPairs (.fin v))) (.fin u) []) ∨
       (items ≠ [] ∧ ∃ k : Nat,
        outerPref ++ ([.pU] ++ numPairs (.fin v)) ++ rejItemsPairs items ++
          ([.pU] ++ numPairs (.fin u)) ++ rejItemsPairs items =
        contourPairs (stepConstOT a) ++ jTags k)) := by
  cases a with
  | nil => nomatch hlbl
  | cons x xs =>
    dsimp only [rightmostLeafOT] at hlbl
    injection hlbl with hl
    rcases pos_decomp_NE u (x :: xs) (List.cons_ne_nil _ _) hl with ⟨hdomU, _⟩ | hcaught
    · rw [hdom] at hdomU; nomatch hdomU
    · exact ⟨hcaught.2.2.1, hcaught.2.2.2⟩

/-! ## 8. Interface Between `PositiveCompare` and `PositiveCopy` (`PosCompareHandoff`) -/

/-- Exact mid-phase configuration at `RKL .RecoverHFinalV` after `PositiveCompare` accepts
    the nearest ancestor `.D (.fin v)` (`v ≤ u`) and restores all comparison marks! -/
def PosCompareHandoff (u v : Nat) (outerPref dp : List Pr) (p : Nat) (o : Int) (cfg : RConfig) : Prop :=
  let donorHdr := outerPref ++ ([.pU] ++ numPairs (.fin v))
  let bankLR := [false, false] ++ rc (List.replicate p .pN)
  match dp with
  | [] =>
    cfg = RKL .RecoverHFinalV (o + 2 * ↑donorHdr.length + 2)
      (true :: false :: (rc donorHdr ++ bankLR))
      (cells (numPairs (.fin u)) ++ [false, true])
  | .pU :: dpRest =>
    cfg = RKL .RecoverHFinalV (o + 2 * ↑(donorHdr.length + dp.length) + 2)
      (true :: true :: (rc dpRest ++ (true :: false :: (rc donorHdr ++ bankLR))))
      (cells (numPairs (.fin u)) ++ [false, true])
  | _ :: _ => False

end BuchholzBeeper.Machine59

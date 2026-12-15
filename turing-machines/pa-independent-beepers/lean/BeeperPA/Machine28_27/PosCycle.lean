import BeeperPA.Machine28_27.PosPhases

/-!
# Shared Positive Dispatch Cycle (`PosCycle`) for `M28` and `M27`

Combines:
1. Multi-round comparator loops (`round_pass`, `rounds`, `round_fail_setup`) and offset-`k`
   copy loops (`copy_paid_loop`, `copy_all_rounds`), proving `machine_positive_raw`.
2. Combinatorial copy-to-candidate bridge (`seqRange`, `cyc`, `blk`, `bl`, `truncStream_bl_spec`,
   `copy_rev`).
3. **Shared Positive Cycle (`pos_cycle_general`)**: for any `M` satisfying `PosCompatible M`
   and any non-empty prefix `A` (instantiated with `A = [1]` for `M28` and `A = [1, 0]` for `M27`),
   steps from `DSeq (A ++ [0] ++ Y ++ 0^z) h` to
   `DSeq (A ++ [0] ++ Worm.cand Y (z + 1) ++ 0^{r + 1}) (h - 4 - 2r)` in `1 ≤ dt ≤ 50 * (wormSize (Y ++ 0^z) + 2)^3`
   steps while satisfying `StepsPos` (never entering state `27` and never executing `(16, false)`).
-/

set_option autoImplicit false

namespace BeeperPA.Machine28_27

open BeeperPA

/-! ## 1. `blocksG` and `sumList` -/

def blocksG : List Nat → List Pr
  | []      => []
  | g :: gs => List.replicate g .pX ++ .pU :: blocksG gs

def sumList : List Nat → Nat
  | []      => 0
  | x :: xs => x + sumList xs

@[simp] theorem blocksG_nil : blocksG [] = [] := rfl
@[simp] theorem blocksG_cons (g : Nat) (gs : List Nat) :
    blocksG (g :: gs) = List.replicate g .pX ++ .pU :: blocksG gs := rfl

theorem blocksG_append : (G1 G2 : List Nat) →
    blocksG (G1 ++ G2) = blocksG G1 ++ blocksG G2
  | [], _       => rfl
  | g :: gs, G2 => by simp [blocksG_append gs G2, List.append_assoc]

@[simp] theorem blocksG_length : (G : List Nat) →
    (blocksG G).length = Worm.wormSize G
  | []      => rfl
  | g :: gs => by simp [blocksG_length gs, Worm.wormSize_cons]; omega

theorem AllXU_blocksG : (G : List Nat) → AllXU (blocksG G)
  | []      => trivial
  | g :: gs => AllXU_append (AllXU_replicate_pX g) ⟨.inr rfl, AllXU_blocksG gs⟩

@[simp] theorem sumList_nil : sumList [] = 0 := rfl
@[simp] theorem sumList_cons (x : Nat) (xs : List Nat) :
    sumList (x :: xs) = x + sumList xs := rfl

theorem sumList_append : (X Y : List Nat) →
    sumList (X ++ Y) = sumList X + sumList Y
  | [], _       => by simp
  | x :: xs, Y  => by simp [sumList_append xs Y]; omega

theorem sumList_reverse : (X : List Nat) → sumList X.reverse = sumList X
  | []      => rfl
  | x :: xs => by simp [sumList_append, sumList_reverse xs]; omega

theorem countX_blocksG : (G : List Nat) → countX (blocksG G) = sumList G
  | []      => rfl
  | g :: gs => by simp [countX_append, countX_blocksG gs]

/-! ## 2. Comparison Rounds (`round_pass`, `rounds`, `round_fail_setup`) -/

theorem round_pass {M : Spec.Machine} (hM : PosCompatible M)
    {N S : Nat} (P' : List Pr) (p c m g : Nat) (R : List Pr)
    (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hc : 1 ≤ c) (hg : c ≤ g) (hmS : p + (c - 1) + m ≤ S) (hgS : g ≤ S)
    (hk : EvPos M N (KR 18 (b + 2 * ↑g + 2)
      (rc ([.pG] ++ P' ++ [.pU] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++
           List.replicate 1 .pX ++ List.replicate (c - 1) .pG ++ List.replicate (g - c) .pX ++ [.pU]) ++ lr0)
      (cells R)) P) :
    EvPos M (N + (8 * S * S + 22 * S + 16)) (KR 18 b
      (rc ([.pG] ++ P' ++ [.pU] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate g .pX ++ .pU :: R))) P := by
  have hb_end : b + 2 * ↑(c - 1) + 2 * ↑(g - c) + 4 = b + 2 * ↑g + 2 := by omega
  have h1 := match_end hM ([Pr.pG] ++ P') (p + (c - 1) + m) (c - 1) (g - c) R b lr0 (by
    rw [hb_end]
    simpa [List.append_assoc] using hk)
  have hrew_r : cells (List.replicate (c - 1) .pG ++ .pX :: List.replicate (g - c) .pX ++ .pU :: R) =
      cells (List.replicate (0 + (c - 1)) .pG ++ List.replicate ((g - c) + 1) .pX ++ (.pU :: R)) := by
    rw [Nat.zero_add, List.replicate_succ]
  have hrew_l : rc ([.pG] ++ P' ++ [.pU] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU]) ++ lr0 =
      rc (([.pG] ++ P' ++ [.pU] ++ List.replicate p .pX) ++ List.replicate 0 .pG ++ List.replicate ((c - 1) + m) .pX ++ [.pU]) ++ lr0 := by
    have hpcm : p + (c - 1) + m = p + (c - 1 + m) := by omega
    rw [hpcm, ← replicate_add_eq p (c - 1 + m) Pr.pX]
    simp [List.append_assoc]
  rw [hrew_r, hrew_l] at h1
  have h2 := match_many hM ([Pr.pG] ++ P' ++ [Pr.pU] ++ List.replicate p Pr.pX) (Pr.pU :: R) b lr0 (c - 1) 0 m 0 (g - c + 1) h1
  have hrew_in_l :
      rc (([.pG] ++ P' ++ [.pU] ++ List.replicate p .pX) ++ List.replicate ((c - 1) + 0) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0 =
      rc ([.pG] ++ P' ++ [.pU] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0 := by
    simp [List.append_assoc]
  have hrew_in_r :
      cells (List.replicate 0 .pG ++ List.replicate ((c - 1) + (g - c + 1)) .pX ++ (.pU :: R)) =
      cells (List.replicate g .pX ++ .pU :: R) := by
    have hg_eq : (c - 1) + (g - c + 1) = g := by omega
    rw [hg_eq]; simp
  rw [hrew_in_l, hrew_in_r] at h2
  refine ev_mono ?_ h2
  have hcS : c - 1 ≤ S := by omega
  have h4S : 4 * (0 + (c - 1)) + 4 * (c - 1 + m) + 10 ≤ 8 * S + 10 := by omega
  have hmul : (c - 1) * (4 * (0 + (c - 1)) + 4 * (c - 1 + m) + 10) ≤ S * (8 * S + 10) :=
    Nat.mul_le_mul hcS h4S
  have hdist : S * (8 * S + 10) = 8 * S * S + 10 * S := by
    rw [Nat.mul_add, ← Nat.mul_assoc S 8 S, Nat.mul_comm S 8, Nat.mul_assoc 8 S S, Nat.mul_comm S 10]
  omega

theorem rounds {M : Spec.Machine} (hM : PosCompatible M)
    {N S : Nat} (c : Nat) (R : List Pr) (b_word : Int) (lr0 : List Bool)
    {P : Spec.Config → Prop} (hc : 1 ≤ c) :
    (G : List Nat) → (∀ g ∈ G, c ≤ g ∧ g ≤ S) →
    (P' : List Pr) → (p m : Nat) → AllXU P' → p + (c - 1) + m ≤ S →
    (∀ P'' p'' m'', AllXU P'' → p'' + (c - 1) + m'' ≤ S →
      P'' ++ [.pU] ++ List.replicate (p'' + (c - 1) + m'') .pX ++ [.pU] =
        P' ++ [.pU] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++ blocksG G →
      EvPos M N
        (KR 18 (b_word + 2 * ↑(P''.length + 1 + (p'' + (c - 1) + m'') + 1))
          (rc ([.pG] ++ P'' ++ [.pU] ++ List.replicate p'' .pX ++ List.replicate (c - 1) .pG ++ List.replicate m'' .pX ++ [.pU]) ++ lr0)
          (cells R)) P) →
    EvPos M (N + G.length * (8 * S * S + 22 * S + 16))
      (KR 18 (b_word + 2 * ↑(P'.length + 1 + (p + (c - 1) + m) + 1))
        (rc ([.pG] ++ P' ++ [.pU] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0)
        (cells (blocksG G ++ R))) P
  | [], _, P', p, m, hP', hmS, K => by
    simpa using K P' p m hP' hmS (by simp)
  | g :: gs, hG, P', p, m, hP', hmS, K => by
    obtain ⟨hcg, hgS⟩ := hG g (.head gs)
    let P_next := P' ++ [.pU] ++ List.replicate (p + (c - 1) + m) .pX
    let p_next := 1
    let m_next := g - c
    have hP_next : AllXU P_next :=
      AllXU_append (AllXU_append hP' ⟨.inr rfl, trivial⟩) (AllXU_replicate_pX _)
    have hm_next : p_next + (c - 1) + m_next ≤ S := by dsimp [p_next, m_next]; omega
    have ih := rounds hM c R b_word lr0 hc gs (fun x hx => hG x (.tail g hx))
      P_next p_next m_next hP_next hm_next (by
        intro P'' p'' m'' hP'' hm'' heq
        apply K P'' p'' m'' hP'' hm''
        rw [heq]
        dsimp [P_next, p_next, m_next]
        have hg_eq : 1 + (c - 1) + (g - c) = g := by omega
        rw [hg_eq]
        simp [List.append_assoc])
    have hb_next : b_word + 2 * ↑(P'.length + 1 + (p + (c - 1) + m) + 1) + 2 * ↑g + 2 =
        b_word + 2 * ↑(P_next.length + 1 + (p_next + (c - 1) + m_next) + 1) := by
      dsimp [P_next, p_next, m_next]; simp; omega
    have hrc_next :
        rc ([.pG] ++ P_next ++ [.pU] ++ List.replicate p_next .pX ++ List.replicate (c - 1) .pG ++ List.replicate m_next .pX ++ [.pU]) ++ lr0 =
        rc ([.pG] ++ P' ++ [.pU] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++
             List.replicate 1 .pX ++ List.replicate (c - 1) .pG ++ List.replicate (g - c) .pX ++ [.pU]) ++ lr0 := by
      dsimp [P_next, p_next, m_next]
    rw [← hb_next, hrc_next] at ih
    have hstep := round_pass hM (S := S) P' p c m g (blocksG gs ++ R)
      (b_word + 2 * ↑(P'.length + 1 + (p + (c - 1) + m) + 1)) lr0 hc hcg hmS hgS ih
    have hcells : cells (List.replicate g .pX ++ .pU :: (blocksG gs ++ R)) =
        cells (blocksG (g :: gs) ++ R) := by
      simp [blocksG_cons, List.append_assoc]
    rw [hcells] at hstep
    refine ev_mono ?_ hstep
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem round_fail_setup {M : Spec.Machine} (hM : PosCompatible M)
    {N S : Nat} (P'' : List Pr) (p'' c m'' t : Nat) (R : List Pr)
    (b_word : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (ht : t < c) (hcS : c ≤ S) (hmS : p'' + (c - 1) + m'' ≤ S)
    (hk : EvPos M N
      (KR 7 (b_word + 2 * ↑(P'' ++ [Pr.pU]).length)
        (rc ([.pG] ++ P'' ++ [.pU]) ++ lr0)
        (cells (List.replicate (p'' + (c - 1) + m'') .pX ++ [.pO] ++ List.replicate t .pX ++ .pU :: R))) P) :
    EvPos M (N + (8 * S * S + 16 * S + 8))
      (KR 18 (b_word + 2 * ↑(P''.length + 1 + (p'' + (c - 1) + m'') + 1))
        (rc ([.pG] ++ P'' ++ [.pU] ++ List.replicate p'' .pX ++ List.replicate (c - 1) .pG ++ List.replicate m'' .pX ++ [.pU]) ++ lr0)
        (cells (List.replicate t .pX ++ .pU :: R))) P := by
  let b := b_word + 2 * ↑(P''.length + 1 + (p'' + (c - 1) + m'') + 1)
  have hb_end : b - 2 * ↑(p'' + (c - 1 - t) + (t + m'')) - 2 = b_word + 2 * ↑(P'' ++ [Pr.pU]).length := by
    dsimp [b]; simp; omega
  have ham : p'' + (c - 1 - t) + (t + m'') = p'' + (c - 1) + m'' := by omega
  have h1 := fail_setup hM ([Pr.pG] ++ P'') p'' (c - 1 - t) (t + m'') t R b lr0 (by
    rw [hb_end, ham]
    simpa [List.append_assoc] using hk)
  have hrew_r : cells (List.replicate t .pG ++ .pU :: R) =
      cells (List.replicate (0 + t) .pG ++ List.replicate 0 .pX ++ (.pU :: R)) := by simp
  have hrew_l : rc ([.pG] ++ P'' ++ [.pU] ++ List.replicate p'' .pX ++ List.replicate (c - 1 - t) .pG ++ List.replicate (t + m'') .pX ++ [.pU]) ++ lr0 =
      rc (([.pG] ++ P'' ++ [.pU] ++ List.replicate p'' .pX) ++ List.replicate (c - 1 - t) .pG ++ List.replicate (t + m'') .pX ++ [.pU]) ++ lr0 := by
    simp [List.append_assoc]
  rw [hrew_r, hrew_l] at h1
  have h2 := match_many hM ([Pr.pG] ++ P'' ++ [Pr.pU] ++ List.replicate p'' Pr.pX) (Pr.pU :: R) b lr0 t (c - 1 - t) m'' 0 0 h1
  have hrew_in_l :
      rc (([.pG] ++ P'' ++ [.pU] ++ List.replicate p'' .pX) ++ List.replicate (t + (c - 1 - t)) .pG ++ List.replicate m'' .pX ++ [.pU]) ++ lr0 =
      rc ([.pG] ++ P'' ++ [.pU] ++ List.replicate p'' .pX ++ List.replicate (c - 1) .pG ++ List.replicate m'' .pX ++ [.pU]) ++ lr0 := by
    have ht_eq : t + (c - 1 - t) = c - 1 := by omega
    rw [ht_eq]
  have hrew_in_r :
      cells (List.replicate 0 .pG ++ List.replicate (t + 0) .pX ++ (.pU :: R)) =
      cells (List.replicate t .pX ++ .pU :: R) := by simp
  rw [hrew_in_l, hrew_in_r] at h2
  refine ev_mono ?_ h2
  have htS : t ≤ S := by omega
  have h4S : 4 * (0 + t) + 4 * (t + m'') + 10 ≤ 8 * S + 10 := by omega
  have hmul : t * (4 * (0 + t) + 4 * (t + m'') + 10) ≤ S * (8 * S + 10) :=
    Nat.mul_le_mul htS h4S
  have hdist : S * (8 * S + 10) = 8 * S * S + 10 * S := by
    rw [Nat.mul_add, ← Nat.mul_assoc S 8 S, Nat.mul_comm S 8, Nat.mul_assoc 8 S S, Nat.mul_comm S 10]
  omega

/-! ## 3. Offset-`k` Copy Algebra (`cpy`, `mkw`, `iter`) and `copy_all_rounds` -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x     => x
  | n + 1, x => f (iter f n x)

theorem iter_succ_right {α : Type} (f : α → α) : (n : Nat) → (x : α) →
    iter f (n + 1) x = iter f n (f x)
  | 0, _     => rfl
  | n + 1, x => congrArg f (iter_succ_right f n x)

def cpy (k : Nat) (W : List Pr) : List Pr :=
  W.getD (k - 1) .pX :: W

def mkw (k : Nat) (W : List Pr) : List Pr :=
  W.take k ++ match W.drop k with
    | []     => []
    | p :: t => mark p :: t

theorem take_len_append {α : Type} : (U V : List α) → (U ++ V).take U.length = U
  | [], _      => rfl
  | x :: xs, V => by simp [take_len_append xs V]

theorem drop_len_append {α : Type} : (U V : List α) → (U ++ V).drop U.length = V
  | [], _      => rfl
  | _ :: xs, V => by simp [drop_len_append xs V]

theorem getD_len_append {α : Type} : (U V : List α) → (x d : α) →
    (U ++ x :: V).getD U.length d = x
  | [], _, _, _      => rfl
  | _ :: xs, V, x, d => getD_len_append xs V x d

theorem mkw_split (A : List Pr) (p : Pr) (W2 : List Pr) :
    mkw A.length (A ++ p :: W2) = A ++ mark p :: W2 := by
  unfold mkw
  rw [take_len_append, drop_len_append]

theorem decomp2 : (n : Nat) → (W : List Pr) → n + 1 < W.length →
    ∃ W1 src p W2, W = W1 ++ src :: p :: W2 ∧ W1.length = n
  | 0, p1 :: p2 :: W2, _ => ⟨[], p1, p2, W2, rfl, rfl⟩
  | 0, [], h             => by simp at h
  | 0, [_], h            => by simp at h
  | _ + 1, [], h         => by simp at h
  | n + 1, x :: ws, h    => by
    obtain ⟨W1, src, p, W2, rfl, hlen⟩ := decomp2 n ws (by simp at h; omega)
    exact ⟨x :: W1, src, p, W2, rfl, by simp [hlen]⟩

theorem decomp1 : (n : Nat) → (W : List Pr) → n < W.length →
    ∃ A p W2, W = A ++ p :: W2 ∧ A.length = n
  | 0, p :: W2, _     => ⟨[], p, W2, rfl, rfl⟩
  | 0, [], h          => by simp at h
  | _ + 1, [], h      => by simp at h
  | n + 1, x :: ws, h => by
    obtain ⟨A, p, W2, rfl, hlen⟩ := decomp1 n ws (by simp at h; omega)
    exact ⟨x :: A, p, W2, rfl, by simp [hlen]⟩

theorem XU_getD : {W : List Pr} → AllXU W → (i : Nat) → XU (W.getD i .pX)
  | [], _, _                 => .inl rfl
  | _ :: _, ⟨hp, _⟩, 0       => hp
  | _ :: _, ⟨_, hws⟩, i + 1  => XU_getD hws i

theorem AllXU_cpy (k : Nat) {W : List Pr} (hW : AllXU W) : AllXU (cpy k W) :=
  ⟨XU_getD hW (k - 1), hW⟩

theorem AllXU_iter_cpy (k : Nat) : (n : Nat) → {W : List Pr} → AllXU W →
    AllXU (iter (cpy k) n W)
  | 0, _, hW     => hW
  | n + 1, _, hW => AllXU_cpy k (AllXU_iter_cpy k n hW)

@[simp] theorem iter_cpy_length (k : Nat) : (n : Nat) → (W : List Pr) →
    (iter (cpy k) n W).length = n + W.length
  | 0, W     => by simp [iter]
  | n + 1, W => by simp [iter, cpy, iter_cpy_length k n W]; omega

theorem countX_take_cpy {k : Nat} (hk : 1 ≤ k) {W : List Pr} (hlen : k ≤ W.length) :
    countX ((cpy k W).take k) = countX (W.take k) := by
  obtain ⟨W1, src, W2, rfl, hW1⟩ := decomp1 (k - 1) W (by omega)
  have hk_eq : k = (W1 ++ [src]).length := by simp [hW1]; omega
  have hcpy : cpy k (W1 ++ src :: W2) = (src :: W1) ++ src :: W2 := by
    unfold cpy
    have hidx : k - 1 = W1.length := by omega
    rw [hidx, getD_len_append]
    rfl
  rw [hcpy]
  have h1 : ((src :: W1) ++ src :: W2).take k = src :: W1 := by
    have hk2 : k = (src :: W1).length := by simp [hW1]; omega
    rw [hk2, take_len_append]
  have h2 : (W1 ++ src :: W2).take k = W1 ++ [src] := by
    have hassoc : W1 ++ src :: W2 = (W1 ++ [src]) ++ W2 := by simp
    rw [hassoc, hk_eq, take_len_append]
  rw [h1, h2]
  change countX ([src] ++ W1) = countX (W1 ++ [src])
  rw [countX_append, countX_append]
  omega

theorem countX_take_iter_cpy {k : Nat} (hk : 1 ≤ k) :
    (n : Nat) → {W : List Pr} → k ≤ W.length →
    countX ((iter (cpy k) n W).take k) = countX (W.take k)
  | 0, _, _ => rfl
  | n + 1, W, hlen => by
    have hlen_n : k ≤ (iter (cpy k) n W).length := by rw [iter_cpy_length]; omega
    rw [iter, countX_take_cpy hk hlen_n, countX_take_iter_cpy hk n hlen]

theorem copy_paid_loop {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (k : Nat) (hk1 : 1 ≤ k) {P : Spec.Config → Prop} :
    (rem : Nat) → (W : List Pr) → (b : Int) →
    k < W.length → AllXU W →
    EvPos M N (KR 7 (b - 2 * ↑(rem + 1)) [true]
      (cells (mkw k (iter (cpy k) (rem + 1) W)))) P →
    EvPos M (N + (rem + 1) * (4 * k + 10))
      (KR 7 b (rc [.pG] ++ rc (List.replicate rem .pO)) (cells (mkw k W))) P
  | 0, W, b, hlen, hW, hk => by
    obtain ⟨W1, src, p, W2, rfl, hW1_len⟩ := decomp2 (k - 1) W (by omega)
    obtain ⟨hW1, hsrc, hp, _⟩ := AllXU_split hW
    have hk_eq : k = (W1 ++ [src]).length := by simp [hW1_len]; omega
    have hmk_in : mkw k (W1 ++ src :: p :: W2) = (W1 ++ [src]) ++ mark p :: W2 := by
      have : W1 ++ src :: p :: W2 = (W1 ++ [src]) ++ p :: W2 := by simp
      rw [this, hk_eq, mkw_split]
    have hcpy : cpy k (W1 ++ src :: p :: W2) = src :: W1 ++ src :: p :: W2 := by
      unfold cpy
      have : k - 1 = W1.length := by omega
      rw [this, getD_len_append]; rfl
    have hmk_out : mkw k (cpy k (W1 ++ src :: p :: W2)) = src :: W1 ++ mark src :: p :: W2 := by
      rw [hcpy]
      have : k = (src :: W1).length := by simp [hW1_len]; omega
      rw [this]; exact mkw_split (src :: W1) src (p :: W2)
    have h1 := copy_back_exhausted hM W1 src (p :: W2) (b + 2 * ↑(W1 ++ [src]).length) hW1 hsrc (by
      have hb : (b + 2 * ↑(W1 ++ [src]).length) - 2 * ↑W1.length - 4 = b - 2 * ↑(0 + 1) := by
        simp; omega
      rw [hb, ← hmk_out]
      exact hk)
    have hrc : rc ([] ++ (W1 ++ [src])) ++ (rc [.pG] ++ rc (List.replicate 0 .pO)) =
        rc ([.pG] ++ W1 ++ [src]) := by
      rw [List.nil_append, rc_snoc, rc_snoc, rc_append [Pr.pG] W1, rc_singleton]
      simp [fb, sb]
    rw [← hrc] at h1
    have h2 := copy_fwd hM [] (W1 ++ [src]) p W2 b (rc [.pG] ++ rc (List.replicate 0 .pO))
      (AllXU_append hW1 ⟨hsrc, trivial⟩) hp h1
    rw [rc_nil, List.nil_append, ← hmk_in] at h2
    refine ev_mono ?_ h2
    simp only [List.length_append, List.length_singleton, hW1_len]
    omega
  | rem + 1, W, b, hlen, hW, hk => by
    obtain ⟨W1, src, p, W2, rfl, hW1_len⟩ := decomp2 (k - 1) W (by omega)
    obtain ⟨hW1, hsrc, hp, _⟩ := AllXU_split hW
    have hk_eq : k = (W1 ++ [src]).length := by simp [hW1_len]; omega
    have hmk_in : mkw k (W1 ++ src :: p :: W2) = (W1 ++ [src]) ++ mark p :: W2 := by
      have : W1 ++ src :: p :: W2 = (W1 ++ [src]) ++ p :: W2 := by simp
      rw [this, hk_eq, mkw_split]
    have hcpy : cpy k (W1 ++ src :: p :: W2) = src :: W1 ++ src :: p :: W2 := by
      unfold cpy
      have : k - 1 = W1.length := by omega
      rw [this, getD_len_append]; rfl
    have hmk_out : mkw k (cpy k (W1 ++ src :: p :: W2)) = src :: W1 ++ mark src :: p :: W2 := by
      rw [hcpy]
      have : k = (src :: W1).length := by simp [hW1_len]; omega
      rw [this]; exact mkw_split (src :: W1) src (p :: W2)
    have ih := copy_paid_loop hM k hk1 rem (cpy k (W1 ++ src :: p :: W2)) (b - 2)
      (by rw [hcpy]; simp at hlen ⊢; omega)
      (AllXU_cpy k hW)
      (by
        have hb : (b - 2) - 2 * ↑(rem + 1) = b - 2 * ↑(rem + 1 + 1) := by omega
        rw [hb, ← iter_succ_right]
        exact hk)
    have h1 := copy_back_paid hM W1 src (p :: W2) rem (b + 2 * ↑(W1 ++ [src]).length) hW1 hsrc (by
      have hb : (b + 2 * ↑(W1 ++ [src]).length) - 2 * ↑W1.length - 4 = b - 2 := by
        simp; omega
      rw [hb, ← hmk_out]
      exact ih)
    have hrc : rc ([] ++ (W1 ++ [src])) ++ (rc [.pG] ++ rc (List.replicate (rem + 1) .pO)) =
        rc ([.pG] ++ W1 ++ [src]) ++ rc (List.replicate (rem + 1) .pO) := by
      rw [List.nil_append, rc_snoc, rc_snoc, rc_append [Pr.pG] W1, rc_singleton]
      simp [fb, sb]
    rw [← hrc] at h1
    have h2 := copy_fwd hM [] (W1 ++ [src]) p W2 b (rc [.pG] ++ rc (List.replicate (rem + 1) .pO))
      (AllXU_append hW1 ⟨hsrc, trivial⟩) hp h1
    rw [rc_nil, List.nil_append, ← hmk_in] at h2
    refine ev_mono ?_ h2
    simp only [List.length_append, List.length_singleton, hW1_len]
    have hmul : (rem + 1 + 1) * (4 * k + 10) = (rem + 1) * (4 * k + 10) + (4 * k + 10) :=
      Nat.succ_mul (rem + 1) _
    omega

theorem copy_all_rounds {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (WL WR Y : List Pr) (z : Nat) (b_word : Int)
    {P : Spec.Config → Prop}
    (hWL : AllXU WL) (hWR : AllXU WR) (hY : AllXU Y) (hne : (WL ++ WR).length ≥ 1)
    (hk : EvPos M N
      (KR 7 (b_word - 2 * ↑(z + 1)) [true]
        (cells (mkw (WL ++ WR).length (iter (cpy (WL ++ WR).length) (z + 1)
          ((WL ++ WR) ++ .pU :: Y))))) P) :
    EvPos M (N + (z + 1) * (4 * (WL ++ WR).length + 10))
      (KR 7 (b_word + 2 * ↑WL.length)
        (rc ([.pG] ++ WL) ++ rc (List.replicate z .pO))
        (cells (WR ++ mark .pU :: Y))) P := by
  let A := WL ++ WR
  let k := A.length
  have hA_def : A = WL ++ WR := rfl
  have hk_wlwr : k = (WL ++ WR).length := rfl
  have hA : AllXU A := AllXU_append hWL hWR
  obtain ⟨W1, src, hnil, hA_eq, hW1_len⟩ := decomp1 (k - 1) A (by omega)
  have hnil_eq : hnil = [] := by
    have hlenA : A.length = (W1 ++ src :: hnil).length := congrArg List.length hA_eq
    simp [hW1_len] at hlenA
    have h0 : hnil.length = 0 := by omega
    cases hnil with
    | nil => rfl
    | cons _ _ => simp at h0
  subst hnil_eq
  obtain ⟨hW1, hsrc, _⟩ := AllXU_split (hA_eq ▸ hA)
  let W0 := A ++ .pU :: Y
  have hW0 : AllXU W0 := AllXU_append hA ⟨.inr rfl, hY⟩
  have hcpy : cpy k W0 = src :: W1 ++ src :: .pU :: Y := by
    dsimp [W0]
    rw [hA_eq]
    unfold cpy
    have : k - 1 = W1.length := by omega
    have hassoc : (W1 ++ [src]) ++ .pU :: Y = W1 ++ src :: .pU :: Y := by simp
    rw [hassoc, this, getD_len_append]
  have hmk_out : mkw k (cpy k W0) = src :: W1 ++ mark src :: .pU :: Y := by
    rw [hcpy]
    have : k = (src :: W1).length := by simp [hW1_len]; omega
    rw [this]; exact mkw_split (src :: W1) src (.pU :: Y)
  cases z with
  | zero =>
    have h1 := copy_back_exhausted hM W1 src (.pU :: Y) (b_word + 2 * ↑k) hW1 hsrc (by
      have hb : (b_word + 2 * ↑k) - 2 * ↑W1.length - 4 = b_word - 2 * ↑(0 + 1) := by omega
      rw [hb, ← hmk_out]
      exact hk)
    have hrc : rc (([.pG] ++ WL) ++ WR) ++ rc (List.replicate 0 .pO) =
        rc ([.pG] ++ W1 ++ [src]) := by
      have : ([.pG] ++ WL) ++ WR = [.pG] ++ A := by rw [hA_def]; simp
      rw [this, hA_eq]; simp
    rw [← hrc] at h1
    have hb_fwd : (b_word + 2 * ↑WL.length) + 2 * ↑WR.length = b_word + 2 * ↑k := by
      rw [hk_wlwr, List.length_append]; omega
    rw [← hb_fwd] at h1
    have h2 := copy_fwd hM ([.pG] ++ WL) WR .pU Y (b_word + 2 * ↑WL.length)
      (rc (List.replicate 0 .pO)) hWR (.inr rfl) h1
    refine ev_mono ?_ h2
    have hle_WR : WR.length ≤ k := by rw [hk_wlwr, List.length_append]; omega
    omega
  | succ rem =>
    have hloop := copy_paid_loop hM k (by omega) rem (cpy k W0) (b_word - 2)
      (by rw [hcpy]; simp [hW1_len]; omega)
      (AllXU_cpy k hW0)
      (by
        have hb : (b_word - 2) - 2 * ↑(rem + 1) = b_word - 2 * ↑(rem + 1 + 1) := by omega
        rw [hb, ← iter_succ_right]
        exact hk)
    have h1 := copy_back_paid hM W1 src (.pU :: Y) rem (b_word + 2 * ↑k) hW1 hsrc (by
      have hb : (b_word + 2 * ↑k) - 2 * ↑W1.length - 4 = b_word - 2 := by omega
      rw [hb, ← hmk_out]
      exact hloop)
    have hrc : rc (([.pG] ++ WL) ++ WR) ++ rc (List.replicate (rem + 1) .pO) =
        rc ([.pG] ++ W1 ++ [src]) ++ rc (List.replicate (rem + 1) .pO) := by
      have : ([.pG] ++ WL) ++ WR = [.pG] ++ A := by rw [hA_def]; simp
      rw [this, hA_eq]; simp
    rw [← hrc] at h1
    have hb_fwd : (b_word + 2 * ↑WL.length) + 2 * ↑WR.length = b_word + 2 * ↑k := by
      rw [hk_wlwr, List.length_append]; omega
    rw [← hb_fwd] at h1
    have h2 := copy_fwd hM ([.pG] ++ WL) WR .pU Y (b_word + 2 * ↑WL.length)
      (rc (List.replicate (rem + 1) .pO)) hWR (.inr rfl) h1
    refine ev_mono ?_ h2
    rw [← hk_wlwr]
    have hle_WR : WR.length ≤ k := by rw [hk_wlwr, List.length_append]; omega
    have hmul : (rem + 1 + 1) * (4 * k + 10) = (rem + 1) * (4 * k + 10) + (4 * k + 10) :=
      Nat.succ_mul (rem + 1) _
    omega

/-! ## 4. Full Tape-Level Positive Cycle (`machine_positive_raw`) -/

theorem machine_positive_raw {M : Spec.Machine} (hM : PosCompatible M)
    {N_sz : Nat} (z c : Nat) (G : List Nat) (t : Nat) (H : List Nat)
    (h : Int)
    (hc : 1 ≤ c) (hG : ∀ g ∈ G, c ≤ g) (ht : t < c)
    (hN : c + 1 + Worm.wormSize G + z + 1 ≤ N_sz) :
    let beta := List.replicate (c - 1) .pX ++ [.pU] ++ blocksG G
    let k := beta.length
    let r := (c - 1) + sumList G
    let outPairs :=
      List.replicate (r + 1) .pU ++
        iter (cpy k) (z + 1) ([.pU] ++ beta ++ List.replicate t .pX ++ .pU :: pw H)
    ∃ dt : Nat,
      1 ≤ dt ∧
      dt ≤ 50 * N_sz ^ 3 ∧
      StepsPos M dt
        (KR 14 h [] (false :: cells (List.replicate z .pU ++ List.replicate c .pX ++
          .pU :: (blocksG G ++ (List.replicate t .pX ++ .pU :: pw H)))))
        (KR 14 (h - 4 - 2 * ↑r) [] (false :: cells outPairs)) := by
  intro beta k r outPairs
  have hN5 : 2 ≤ N_sz := by omega
  let b_word : Int := h + 2 * ↑z + 1
  let Y_tail : List Pr := List.replicate t .pX ++ .pU :: pw H
  have hY_XU : AllXU Y_tail :=
    AllXU_append (AllXU_replicate_pX t) ⟨.inr rfl, AllXU_pw H⟩
  have hk_val : k = c + Worm.wormSize G := by
    dsimp [k, beta]; simp; omega
  have hk1 : 1 ≤ k := by omega
  have hkN : k ≤ N_sz := by omega
  have hcN : c ≤ N_sz := by omega
  have hG_bound : ∀ g ∈ G, c ≤ g ∧ g ≤ N_sz := by
    intro g hg_mem
    refine ⟨hG g hg_mem, ?_⟩
    have hmem_le : g + 1 ≤ Worm.wormSize G := by
      clear hN hN5 hk_val hk1 hkN hcN
      induction G with
      | nil => nomatch hg_mem
      | cons x xs ih =>
        simp only [Worm.wormSize_cons]
        rcases List.mem_cons.mp hg_mem with rfl | htl
        · omega
        · have := ih (fun y hy => hG y (.tail x hy)) htl
          omega
    omega
  let target := KR 14 (h - 4 - 2 * ↑r) [] (false :: cells outPairs)
  have hEv : EvPos M (50 * N_sz ^ 3 - 1)
      (KR 14 h [] (false :: cells (List.replicate z .pU ++ List.replicate c .pX ++
        .pU :: (blocksG G ++ Y_tail))))
      (· = target) := by
    rw [← KR_padL 14 h []]
    have hlr0 : ([false] : List Bool) = false :: rc (List.replicate 0 .pO) ++ [] := rfl
    rw [hlr0]
    have hcells_split :
        cells (List.replicate z .pU ++ List.replicate c .pX ++ .pU :: (blocksG G ++ Y_tail)) =
        cells (List.replicate z .pU) ++
          cells (List.replicate ((c - 1) + 1) .pX ++ .pU :: (blocksG G ++ Y_tail)) := by
      have hc_eq : c = (c - 1) + 1 := by omega
      conv => lhs; rw [hc_eq]
      simp [cells_append, List.append_assoc]
    rw [hcells_split]
    have hRounds := rounds hM (N := 20 * N_sz * N_sz + 42 * N_sz + 22) (S := N_sz)
      c Y_tail b_word (rc (List.replicate z .pO)) hc G hG_bound
      [] 0 0 trivial (by omega) (by
        intro P'' p'' m'' hP'' hm'' heq
        let WL : List Pr := P'' ++ [.pU]
        let WR : List Pr := List.replicate (p'' + (c - 1) + m'') .pX
        let A := WL ++ WR
        have hA_beta : A ++ [.pU] = [.pU] ++ beta := by
          dsimp [A, WL, WR, beta]
          simpa [List.append_assoc] using heq
        have hA_len : A.length = k := by
          have hl := congrArg List.length hA_beta
          dsimp [k]
          simp at hl ⊢
          omega
        have hA_cx : countX A = r := by
          have hcx := congrArg countX hA_beta
          dsimp [r, beta] at hcx ⊢
          simp [countX_append, countX_blocksG] at hcx
          omega
        have hW_eq : A ++ .pU :: Y_tail = [.pU] ++ beta ++ Y_tail := by
          have : A ++ .pU :: Y_tail = (A ++ [.pU]) ++ Y_tail := by simp
          rw [this, hA_beta]
        let V := iter (cpy k) (z + 1) (A ++ .pU :: Y_tail)
        have hV_len : k < V.length := by
          dsimp [V]; rw [iter_cpy_length]; simp [hA_len]; omega
        have hV_XU : AllXU V :=
          AllXU_iter_cpy k (z + 1) (AllXU_append (AllXU_append (AllXU_append hP'' ⟨.inr rfl, trivial⟩)
            (AllXU_replicate_pX _)) ⟨.inr rfl, hY_XU⟩)
        obtain ⟨Pfx, p, W2, hV_split, hPfx_len⟩ := decomp1 k V hV_len
        obtain ⟨hPfx_XU, hp_XU, _⟩ := AllXU_split (hV_split ▸ hV_XU)
        have hPfx_take : Pfx = V.take k := by
          rw [hV_split, ← hPfx_len, take_len_append]
        have hPfx_cx : countX Pfx = r := by
          rw [hPfx_take]
          dsimp [V]
          rw [countX_take_iter_cpy hk1 (z + 1) (by simp [hA_len])]
          have htakeA : (A ++ .pU :: Y_tail).take k = A := by
            rw [← hA_len, take_len_append]
          rw [htakeA, hA_cx]
        have hdone : EvPos M 0
            (KR 14 ((h - 1) - 2 * ↑(countX Pfx) - 3) []
              (false :: cells (List.replicate (countX Pfx + 1) .pU ++ Pfx ++ p :: W2)))
            (· = target) := by
          apply ev_done
          rw [hPfx_cx]
          have hb_f : (h - 1) - 2 * ↑r - 3 = h - 4 - 2 * ↑r := by omega
          have hout_f : List.replicate (r + 1) .pU ++ Pfx ++ p :: W2 = outPairs := by
            have : List.replicate (r + 1) .pU ++ Pfx ++ p :: W2 =
                List.replicate (r + 1) .pU ++ V := by
              rw [hV_split]; simp [List.append_assoc]
            rw [this]
            dsimp [outPairs, V]
            congr 2
            rw [hW_eq]
            dsimp [Y_tail]
            simp [List.append_assoc]
          rw [hb_f, hout_f]
        have hsl := settle_loop hM (L := N_sz) Pfx p W2 (h - 1)
          (by omega) hPfx_XU hp_XU hdone
        have hmkV : mkw A.length (iter (cpy A.length) (z + 1) (A ++ .pU :: Y_tail)) =
            Pfx ++ mark p :: W2 := by
          rw [hA_len]
          change mkw k V = Pfx ++ mark p :: W2
          rw [hV_split, ← hPfx_len, mkw_split]
        have hb_settle : b_word - 2 * ↑(z + 1) = h - 1 := by dsimp [b_word]; omega
        rw [← hmkV, ← hb_settle] at hsl
        have hcopy := copy_all_rounds hM WL WR Y_tail z b_word
          (AllXU_append hP'' ⟨.inr rfl, trivial⟩) (AllXU_replicate_pX _) hY_XU
          (by dsimp [WL, WR]; rw [hA_len]; exact hk1) hsl
        have hrc_wl : rc ([.pG] ++ WL) = rc ([.pG] ++ P'' ++ [.pU]) := by
          dsimp [WL]
        have hr_wr : cells (WR ++ mark .pU :: Y_tail) =
            cells (List.replicate (p'' + (c - 1) + m'') .pX ++ [.pO] ++ List.replicate t .pX ++ .pU :: pw H) := by
          dsimp [WR, Y_tail, mark]; simp [List.append_assoc]
        rw [hrc_wl, hr_wr] at hcopy
        have hfail := round_fail_setup hM (S := N_sz) P'' p'' c m'' t (pw H) b_word
          (rc (List.replicate z .pO)) ht hcN hm'' hcopy
        refine ev_mono ?_ hfail
        have hwlwr_len : (WL ++ WR).length = k := hA_len
        have hr_le : r ≤ N_sz := by
          have : r ≤ k := by rw [← hPfx_cx, ← hPfx_len]; exact countX_le_length Pfx
          omega
        rw [hwlwr_len, hPfx_cx, hPfx_len]
        have hc1 : (r + k) * (4 * N_sz + 8) ≤ (2 * N_sz) * (4 * N_sz + 8) :=
          Nat.mul_le_mul (by omega) (Nat.le_refl _)
        have hc2 : (z + 1) * (4 * k + 10) ≤ N_sz * (4 * N_sz + 10) :=
          Nat.mul_le_mul (by omega) (by omega)
        have hd1 : (2 * N_sz) * (4 * N_sz + 8) = 8 * (N_sz * N_sz) + 16 * N_sz := by
          calc (2 * N_sz) * (4 * N_sz + 8)
            _ = (2 * N_sz) * (4 * N_sz) + (2 * N_sz) * 8 := Nat.mul_add _ _ _
            _ = 2 * (N_sz * (4 * N_sz)) + (2 * N_sz) * 8 := by rw [Nat.mul_assoc 2 N_sz (4 * N_sz)]
            _ = 2 * (4 * (N_sz * N_sz)) + (2 * N_sz) * 8 := by
              rw [← Nat.mul_assoc N_sz 4 N_sz, Nat.mul_comm N_sz 4, Nat.mul_assoc 4 N_sz N_sz]
            _ = 8 * (N_sz * N_sz) + 16 * N_sz := by rw [← Nat.mul_assoc 2 4]; omega
        have hd2 : N_sz * (4 * N_sz + 10) = 4 * (N_sz * N_sz) + 10 * N_sz := by
          rw [Nat.mul_add, ← Nat.mul_assoc N_sz 4 N_sz, Nat.mul_comm N_sz 4, Nat.mul_assoc 4 N_sz N_sz, Nat.mul_comm N_sz 10]
        rw [hd1] at hc1
        rw [hd2] at hc2
        simp only [Nat.mul_assoc] at hc1 hc2 ⊢
        omega)
    have hb_head : (h + 2 * ↑z) + 2 * ↑(c - 1) + 5 =
        b_word + 2 * ↑(([] : List Pr).length + 1 + (0 + (c - 1) + 0) + 1) := by
      dsimp [b_word]; simp; omega
    have hrc_head :
        rc ([.pG] ++ [] ++ [.pU] ++ List.replicate 0 .pX ++ List.replicate (c - 1) .pG ++ List.replicate 0 .pX ++ [.pU]) ++
          rc (List.replicate z .pO) =
        rc ([.pG, .pU] ++ List.replicate (c - 1) .pG ++ [.pU]) ++ rc (List.replicate z .pO) := by
      simp
    rw [← hb_head, hrc_head] at hRounds
    have hHead := head_setup hM (c - 1) (h + 2 * ↑z) (rc (List.replicate z .pO))
      (blocksG G ++ Y_tail) hRounds
    have hU := uloop hM z 0 h []
      (cells (List.replicate (c - 1 + 1) .pX ++ .pU :: (blocksG G ++ Y_tail)))
      (by simpa using hHead)
    refine ev_mono ?_ hU
    have hGlen : G.length ≤ N_sz := by
      have := Worm.length_le_wormSize G
      omega
    have hpow : N_sz ^ 3 = N_sz * N_sz * N_sz := by
      change N_sz ^ 2 * N_sz = N_sz * N_sz * N_sz
      rw [Nat.pow_two]
    rw [hpow]
    have hsq_ge : 2 * N_sz ≤ N_sz * N_sz := Nat.mul_le_mul_right N_sz hN5
    have hcu_ge : 2 * (N_sz * N_sz) ≤ N_sz * N_sz * N_sz := by
      have := Nat.mul_le_mul_right (N_sz * N_sz) hN5
      simpa [Nat.mul_assoc] using this
    have hround_step : 8 * N_sz * N_sz + 22 * N_sz + 16 ≤ 23 * (N_sz * N_sz) := by
      have : 8 * N_sz * N_sz = 8 * (N_sz * N_sz) := Nat.mul_assoc 8 N_sz N_sz
      omega
    have hrounds_tot : G.length * (8 * N_sz * N_sz + 22 * N_sz + 16) ≤ 23 * (N_sz * N_sz * N_sz) := by
      calc G.length * (8 * N_sz * N_sz + 22 * N_sz + 16)
        _ ≤ N_sz * (23 * (N_sz * N_sz)) := Nat.mul_le_mul hGlen hround_step
        _ = 23 * (N_sz * N_sz * N_sz) := by
          rw [← Nat.mul_assoc N_sz 23, Nat.mul_comm N_sz 23, Nat.mul_assoc 23 N_sz, Nat.mul_assoc N_sz N_sz]
    have htail_step : 20 * N_sz * N_sz + 42 * N_sz + 22 ≤ 24 * (N_sz * N_sz * N_sz) := by
      have : 20 * N_sz * N_sz = 20 * (N_sz * N_sz) := Nat.mul_assoc 20 N_sz N_sz
      omega
    omega
  rcases hEv with ⟨cf, dt, hdt_le, hs, rfl⟩
  have hdt_pos : 1 ≤ dt := by
    cases dt with
    | zero =>
      have heq_cfg : KR 14 h [] _ = target := hs.1
      have hhead := congrArg Spec.Config.head heq_cfg
      dsimp [KR, target] at hhead
      omega
    | succ _ => omega
  exact ⟨dt, hdt_pos, by omega, hs⟩

/-! ## 5. Combinatorial Copy-to-Candidate Bridge (`Comb`) -/

def seqRange : Nat → Nat → List Nat
  | _, 0     => []
  | s, m + 1 => s :: seqRange (s + 1) m

@[simp] theorem seqRange_zero (s : Nat) : seqRange s 0 = [] := rfl
@[simp] theorem seqRange_succ (s m : Nat) : seqRange s (m + 1) = s :: seqRange (s + 1) m := rfl

@[simp] theorem seqRange_length : (s m : Nat) → (seqRange s m).length = m
  | _, 0     => rfl
  | s, m + 1 => by simp [seqRange_length (s + 1) m]

theorem seqRange_append : (s m1 m2 : Nat) →
    seqRange s (m1 + m2) = seqRange s m1 ++ seqRange (s + m1) m2
  | s, 0, _     => by simp
  | s, m1 + 1, m2 => by
    have hadd : (s + 1) + m1 = s + (m1 + 1) := by omega
    have hlen : m1 + 1 + m2 = (m1 + m2) + 1 := by omega
    rw [hlen, seqRange_succ, seqRange_succ, List.cons_append, seqRange_append (s + 1) m1 m2, hadd]

theorem seqRange_snoc (s m : Nat) :
    seqRange s (m + 1) = seqRange s m ++ [s + m] :=
  seqRange_append s m 1

theorem take_seqRange : {m N : Nat} → m ≤ N → (s : Nat) →
    (seqRange s N).take m = seqRange s m
  | 0, _, _, _ => by simp
  | _ + 1, 0, hle, _ => nomatch hle
  | m + 1, N + 1, hle, s => by
    simp only [seqRange_succ, List.take_succ_cons]
    exact congrArg (s :: ·) (take_seqRange (Nat.le_of_succ_le_succ hle) (s + 1))

theorem take_map_eq {α β : Type} (f : α → β) : (m : Nat) → (L : List α) →
    (L.map f).take m = (L.take m).map f
  | 0, _          => rfl
  | _ + 1, []     => rfl
  | m + 1, _ :: xs => by
    simp only [List.map_cons, List.take_succ_cons, take_map_eq f m xs]

theorem getD_map_seqRange {α : Type} (f : Nat → α) (d : α) :
    (s : Nat) → {i N : Nat} → i < N →
    ((seqRange s N).map f).getD i d = f (s + i)
  | _, _, 0, hi => nomatch hi
  | s, 0, _ + 1, _ => by simp
  | s, i + 1, N + 1, hi => by
    simp only [seqRange_succ, List.map_cons, List.getD_cons_succ]
    rw [getD_map_seqRange f d (s + 1) (Nat.lt_of_succ_lt_succ hi)]
    congr 1
    omega

theorem seqRange_map_shift {α : Type} (f : Nat → α) : (s m : Nat) →
    (seqRange (s + 1) m).map f = (seqRange s m).map (fun j => f (j + 1))
  | _, 0     => rfl
  | s, m + 1 => by
    simp only [seqRange_succ, List.map_cons]
    exact congrArg (f (s + 1) :: ·) (seqRange_map_shift f (s + 1) m)

theorem map_getD_seqRange_full {α : Type} (d : α) : (w : List α) →
    (seqRange 0 w.length).map (fun j => w.getD j d) = w
  | []      => rfl
  | a :: ws => by
    simp only [List.length_cons, seqRange_succ, List.map_cons]
    have h0 : (a :: ws).getD 0 d = a := rfl
    rw [h0, seqRange_map_shift]
    exact congrArg (a :: ·) (map_getD_seqRange_full d ws)

theorem mem_seqRange {j s m : Nat} : j ∈ seqRange s m → s ≤ j ∧ j < s + m := by
  induction m generalizing s with
  | zero => intro h; nomatch h
  | succ m ih =>
    intro h
    rcases List.mem_cons.mp h with rfl | htl
    · omega
    · have := ih htl
      omega

theorem map_congr_mem {α β : Type} {f g : α → β} : {L : List α} →
    (∀ x ∈ L, f x = g x) → L.map f = L.map g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, h x (.head xs), map_congr_mem (fun y hy => h y (.tail x hy))]

def cyc {α : Type} (d : α) (w : List α) (j : Nat) : α :=
  w.getD (j % w.length) d

theorem cyc_period {α : Type} (d : α) (w : List α) (j : Nat) :
    cyc d w (w.length + j) = cyc d w j := by
  unfold cyc
  rw [Nat.add_comm w.length j, Nat.add_mod_right]

theorem map_cyc_seqRange0 {α : Type} (d : α) (w : List α) :
    (seqRange 0 w.length).map (cyc d w) = w := by
  rw [map_congr_mem (g := fun j => w.getD j d)]
  · exact map_getD_seqRange_full d w
  · intro j hj
    obtain ⟨_, hlt⟩ := mem_seqRange hj
    unfold cyc
    rw [Nat.mod_eq_of_lt (by omega)]

theorem map_cyc_shift {α : Type} (d : α) (w : List α) : (m s : Nat) →
    (seqRange (w.length + s) m).map (cyc d w) = (seqRange s m).map (cyc d w)
  | 0, _ => rfl
  | m + 1, s => by
    simp only [seqRange_succ, List.map_cons, cyc_period]
    have hadd : w.length + s + 1 = w.length + (s + 1) := by omega
    rw [hadd, map_cyc_shift d w m (s + 1)]

theorem map_cyc_split {α : Type} (d : α) (w : List α) (m : Nat) :
    (seqRange 0 (w.length + m)).map (cyc d w) = w ++ (seqRange 0 m).map (cyc d w) := by
  rw [seqRange_append 0 w.length m, List.map_append, map_cyc_seqRange0]
  congr 1
  have h0 : 0 + w.length = w.length + 0 := by omega
  rw [h0, map_cyc_shift]

def repeatBlocks {α : Type} (w : List α) : Nat → List α
  | 0     => []
  | M + 1 => w ++ repeatBlocks w M

theorem repeatBlocks_eq_cyc {α : Type} (d : α) (w : List α) : (M : Nat) →
    repeatBlocks w M = (seqRange 0 (M * w.length)).map (cyc d w)
  | 0 => by simp [repeatBlocks]
  | M + 1 => by
    have hmul : (M + 1) * w.length = w.length + M * w.length := by
      rw [Nat.succ_mul, Nat.add_comm]
    rw [repeatBlocks, hmul, map_cyc_split, repeatBlocks_eq_cyc d w M]

def blk (a : Nat) : List Pr := Pr.pU :: List.replicate a Pr.pX

def bl : List Nat → List Pr
  | []      => []
  | a :: as => blk a ++ bl as

@[simp] theorem bl_nil : bl [] = [] := rfl
@[simp] theorem bl_cons (a : Nat) (as : List Nat) : bl (a :: as) = blk a ++ bl as := rfl

theorem bl_singleton (a : Nat) : bl [a] = blk a := by
  simp [bl]

theorem bl_append : (L1 L2 : List Nat) → bl (L1 ++ L2) = bl L1 ++ bl L2
  | [], _       => rfl
  | a :: as, L2 => by simp [bl_append as L2, List.append_assoc]

theorem bl_repeatBlocks (B : List Nat) : (M : Nat) →
    bl (repeatBlocks B M) = repeatBlocks (bl B) M
  | 0     => rfl
  | M + 1 => by simp [repeatBlocks, bl_append, bl_repeatBlocks B M]

theorem rev_blocksG : (L : List Nat) → (blocksG L).reverse = bl L.reverse
  | [] => rfl
  | a :: as => by
    simp only [blocksG_cons, List.reverse_cons, bl_append, bl_singleton]
    rw [List.reverse_append, List.reverse_cons, List.reverse_replicate, rev_blocksG as]
    unfold blk
    simp [List.append_assoc]

theorem take_replicate_append {α : Type} (x : α) : {m n : Nat} → m ≤ n → (X : List α) →
    (List.replicate n x ++ X).take m = List.replicate m x
  | 0, _, _, _ => by simp
  | _ + 1, 0, hle, _ => nomatch hle
  | m + 1, n + 1, hle, X => by
    simp only [List.replicate_succ, List.cons_append, List.take_succ_cons]
    exact congrArg (x :: ·) (take_replicate_append x (Nat.le_of_succ_le_succ hle) X)

theorem take_append_of_ge {α : Type} : (U V : List α) → {k : Nat} → U.length ≤ k →
    (U ++ V).take k = U ++ V.take (k - U.length)
  | [], _, _, _ => by simp
  | _ :: _, _, 0, hle => nomatch hle
  | u :: us, V, k + 1, hle => by
    simp only [List.cons_append, List.take_succ_cons, List.length_cons]
    have hsub : k + 1 - (us.length + 1) = k - us.length := by omega
    rw [hsub, take_append_of_ge us V (Nat.le_of_succ_le_succ hle)]

theorem truncStream_bl_spec (e : Nat → Nat) :
    (j m N : Nat) → m < N →
    bl (Worm.truncStream e j m) = (bl ((seqRange j N).map e)).take (m + 1) := by
  intro j m N hmN
  cases N with
  | zero => nomatch hmN
  | succ N' =>
    rw [Worm.truncStream]
    simp only [seqRange_succ, List.map_cons, bl_cons]
    by_cases hle : m ≤ e j
    · rw [if_pos hle, bl_singleton]
      unfold blk
      simp only [List.cons_append, List.take_succ_cons]
      rw [take_replicate_append Pr.pX hle]
    · rw [if_neg hle, bl_cons]
      have hm_lt : m - (e j + 1) < m := by omega
      have hN'_lt : m - (e j + 1) < N' := by omega
      rw [truncStream_bl_spec e (j + 1) (m - (e j + 1)) N' hN'_lt]
      have hblk_len : (blk (e j)).length = e j + 1 := by unfold blk; simp
      have hge : (blk (e j)).length ≤ m + 1 := by rw [hblk_len]; omega
      rw [take_append_of_ge (blk (e j)) _ hge, hblk_len]
      have hsub : (m + 1) - (e j + 1) = m - (e j + 1) + 1 := by omega
      rw [hsub]
termination_by _ m _ _ => m

theorem getD_append_left_gen {α : Type} (d : α) : (U V : List α) → {i : Nat} → i < U.length →
    (U ++ V).getD i d = U.getD i d
  | [], _, _, hi => nomatch hi
  | _ :: _, _, 0, _ => rfl
  | _ :: us, V, _ + 1, hi => getD_append_left_gen d us V (Nat.lt_of_succ_lt_succ hi)

theorem getD_reverse_eq {α : Type} (d : α) : (L : List α) → {i : Nat} → i < L.length →
    L.reverse.getD i d = L.getD (L.length - 1 - i) d
  | [], _, hi => nomatch hi
  | x :: xs, i, hi => by
    rw [List.reverse_cons]
    simp only [List.length_cons] at hi ⊢
    rcases Nat.lt_or_ge i xs.length with hlt | hge
    · have hlt_rev : i < xs.reverse.length := by simpa using hlt
      rw [getD_append_left_gen d xs.reverse [x] hlt_rev, getD_reverse_eq d xs hlt]
      have hidx : xs.length + 1 - 1 - i = (xs.length - 1 - i) + 1 := by omega
      rw [hidx, List.getD_cons_succ]
    · have heq : i = xs.length := by omega
      subst heq
      have hl : xs.length = xs.reverse.length := by simp
      have h0 : xs.length + 1 - 1 - xs.length = 0 := by omega
      rw [h0]
      conv => lhs; arg 2; rw [hl]
      rw [getD_len_append xs.reverse [] x d]
      rfl

theorem append_cancel_left {α : Type} : (U V1 V2 : List α) → U ++ V1 = U ++ V2 → V1 = V2
  | [], _, _, h => h
  | _ :: us, V1, V2, h => by
    injection h with _ htl
    exact append_cancel_left us V1 V2 htl

theorem reverse_inj {α : Type} {L1 L2 : List α} (h : L1.reverse = L2.reverse) : L1 = L2 := by
  rw [← List.reverse_reverse L1, ← List.reverse_reverse L2, h]

theorem copy_rev (beta rest : List Pr) (hb : beta ≠ [])
    (hl : beta.reverse.getD 0 Pr.pX = Pr.pU) :
    (j : Nat) →
    ∃ C : List Pr,
      iter (cpy beta.length) j ([Pr.pU] ++ beta ++ rest) = C ++ beta ++ rest ∧
      (C ++ beta).reverse = (seqRange 0 (beta.length + (j + 1))).map (cyc Pr.pX beta.reverse)
  | 0 => by
    refine ⟨[Pr.pU], rfl, ?_⟩
    have hlen_rev : beta.length = beta.reverse.length := by simp
    conv => rhs; rw [hlen_rev, map_cyc_split Pr.pX beta.reverse 1]
    simp only [List.singleton_append, List.reverse_cons, seqRange_succ, seqRange_zero, List.map_cons, List.map_nil]
    congr 1
    unfold cyc
    have hpos : 0 < beta.reverse.length := by
      cases beta with | nil => exact absurd rfl hb | cons _ _ => simp
    rw [Nat.zero_mod, hl]
  | j + 1 => by
    obtain ⟨C, hE1, hE2⟩ := copy_rev beta rest hb hl j
    have hCB_len : (C ++ beta).length = beta.length + (j + 1) := by
      have hrev_len := congrArg List.length hE2
      simp at hrev_len ⊢
      omega
    have hb1 : 1 ≤ beta.length := by
      cases beta with | nil => exact absurd rfl hb | cons _ _ => simp
    let x := (C ++ beta).getD (beta.length - 1) Pr.pX
    refine ⟨x :: C, ?_, ?_⟩
    · change cpy beta.length (iter (cpy beta.length) j ([Pr.pU] ++ beta ++ rest)) =
        (x :: C) ++ beta ++ rest
      rw [hE1]
      unfold cpy
      have hassoc : C ++ beta ++ rest = (C ++ beta) ++ rest := by simp [List.append_assoc]
      rw [hassoc, getD_append_left_gen Pr.pX (C ++ beta) rest (by omega)]
      rfl
    · simp only [List.cons_append, List.reverse_cons]
      have hsnoc : beta.length + (j + 1 + 1) = (beta.length + (j + 1)) + 1 := by omega
      rw [hsnoc, seqRange_snoc, List.map_append, ← hE2]
      simp only [List.map_cons, List.map_nil, Nat.zero_add]
      congr 2
      have hx_rev : (C ++ beta).reverse.getD (j + 1) Pr.pX = x := by
        rw [getD_reverse_eq Pr.pX (C ++ beta) (by omega)]
        dsimp [x]
        congr 1
        omega
      rw [← hx_rev, hE2, getD_map_seqRange _ Pr.pX 0 (by omega), Nat.zero_add]
      have hlen_rev : beta.length = beta.reverse.length := by simp
      rw [hlen_rev, cyc_period]

theorem pw_append_blocksG : (L T : List Nat) → T ≠ [] →
    pw (L ++ T) = blocksG L ++ pw T
  | [], _, _ => rfl
  | a :: as, T, hT => by
    have hne : as ++ T ≠ [] := fun h => hT (List.append_eq_nil_iff.mp h).2
    rw [List.cons_append, pw_cons_ne a hne, pw_append_blocksG as T hT, blocksG_cons]
    simp [List.append_assoc]

theorem reverse_stripped_eq : {Y : Worm.Worm} → Y ≠ [] →
    ∃ T : List Nat, Y.reverse = Worm.lastVal Y :: T
  | [], hne => absurd rfl hne
  | [x], _ => ⟨[], rfl⟩
  | x :: y :: ys, _ => by
    obtain ⟨T, hT⟩ := reverse_stripped_eq (Y := y :: ys) (fun h => nomatch h)
    refine ⟨T ++ [x], ?_⟩
    have hlast : Worm.lastVal (x :: y :: ys) = Worm.lastVal (y :: ys) := rfl
    rw [hlast, List.reverse_cons, hT, List.cons_append]

theorem first_lt (c : Nat) : (L : List Nat) → (∃ x ∈ L, x < c) →
    ∃ G t H0, L = G ++ t :: H0 ∧ (∀ g ∈ G, c ≤ g) ∧ t < c
  | [], ⟨_, hmem, _⟩ => nomatch hmem
  | a :: as, hex => by
    rcases Nat.lt_or_ge a c with ha | ha
    · exact ⟨[], a, as, rfl, (fun _ h => nomatch h), ha⟩
    · rcases hex with ⟨x, hx_mem, hxc⟩
      rcases List.mem_cons.mp hx_mem with rfl | htl
      · omega
      · obtain ⟨G, t, H0, rfl, hG, ht⟩ := first_lt c as ⟨x, htl, hxc⟩
        refine ⟨a :: G, t, H0, rfl, ?_, ht⟩
        intro g hg
        rcases List.mem_cons.mp hg with rfl | hgtl
        · exact ha
        · exact hG g hgtl

theorem rScan_ge (c : Nat) : (idx best : Nat) → (W : Worm.Worm) →
    (∀ x ∈ W, c ≤ x) → Worm.rScan c idx best W = best
  | _, best, [], _ => rfl
  | idx, best, w :: ws, hge => by
    have hnot : ¬ (w < c) := by have := hge w (.head ws); omega
    simp only [Worm.rScan, if_neg hnot]
    exact rScan_ge c (idx + 1) best ws (fun x hx => hge x (.tail w hx))

theorem r_decomp_eq (U V : List Nat) (t c : Nat) (ht : t < c) (hV : ∀ x ∈ V, c ≤ x) :
    Worm.r (U ++ [t] ++ V ++ [c]) = U.length + 1 := by
  have hlast : Worm.lastVal (U ++ [t] ++ V ++ [c]) = c := by
    have hassoc : U ++ [t] ++ V ++ [c] = (U ++ [t] ++ V) ++ [c] := rfl
    rw [hassoc, Worm.lastVal_append_nonempty _ [c] (by simp)]
    rfl
  unfold Worm.r
  rw [hlast]
  have hsplit : U ++ [t] ++ V ++ [c] = U ++ ([t] ++ (V ++ [c])) := by simp [List.append_assoc]
  rw [hsplit, Worm.rScan_append c 1 0 U ([t] ++ (V ++ [c]))]
  simp only [List.singleton_append, Worm.rScan, if_pos ht]
  rw [rScan_ge c (1 + U.length + 1) (1 + U.length) (V ++ [c])]
  · omega
  · intro x hx
    rcases List.mem_append.mp hx with hv | hc_mem
    · exact hV x hv
    · rcases List.mem_singleton.mp hc_mem with rfl
      exact Nat.le_refl _

theorem wormSize_reverse : (X : Worm.Worm) → Worm.wormSize X.reverse = Worm.wormSize X
  | []      => rfl
  | x :: xs => by
    rw [List.reverse_cons, Worm.wormSize_append, wormSize_reverse xs,
        Worm.wormSize_singleton, Worm.wormSize_cons]
    omega

/-! ## 6. Shared Positive Cycle `pos_cycle_general` (covers BOTH `M28` and `M27`) -/

/-- **Shared Theorem C (`pos_cycle_general`)**:
    For any machine `M` with `PosCompatible M` and any nonempty prefix `A` (`A = [1]` for `M28`,
    `A = [1, 0]` for `M27`), any stripped worm `Y` and `z : Nat`, `M` steps from
    `DSeq (A ++ [0] ++ Y ++ 0^z) h` to
    `DSeq (A ++ [0] ++ Worm.cand Y (z + 1) ++ 0^{r + 1}) (h - 4 - 2r)`
    (`r = sumList (Worm.B Y)`) in `1 ≤ dt ≤ 50 * (Worm.wormSize (Y ++ 0^z) + 2)^3` steps,
    with `StepsPos` (hence `state ≠ 27` at every arrival AND `¬ (state = 16 ∧ read = false)`
    at every step). -/
theorem pos_cycle_general (M : Spec.Machine) (hM : PosCompatible M)
    (A : Worm.Worm) (hA : A ≠ []) (Y : Worm.Worm) (z : Nat) (h : Int)
    (hY : Worm.isStripped Y = true) :
    let r := sumList (Worm.B Y)
    ∃ dt : Nat,
      1 ≤ dt ∧
      dt ≤ 50 * (Worm.wormSize (Y ++ List.replicate z 0) + 2) ^ 3 ∧
      StepsPos M dt (DSeq (A ++ [0] ++ Y ++ List.replicate z 0) h)
        (DSeq (A ++ [0] ++ Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0) (h - 4 - 2 * ↑r)) := by
  intro r
  obtain ⟨hYne, hc1⟩ := Worm.isStripped_iff.mp hY
  let c := Worm.lastVal Y
  have hc_ge1 : 1 ≤ c := hc1
  obtain ⟨T, hYrev⟩ := reverse_stripped_eq hYne
  obtain ⟨G, t, H0, hT0, hG, ht⟩ := first_lt c (T ++ [0]) ⟨0, by simp, by omega⟩
  let H := H0 ++ A.reverse
  have hArev_ne : A.reverse ≠ [] := by
    cases A with | nil => exact absurd rfl hA | cons _ _ => simp
  have hHne : H ≠ [] := by
    dsimp [H]
    intro heq
    exact hArev_ne (List.append_eq_nil_iff.mp heq).2
  have hT0A : T ++ [0] ++ A.reverse = G ++ t :: H := by
    rw [hT0]
    dsimp [H]
    simp [List.append_assoc]
  -- 1. Input sequence encoding
  have hRevIn : (A ++ [0] ++ Y ++ List.replicate z 0).reverse =
      List.replicate z 0 ++ (c :: (G ++ t :: H)) := by
    rw [List.reverse_append, List.reverse_append, List.reverse_append, List.reverse_replicate, hYrev]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have h0 : 0 :: A.reverse = [0] ++ A.reverse := rfl
    rw [h0, ← List.append_assoc T [0] A.reverse, hT0A]
  have hEncIn : encSeq (A ++ [0] ++ Y ++ List.replicate z 0) =
      cells (List.replicate z Pr.pU ++ List.replicate c Pr.pX ++
        Pr.pU :: (blocksG G ++ (List.replicate t Pr.pX ++ Pr.pU :: pw H))) := by
    unfold encSeq
    rw [hRevIn, pw_replicate_zero_append z (by simp)]
    rw [pw_cons_ne c (by cases G <;> simp)]
    rw [pw_append_blocksG G (t :: H) (by simp)]
    rw [pw_cons_ne t hHne]
    simp [List.append_assoc]
  -- 2. Forward decomposition of `A ++ [0] ++ Y` and donor `Worm.B Y`
  have hS0_rev : (A ++ [0] ++ Y).reverse = c :: (G ++ t :: H) := by
    rw [List.reverse_append, List.reverse_append, hYrev]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have h0 : 0 :: A.reverse = [0] ++ A.reverse := rfl
    rw [h0, ← List.append_assoc T [0] A.reverse, hT0A]
  have hS0_eq : A ++ [0] ++ Y = H.reverse ++ [t] ++ G.reverse ++ [c] := by
    have hr := congrArg List.reverse hS0_rev
    rw [List.reverse_reverse] at hr
    rw [hr]
    simp [List.reverse_append, List.append_assoc]
  have hGrev : ∀ x ∈ G.reverse, c ≤ x := by
    intro x hx
    exact hG x (List.mem_reverse.mp hx)
  have hPredS0 : Worm.wormPred (A ++ [0] ++ Y) = H.reverse ++ [t] ++ G.reverse ++ [c - 1] := by
    rw [hS0_eq]
    have hassoc : H.reverse ++ [t] ++ G.reverse ++ [c] = (H.reverse ++ [t] ++ G.reverse) ++ [c] := rfl
    rw [hassoc, Worm.wormPred_append_nonempty _ [c] (by simp), Worm.wormPred_singleton]
  have hrS0 : Worm.r (A ++ [0] ++ Y) = H.length + 1 := by
    rw [hS0_eq, r_decomp_eq H.reverse G.reverse t c ht hGrev, List.length_reverse]
  have hBS0 : Worm.B (A ++ [0] ++ Y) = G.reverse ++ [c - 1] := by
    unfold Worm.B
    rw [hPredS0, hrS0]
    have hlen_ht : (H.reverse ++ [t]).length = H.length + 1 := by simp
    have hassoc : H.reverse ++ [t] ++ G.reverse ++ [c - 1] =
        (H.reverse ++ [t]) ++ (G.reverse ++ [c - 1]) := by simp [List.append_assoc]
    rw [hassoc, ← hlen_ht, drop_len_append]
  have hBY : Worm.B Y = G.reverse ++ [c - 1] := by
    have hint := Worm.B_prefix_intact A hY
    rw [← hint, hBS0]
  have hr_eq : r = (c - 1) + sumList G := by
    dsimp [r]
    rw [hBY, sumList_append, sumList_reverse]
    simp; omega
  -- 3. Connect `outPairs` to `Worm.cand Y (z + 1)`
  let B0 := G.reverse ++ [c - 1]
  let Lout := Worm.truncStream (Worm.periodic B0) 0 (z + 1)
  have hCandS0 : A ++ [0] ++ Worm.cand Y (z + 1) =
      (H.reverse ++ [t] ++ G.reverse ++ [c - 1]) ++ Lout := by
    have hint := (Worm.cand_prefix_intact A hY (z + 1)).symm
    rw [hint]
    unfold Worm.cand
    rw [hPredS0, hBS0]
  let beta : List Pr := List.replicate (c - 1) Pr.pX ++ [Pr.pU] ++ blocksG G
  let rest : List Pr := List.replicate t Pr.pX ++ Pr.pU :: pw H
  have hbeta_eq : beta = blocksG ((c - 1) :: G) := by
    dsimp [beta]; simp [List.append_assoc]
  have hbeta_ne : beta ≠ [] := by
    dsimp [beta]
    cases c - 1 <;> simp
  have hbeta_rev : beta.reverse = bl B0 := by
    rw [hbeta_eq, rev_blocksG]
    dsimp [B0]
    simp
  have hbeta_head : beta.reverse.getD 0 Pr.pX = Pr.pU := by
    rw [hbeta_rev]
    dsimp [B0]
    cases G.reverse with
    | nil => rfl
    | cons _ _ => rfl
  obtain ⟨C, hCopy1, hCopy2⟩ := copy_rev beta rest hbeta_ne hbeta_head (z + 1)
  have hCrev : C.reverse = (seqRange 0 (z + 2)).map (cyc Pr.pX beta.reverse) := by
    rw [List.reverse_append] at hCopy2
    have hlen_rev : beta.length = beta.reverse.length := by simp
    rw [hlen_rev, map_cyc_split Pr.pX beta.reverse (z + 2)] at hCopy2
    exact append_cancel_left beta.reverse C.reverse _ hCopy2
  have hB0_len : 1 ≤ B0.length := by dsimp [B0]; simp
  have hbeta_len1 : 1 ≤ beta.reverse.length := by
    cases h : beta.reverse with
    | nil =>
      have := congrArg List.reverse h
      simp at this
      exact absurd this hbeta_ne
    | cons _ _ => simp
  have hbl_Lout : bl Lout = C.reverse := by
    dsimp [Lout]
    have hltN : z + 1 < (z + 2) * B0.length := by
      have hm := Nat.mul_le_mul_left (z + 2) hB0_len
      omega
    rw [truncStream_bl_spec (Worm.periodic B0) 0 (z + 1) ((z + 2) * B0.length) hltN]
    have hper : Worm.periodic B0 = cyc 0 B0 := rfl
    rw [hper, ← repeatBlocks_eq_cyc 0 B0 (z + 2), bl_repeatBlocks, ← hbeta_rev]
    rw [repeatBlocks_eq_cyc Pr.pX beta.reverse (z + 2)]
    rw [take_map_eq, take_seqRange]
    · exact hCrev.symm
    · have hm := Nat.mul_le_mul_left (z + 2) hbeta_len1
      omega
  have hC_blocks : C = blocksG Lout.reverse := by
    apply reverse_inj
    rw [rev_blocksG, List.reverse_reverse, hbl_Lout]
  have hEncOut : encSeq (A ++ [0] ++ Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0) =
      cells (List.replicate (r + 1) Pr.pU ++
        iter (cpy beta.length) (z + 1) ([Pr.pU] ++ beta ++ rest)) := by
    unfold encSeq
    have hassoc : A ++ [0] ++ Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0 =
        (A ++ [0] ++ Worm.cand Y (z + 1)) ++ List.replicate (r + 1) 0 := by simp [List.append_assoc]
    rw [hassoc, hCandS0]
    have hrev_out : (((H.reverse ++ [t] ++ G.reverse ++ [c - 1]) ++ Lout) ++ List.replicate (r + 1) 0).reverse =
        List.replicate (r + 1) 0 ++ (Lout.reverse ++ ((c - 1) :: (G ++ (t :: H)))) := by
      simp [List.reverse_append, List.reverse_replicate, List.append_assoc]
    rw [hrev_out]
    rw [pw_replicate_zero_append (r + 1) (by simp)]
    rw [pw_append_blocksG Lout.reverse _ (by simp)]
    rw [pw_cons_ne (c - 1) (by cases G <;> simp)]
    rw [pw_append_blocksG G (t :: H) (by simp)]
    rw [pw_cons_ne t hHne]
    rw [hCopy1, hC_blocks]
    dsimp [beta, rest]
    simp [List.append_assoc]
  -- 4. Size bound `c + 1 + Worm.wormSize G + z + 1 ≤ N_sz`
  let N_sz := Worm.wormSize (Y ++ List.replicate z 0) + 2
  have hN_bound : c + 1 + Worm.wormSize G + z + 1 ≤ N_sz := by
    have hszY : Worm.wormSize Y = (c + 1) + Worm.wormSize T := by
      rw [← wormSize_reverse Y, hYrev, Worm.wormSize_cons]
    have hszT0 : Worm.wormSize T + 1 = Worm.wormSize G + (t + 1) + Worm.wormSize H0 := by
      have h1 : Worm.wormSize (T ++ [0]) = Worm.wormSize T + 1 := by
        rw [Worm.wormSize_append, Worm.wormSize_singleton]
      rw [← h1, hT0, Worm.wormSize_append, Worm.wormSize_cons]
      omega
    have hszYZ : Worm.wormSize (Y ++ List.replicate z 0) = Worm.wormSize Y + z := by
      rw [Worm.wormSize_append, Worm.wormSize_replicate_zero]
    dsimp [N_sz]
    omega
  -- 5. Invoke `machine_positive_raw`
  obtain ⟨dt, hdt_pos, hdt_ub, hs⟩ :=
    machine_positive_raw hM (N_sz := N_sz) z c G t H h hc_ge1 hG ht hN_bound
  have hStartEq : DSeq (A ++ [0] ++ Y ++ List.replicate z 0) h =
      KR 14 h [] (false :: cells (List.replicate z Pr.pU ++ List.replicate c Pr.pX ++
        Pr.pU :: (blocksG G ++ (List.replicate t Pr.pX ++ Pr.pU :: pw H)))) := by
    rw [DSeq_eq_KR, hEncIn]
  have hEndEq : DSeq (A ++ [0] ++ Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0) (h - 4 - 2 * ↑r) =
      KR 14 (h - 4 - 2 * ↑((c - 1) + sumList G)) []
        (false :: cells (List.replicate (((c - 1) + sumList G) + 1) Pr.pU ++
          iter (cpy beta.length) (z + 1) ([Pr.pU] ++ beta ++ List.replicate t Pr.pX ++ Pr.pU :: pw H))) := by
    rw [DSeq_eq_KR, hEncOut, ← hr_eq]
    dsimp [rest]
    simp [List.append_assoc]
  have hs' : StepsPos M dt (DSeq (A ++ [0] ++ Y ++ List.replicate z 0) h)
      (DSeq (A ++ [0] ++ Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0) (h - 4 - 2 * ↑r)) := by
    rw [hStartEq, hEndEq]
    exact hs
  exact ⟨dt, hdt_pos, hdt_ub, hs'⟩

end BeeperPA.Machine28_27

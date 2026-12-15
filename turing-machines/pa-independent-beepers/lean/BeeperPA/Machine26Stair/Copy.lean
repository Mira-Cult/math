import BeeperPA.Machine26Stair.Phases
import BeeperPA.Stair26.Defs

/-!
# Positive Smooth Dispatch Cycle (`m26_positive`) and Smoothness Preservation (`isSmooth_cand`)

Combines:
1. Multi-round smooth comparator (`round_pass`, `rounds`, `round_fail_setup`).
2. `KL 5` paid FIFO copy loop and exhausted settlement (`copy_paid_loop`, `settle_loop`).
3. Combinatorial copy-to-candidate bridge (`seqRange`, `cyc`, `blk`, `bl`, `truncStream_bl_spec`,
   `copy_rev`) and smoothness preservation `isSmooth_cand`.
4. **Theorem C (`m26_positive`)**: for any stripped `Y` and `z : Nat` with
   `Stair26.isSmooth (Y ++ List.replicate z 0) = true`, `M26` steps from
   `D26 (Y ++ List.replicate z 0) h` to `D26 (Worm.cand Y (z + 1)) (h - 2)`
   in `1 ≤ dt ≤ C_pos26 * (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3` steps
   without ever executing `(qMark26 = 11, symMark26 = false)`.
-/

set_option autoImplicit false

namespace BeeperPA.Machine26Stair

open BeeperPA

/-! ## 1. `blocksG` -/

def blocksG : List Nat → List Pr
  | []      => []
  | g :: gs => List.replicate g .pX ++ .pU :: blocksG gs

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

/-! ## 2. Smooth Comparison Rounds (`round_pass`, `rounds`, `round_fail_setup`) -/

def ValidLeft (Q_left : List Pr) (sep : Pr) : Prop :=
  (sep = .pU ∨ sep = .pO) ∧ ∃ W_xu : List Pr, AllXU W_xu ∧ Q_left ++ [sep] = [.pO] ++ W_xu

theorem round_pass {N S : Nat} (Q_left : List Pr) (sep : Pr) (hsep : sep = .pU ∨ sep = .pO)
    (p c m g : Nat) (R : List Pr) (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hc : 1 ≤ c) (hg : c ≤ g) (hmS : p + (c - 1) + m ≤ S) (hgS : g ≤ S)
    (hk : EvNoMark26 N (KR 13 (b + 2 * ↑g + 2)
      (rc (Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++
           List.replicate 1 .pX ++ List.replicate (c - 1) .pG ++ List.replicate (g - c) .pX ++ [.pU]) ++ lr0)
      (cells R)) P) :
    EvNoMark26 (N + (8 * S * S + 22 * S + 16)) (KR 13 b
      (rc (Q_left ++ [sep] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate g .pX ++ .pU :: R))) P := by
  have hb_end : b + 2 * ↑(c - 1) + 2 * ↑(g - c) + 4 = b + 2 * ↑g + 2 := by omega
  have h1 := match_end Q_left sep hsep (p + (c - 1) + m) (c - 1) (g - c) R b lr0 (by
    rw [hb_end]
    simpa [List.append_assoc] using hk)
  have hrew_r : cells (List.replicate (c - 1) .pG ++ .pX :: List.replicate (g - c) .pX ++ .pU :: R) =
      cells (List.replicate (0 + (c - 1)) .pG ++ List.replicate ((g - c) + 1) .pX ++ (.pU :: R)) := by
    rw [Nat.zero_add, List.replicate_succ]
  have hrew_l : rc (Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU]) ++ lr0 =
      rc ((Q_left ++ [sep] ++ List.replicate p .pX) ++ List.replicate 0 .pG ++
          List.replicate ((c - 1) + m) .pX ++ [.pU]) ++ lr0 := by
    have hpcm : p + (c - 1) + m = p + (c - 1 + m) := by omega
    rw [hpcm, ← replicate_add_eq p (c - 1 + m) Pr.pX]
    simp [List.append_assoc]
  rw [hrew_r, hrew_l] at h1
  have h2 := match_many (Q_left ++ [sep] ++ List.replicate p Pr.pX) (Pr.pU :: R) b lr0 (c - 1) 0 m 0 (g - c + 1) h1
  have hrew_in_l :
      rc ((Q_left ++ [sep] ++ List.replicate p .pX) ++ List.replicate ((c - 1) + 0) .pG ++
          List.replicate m .pX ++ [.pU]) ++ lr0 =
      rc (Q_left ++ [sep] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++
          List.replicate m .pX ++ [.pU]) ++ lr0 := by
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

theorem rounds {N S : Nat} (c : Nat) (R : List Pr) (b_word : Int) (lr0 : List Bool)
    {P : Spec.Config → Prop} (hc : 1 ≤ c) :
    (G : List Nat) → (∀ g ∈ G, c ≤ g ∧ g ≤ S) →
    (Q_left : List Pr) → (sep : Pr) → (p m : Nat) → ValidLeft Q_left sep → p + (c - 1) + m ≤ S →
    (∀ Q'' sep'' p'' m'', ValidLeft Q'' sep'' → p'' + (c - 1) + m'' ≤ S →
      Q'' ++ [sep''] ++ List.replicate (p'' + (c - 1) + m'') .pX ++ [.pU] =
        Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++ blocksG G →
      EvNoMark26 N
        (KR 13 (b_word + 2 * ↑(Q''.length + 1 + (p'' + (c - 1) + m'') + 1))
          (rc (Q'' ++ [sep''] ++ List.replicate p'' .pX ++ List.replicate (c - 1) .pG ++
               List.replicate m'' .pX ++ [.pU]) ++ lr0)
          (cells R)) P) →
    EvNoMark26 (N + G.length * (8 * S * S + 22 * S + 16))
      (KR 13 (b_word + 2 * ↑(Q_left.length + 1 + (p + (c - 1) + m) + 1))
        (rc (Q_left ++ [sep] ++ List.replicate p .pX ++ List.replicate (c - 1) .pG ++
             List.replicate m .pX ++ [.pU]) ++ lr0)
        (cells (blocksG G ++ R))) P
  | [], _, Q_left, sep, p, m, hQ, hmS, K => by
    simpa using K Q_left sep p m hQ hmS (by simp)
  | g :: gs, hG, Q_left, sep, p, m, hQ, hmS, K => by
    obtain ⟨hcg, hgS⟩ := hG g (.head gs)
    let Q_next := Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX
    let sep_next := Pr.pU
    let p_next := 1
    let m_next := g - c
    have hQ_next : ValidLeft Q_next sep_next := by
      rcases hQ with ⟨_, W_xu, hW_xu, hEq⟩
      refine ⟨.inl rfl, W_xu ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU],
        AllXU_append (AllXU_append hW_xu (AllXU_replicate_pX _)) ⟨.inr rfl, trivial⟩, ?_⟩
      dsimp [Q_next, sep_next]
      have hassoc : (Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX) ++ [Pr.pU] =
          (Q_left ++ [sep]) ++ (List.replicate (p + (c - 1) + m) .pX ++ [Pr.pU]) := by
        simp [List.append_assoc]
      rw [hassoc, hEq]
      simp [List.append_assoc]
    have hm_next : p_next + (c - 1) + m_next ≤ S := by dsimp [p_next, m_next]; omega
    have ih := rounds c R b_word lr0 hc gs (fun x hx => hG x (.tail g hx))
      Q_next sep_next p_next m_next hQ_next hm_next (by
        intro Q'' sep'' p'' m'' hQ'' hm'' heq
        apply K Q'' sep'' p'' m'' hQ'' hm''
        rw [heq]
        dsimp [Q_next, sep_next, p_next, m_next]
        have hg_eq : 1 + (c - 1) + (g - c) = g := by omega
        rw [hg_eq]
        simp [List.append_assoc])
    have hb_next : b_word + 2 * ↑(Q_left.length + 1 + (p + (c - 1) + m) + 1) + 2 * ↑g + 2 =
        b_word + 2 * ↑(Q_next.length + 1 + (p_next + (c - 1) + m_next) + 1) := by
      dsimp [Q_next, sep_next, p_next, m_next]; simp; omega
    have hrc_next :
        rc (Q_next ++ [sep_next] ++ List.replicate p_next .pX ++ List.replicate (c - 1) .pG ++
            List.replicate m_next .pX ++ [.pU]) ++ lr0 =
        rc (Q_left ++ [sep] ++ List.replicate (p + (c - 1) + m) .pX ++ [.pU] ++
             List.replicate 1 .pX ++ List.replicate (c - 1) .pG ++ List.replicate (g - c) .pX ++ [.pU]) ++ lr0 := by
      dsimp [Q_next, sep_next, p_next, m_next]
    rw [← hb_next, hrc_next] at ih
    have hstep := round_pass (S := S) Q_left sep hQ.1 p c m g (blocksG gs ++ R)
      (b_word + 2 * ↑(Q_left.length + 1 + (p + (c - 1) + m) + 1)) lr0 hc hcg hmS hgS ih
    have hcells : cells (List.replicate g .pX ++ .pU :: (blocksG gs ++ R)) =
        cells (blocksG (g :: gs) ++ R) := by
      simp [blocksG_cons, List.append_assoc]
    rw [hcells] at hstep
    refine ev_mono ?_ hstep
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem round_fail_setup {N S : Nat} (Q'' : List Pr) (sep'' : Pr) (p'' c m'' : Nat) (R : List Pr)
    (b_word : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (_hc : 1 ≤ c) (_hcS : c ≤ S) (hmS : p'' + (c - 1) + m'' ≤ S)
    (hQ : ValidLeft Q'' sep'')
    (hQ_le : Q''.length + 1 + (p'' + (c - 1) + m'') ≤ S)
    (hk : ∀ W_all : List Pr, AllXU W_all →
      [.pO] ++ W_all = Q'' ++ [sep''] ++ List.replicate (p'' + (c - 1) + m'') .pX →
      EvNoMark26 N
        (KL 5 (b_word + 2 * ↑(W_all.length + 1))
          (rc ([.pU] ++ W_all) ++ lr0)
          (cells ([.pU] ++ List.replicate (c - 1) .pX ++ .pU :: R))) P) :
    EvNoMark26 (N + (8 * S * S + 20 * S + 9))
      (KR 13 (b_word + 2 * ↑(Q''.length + 1 + (p'' + (c - 1) + m'') + 1))
        (rc (Q'' ++ [sep''] ++ List.replicate p'' .pX ++ List.replicate (c - 1) .pG ++
             List.replicate m'' .pX ++ [.pU]) ++ lr0)
        (cells (List.replicate (c - 1) .pX ++ .pU :: R))) P := by
  let b := b_word + 2 * ↑(Q''.length + 1 + (p'' + (c - 1) + m'') + 1)
  obtain ⟨_, W_xu, hW_xu, hQ_eq⟩ := hQ
  let W_all := W_xu ++ List.replicate (p'' + (c - 1) + m'') .pX
  have hW_all : AllXU W_all := AllXU_append hW_xu (AllXU_replicate_pX _)
  have hW_eq : [.pO] ++ W_all = Q'' ++ [sep''] ++ List.replicate (p'' + (c - 1) + m'') .pX := by
    dsimp [W_all]
    change ([.pO] ++ W_xu) ++ List.replicate (p'' + (c - 1) + m'') .pX = _
    rw [← hQ_eq, List.append_assoc]
  have hW_len : W_all.length + 1 = Q''.length + 1 + (p'' + (c - 1) + m'') := by
    have hl := congrArg List.length hW_eq
    dsimp [W_all] at hl ⊢
    simp at hl ⊢
    omega
  have hb_sub : b - 2 = b_word + 2 * ↑(W_all.length + 1) := by
    dsimp [b]
    omega
  have hfail := fail_setup W_all (c - 1) R b lr0 hW_all (by
    rw [hb_sub]
    exact hk W_all hW_all hW_eq)
  have hrc_fail : rc ([.pO] ++ W_all ++ [.pU]) ++ lr0 =
      rc ((Q'' ++ [sep''] ++ List.replicate p'' .pX) ++
          List.replicate 0 .pG ++ List.replicate ((c - 1) + m'') .pX ++ [.pU]) ++ lr0 := by
    have h1 : [.pO] ++ W_all ++ [.pU] = ([.pO] ++ W_all) ++ [.pU] := rfl
    rw [h1, hW_eq]
    have hpcm : p'' + (c - 1) + m'' = p'' + ((c - 1) + m'') := by omega
    rw [hpcm, ← replicate_add_eq p'' ((c - 1) + m'') Pr.pX]
    simp [List.append_assoc]
  rw [hrc_fail] at hfail
  have hrew_r : cells (List.replicate (c - 1) .pG ++ .pU :: R) =
      cells (List.replicate (0 + (c - 1)) .pG ++ List.replicate 0 .pX ++ (.pU :: R)) := by simp
  rw [hrew_r] at hfail
  have h2 := match_many (Q'' ++ [sep''] ++ List.replicate p'' Pr.pX) (Pr.pU :: R) b lr0
    (c - 1) 0 m'' 0 0 hfail
  have hrew_in_l :
      rc ((Q'' ++ [sep''] ++ List.replicate p'' .pX) ++
          List.replicate ((c - 1) + 0) .pG ++ List.replicate m'' .pX ++ [.pU]) ++ lr0 =
      rc (Q'' ++ [sep''] ++ List.replicate p'' .pX ++
          List.replicate (c - 1) .pG ++ List.replicate m'' .pX ++ [.pU]) ++ lr0 := by
    simp [List.append_assoc]
  have hrew_in_r :
      cells (List.replicate 0 .pG ++ List.replicate ((c - 1) + 0) .pX ++ (.pU :: R)) =
      cells (List.replicate (c - 1) .pX ++ .pU :: R) := by simp
  rw [hrew_in_l, hrew_in_r] at h2
  refine ev_mono ?_ h2
  have hcS' : c - 1 ≤ S := by omega
  have hW_le : W_all.length ≤ S := by omega
  have h4S : 4 * (0 + (c - 1)) + 4 * ((c - 1) + m'') + 10 ≤ 8 * S + 10 := by omega
  have hmul : (c - 1) * (4 * (0 + (c - 1)) + 4 * ((c - 1) + m'') + 10) ≤ S * (8 * S + 10) :=
    Nat.mul_le_mul hcS' h4S
  have hdist : S * (8 * S + 10) = 8 * S * S + 10 * S := by
    rw [Nat.mul_add, ← Nat.mul_assoc S 8 S, Nat.mul_comm S 8, Nat.mul_assoc 8 S S, Nat.mul_comm S 10]
  omega

/-! ## 3. Offset-`k` Copy Algebra (`cpy`, `iter`) and `KL 5` Copy/Settle Loops -/

def iter {α : Type} (f : α → α) : Nat → α → α
  | 0, x     => x
  | n + 1, x => f (iter f n x)

theorem iter_succ_right {α : Type} (f : α → α) : (n : Nat) → (x : α) →
    iter f (n + 1) x = iter f n (f x)
  | 0, _     => rfl
  | n + 1, x => congrArg f (iter_succ_right f n x)

def cpy (k : Nat) (W : List Pr) : List Pr :=
  W.getD (k - 1) .pX :: W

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

theorem decomp1 : (n : Nat) → (W : List Pr) → n < W.length →
    ∃ A p W2, W = A ++ p :: W2 ∧ A.length = n
  | 0, p :: W2, _     => ⟨[], p, W2, rfl, rfl⟩
  | 0, [], h          => by simp at h
  | _ + 1, [], h      => by simp at h
  | n + 1, x :: ws, h => by
    obtain ⟨A, p, W2, rfl, hlen⟩ := decomp1 n ws (by simp at h; omega)
    exact ⟨x :: A, p, W2, rfl, by simp [hlen]⟩

theorem XU_getD : {W : List Pr} → AllXU W → (i : Nat) → XU (W.getD i .pX)
  | [], _, _                => .inl rfl
  | _ :: _, ⟨hp, _⟩, 0      => hp
  | _ :: _, ⟨_, hws⟩, i + 1 => XU_getD hws i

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

theorem AllXU_take : {n : Nat} → {W : List Pr} → AllXU W → AllXU (W.take n)
  | 0, _, _          => trivial
  | _ + 1, [], _     => trivial
  | _ + 1, _ :: _, ⟨hp, hws⟩ => ⟨hp, AllXU_take hws⟩

theorem AllXU_drop : {n : Nat} → {W : List Pr} → AllXU W → AllXU (W.drop n)
  | 0, _, h          => h
  | _ + 1, [], _     => trivial
  | n + 1, _ :: _, ⟨_, hws⟩ => AllXU_drop (n := n) hws

theorem copy_paid_loop {N : Nat} (k : Nat) (hk1 : 1 ≤ k) {P : Spec.Config → Prop} :
    (rem : Nat) → (W : List Pr) → (b : Int) →
    k ≤ W.length → AllXU W →
    EvNoMark26 N (KL 5 (b - 2 * ↑rem) (rc ((iter (cpy k) rem W).take k))
      (cells ((iter (cpy k) rem W).drop k))) P →
    EvNoMark26 (N + rem * (6 * k + 6)) (KL 5 b (rc (List.replicate rem .pO ++ W.take k))
      (cells (W.drop k))) P
  | 0, W, b, _, _, hk => by simpa [iter] using hk
  | rem + 1, W, b, hlen, hW, hk => by
    obtain ⟨Pfx, p, R, rfl, hPfx_len⟩ := decomp1 (k - 1) W (by omega)
    obtain ⟨hPfx_XU, hp_XU, hR_XU⟩ := AllXU_split hW
    have hk_eq : k = (Pfx ++ [p]).length := by simp [hPfx_len]; omega
    have htake : (Pfx ++ p :: R).take k = Pfx ++ [p] := by
      have hassoc : Pfx ++ p :: R = (Pfx ++ [p]) ++ R := by simp
      rw [hassoc, hk_eq, take_len_append]
    have hdrop : (Pfx ++ p :: R).drop k = R := by
      have hassoc : Pfx ++ p :: R = (Pfx ++ [p]) ++ R := by simp
      rw [hassoc, hk_eq, drop_len_append]
    have hcpy : cpy k (Pfx ++ p :: R) = p :: Pfx ++ p :: R := by
      unfold cpy
      have hidx : k - 1 = Pfx.length := by omega
      rw [hidx, getD_len_append]
      rfl
    have htake_cpy : (cpy k (Pfx ++ p :: R)).take k = p :: Pfx := by
      rw [hcpy]
      have hk2 : k = (p :: Pfx).length := by simp [hPfx_len]; omega
      have hassoc : p :: Pfx ++ p :: R = (p :: Pfx) ++ (p :: R) := by simp
      rw [hassoc, hk2, take_len_append]
    have hdrop_cpy : (cpy k (Pfx ++ p :: R)).drop k = p :: R := by
      rw [hcpy]
      have hk2 : k = (p :: Pfx).length := by simp [hPfx_len]; omega
      have hassoc : p :: Pfx ++ p :: R = (p :: Pfx) ++ (p :: R) := by simp
      rw [hassoc, hk2, drop_len_append]
    have ih := copy_paid_loop k hk1 rem (cpy k (Pfx ++ p :: R)) (b - 2)
      (by rw [hcpy]; simp [hPfx_len]; omega)
      (AllXU_cpy k hW)
      (by
        have hb : (b - 2) - 2 * ↑rem = b - 2 * ↑(rem + 1) := by omega
        rw [hb, ← iter_succ_right]
        exact hk)
    rw [htake_cpy, hdrop_cpy] at ih
    have hstep := copy_one_paid Pfx p R rem b [] hPfx_XU hp_XU (by simpa using ih)
    rw [htake, hdrop]
    simp only [List.append_nil] at hstep
    refine ev_mono ?_ (by simpa [List.append_assoc] using hstep)
    have hmul : (rem + 1) * (6 * k + 6) = rem * (6 * k + 6) + (6 * k + 6) := Nat.succ_mul rem _
    omega

private theorem list_snoc_cases {α : Type} : (xs : List α) →
    xs = [] ∨ ∃ ys y, xs = ys ++ [y]
  | [] => .inl rfl
  | x :: xs => by
    rcases list_snoc_cases xs with rfl | ⟨ys, y, rfl⟩
    · exact .inr ⟨[], x, rfl⟩
    · exact .inr ⟨x :: ys, y, rfl⟩

private theorem settle_loop_aux {N L : Nat} {P : Spec.Config → Prop} :
    (m : Nat) → (Pfx R : List Pr) → (b : Int) →
    Pfx.length = m → m ≤ L → AllXU Pfx →
    EvNoMark26 N (KR 19 (b - 2 * ↑Pfx.length - 2) [] (false :: false :: cells (Pfx ++ R))) P →
    EvNoMark26 (N + m * (6 * L + 8) + 1) (KL 5 b (rc Pfx) (cells R)) P
  | 0, Pfx, R, b, hm, _, _, hk => by
    have hnil : Pfx = [] := List.eq_nil_of_length_eq_zero hm
    subst hnil
    simp only [List.length_nil, Int.ofNat_zero, Int.mul_zero, Int.sub_zero, List.nil_append] at hk
    simpa using settle_done b R hk
  | m + 1, Pfx, R, b, hm, hmL, hPfx, hk => by
    rcases list_snoc_cases Pfx with rfl | ⟨Pfx', p, rfl⟩
    · simp at hm
    · obtain ⟨hPfx', hp, _⟩ := AllXU_split hPfx
      have hlen' : Pfx'.length = m := by simp at hm; omega
      have hpL : Pfx'.length ≤ L := by omega
      have ih := settle_loop_aux (N := N) (L := L) m Pfx' (p :: R) (b - 2) hlen'
        (Nat.le_trans (Nat.le_succ m) hmL) hPfx' (by
        have hb : (b - 2) - 2 * ↑Pfx'.length - 2 = b - 2 * ↑(Pfx' ++ [p]).length - 2 := by
          simp; omega
        have hcells : cells (Pfx' ++ p :: R) = cells ((Pfx' ++ [p]) ++ R) := by
          simp [List.append_assoc]
        rw [hb, hcells]
        exact hk)
      have hstep := settle_one Pfx' p R b hPfx' hp ih
      refine ev_mono ?_ hstep
      have hmul : (m + 1) * (6 * L + 8) = m * (6 * L + 8) + (6 * L + 8) := Nat.succ_mul m _
      omega

theorem settle_loop {N : Nat} (Pfx R : List Pr) (b : Int) {P : Spec.Config → Prop}
    (hPfx : AllXU Pfx)
    (hk : EvNoMark26 N (KR 19 (b - 2 * ↑Pfx.length - 2) [] (false :: false :: cells (Pfx ++ R))) P) :
    EvNoMark26 (N + Pfx.length * (6 * Pfx.length + 8) + 1) (KL 5 b (rc Pfx) (cells R)) P :=
  settle_loop_aux Pfx.length Pfx R b rfl (Nat.le_refl _) hPfx hk

/-! ## 4. Combinatorial Copy-to-Candidate Bridge (`seqRange`, `cyc`, `bl`, `copy_rev`) -/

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
  | 0, _           => rfl
  | _ + 1, []      => rfl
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

/-! ## 5. Smoothness Preservation of `Worm.cand` (`isSmooth_cand`) -/

private theorem isSmoothFrom_snoc_le : (prev : Nat) → (A : Worm.Worm) → {c d : Nat} →
    d ≤ c → Stair26.isSmoothFrom prev (A ++ [c]) = true →
    Stair26.isSmoothFrom prev (A ++ [d]) = true
  | prev, [], c, d, hdc, h => by
    simp only [List.nil_append, Stair26.isSmoothFrom, Bool.and_true, decide_eq_true_eq] at h ⊢
    omega
  | prev, a :: as, c, d, hdc, h => by
    simp only [List.cons_append, Stair26.isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, isSmoothFrom_snoc_le a as hdc h.2⟩

private theorem getD_last_eq_lastVal : (L : Worm.Worm) → L ≠ [] →
    L.getD (L.length - 1) 0 = Worm.lastVal L
  | [], hne => absurd rfl hne
  | [_], _ => rfl
  | _ :: y :: ys, _ => by
    have ih := getD_last_eq_lastVal (y :: ys) (fun h => nomatch h)
    have hlen : (y :: ys).length ≥ 1 := by simp
    have hidx : ((y :: ys).length + 1) - 1 = ((y :: ys).length - 1) + 1 := by omega
    change (_ :: y :: ys).getD ((y :: ys).length + 1 - 1) 0 = Worm.lastVal (y :: ys)
    rw [hidx, List.getD_cons_succ, ih]

private theorem getD_le_prev_of_isSmoothFrom : (p0 : Nat) → (L : Worm.Worm) → (k : Nat) →
    Stair26.isSmoothFrom p0 L = true → k < L.length →
    L.getD k 0 ≤ (if k = 0 then p0 else L.getD (k - 1) 0) + 1
  | _, [], _, _, hk => nomatch hk
  | p0, w :: ws, 0, h, _ => by
    simp only [Stair26.isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa using h.1
  | p0, w :: ws, k + 1, h, hk => by
    simp only [Stair26.isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    have hk' : k < ws.length := by simp at hk; omega
    have ih := getD_le_prev_of_isSmoothFrom w ws k h.2 hk'
    simp only [List.getD_cons_succ, Nat.add_sub_cancel]
    cases k with
    | zero => simpa using ih
    | succ k' => simpa using ih

private def prevAt (L : Worm.Worm) (p0 i : Nat) : Nat :=
  if i % L.length = 0 then p0 else L.getD (i % L.length - 1) 0

private theorem periodic_le_prevAt {L : Worm.Worm} (hne : L ≠ []) {p0 : Nat}
    (hs : Stair26.isSmoothFrom p0 L = true) (i : Nat) :
    Worm.periodic L i ≤ prevAt L p0 i + 1 := by
  have hpos : 0 < L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
  have hlt : i % L.length < L.length := Nat.mod_lt i hpos
  exact getD_le_prev_of_isSmoothFrom p0 L (i % L.length) hs hlt

private theorem prevAt_succ {L : Worm.Worm} (hne : L ≠ []) {p0 : Nat}
    (hlast : Worm.lastVal L = p0) (i : Nat) :
    prevAt L p0 (i + 1) = Worm.periodic L i := by
  have hpos : 0 < L.length := by cases L with | nil => exact absurd rfl hne | cons _ _ => simp
  have hlt : i % L.length < L.length := Nat.mod_lt i hpos
  unfold prevAt Worm.periodic
  by_cases hzero : (i + 1) % L.length = 0
  · rw [if_pos hzero]
    have him : i % L.length = L.length - 1 := by
      have hmod : (i % L.length + 1) % L.length = 0 := by
        rw [Nat.mod_add_mod]
        exact hzero
      rcases Nat.lt_or_ge (i % L.length + 1) L.length with hlt2 | hge2
      · rw [Nat.mod_eq_of_lt hlt2] at hmod; omega
      · omega
    rw [him, getD_last_eq_lastVal L hne, hlast]
  · rw [if_neg hzero]
    have him : (i + 1) % L.length = i % L.length + 1 := by
      have hmod : (i + 1) % L.length = (i % L.length + 1) % L.length := (Nat.mod_add_mod i L.length 1).symm
      rcases Nat.lt_or_ge (i % L.length + 1) L.length with hlt2 | hge2
      · rw [hmod, Nat.mod_eq_of_lt hlt2]
      · have heq : i % L.length + 1 = L.length := by omega
        rw [heq, Nat.mod_self] at hmod
        exact absurd hmod hzero
    rw [him, Nat.add_sub_cancel]

private theorem isSmoothFrom_periodic_truncStream {L : Worm.Worm} (hne : L ≠ []) {p0 : Nat}
    (hs : Stair26.isSmoothFrom p0 L = true) (hlast : Worm.lastVal L = p0) :
    (idx n : Nat) →
    Stair26.isSmoothFrom (prevAt L p0 idx) (Worm.truncStream (Worm.periodic L) idx n) = true
  | idx, n => by
    rw [Worm.truncStream]
    by_cases hle : n ≤ Worm.periodic L idx
    · rw [if_pos hle]
      simp only [Stair26.isSmoothFrom, Bool.and_true, decide_eq_true_eq]
      have hper := periodic_le_prevAt hne hs idx
      omega
    · rw [if_neg hle]
      have hdec : n - (Worm.periodic L idx + 1) < n := by omega
      have ih := isSmoothFrom_periodic_truncStream hne hs hlast (idx + 1) (n - (Worm.periodic L idx + 1))
      rw [prevAt_succ hne hlast idx] at ih
      simp only [Stair26.isSmoothFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨periodic_le_prevAt hne hs idx, ih⟩
termination_by _ n => n

private theorem list_last_zero_of_append_zero : (G H0 T : List Nat) → (t : Nat) →
    H0 ≠ [] → T ++ [0] = G ++ t :: H0 → ∃ H0', H0 = H0' ++ [0]
  | G, H0, T, t, hne, heq => by
    rcases list_snoc_cases H0 with rfl | ⟨H0', z, rfl⟩
    · exact absurd rfl hne
    · have hrev := congrArg List.reverse heq
      simp [List.reverse_append] at hrev
      rcases hrev with ⟨rfl, _⟩
      exact ⟨H0', rfl⟩

private theorem smooth_pred_B_spec {Y : Worm.Worm} (hY : Worm.isStripped Y = true)
    (hs : Stair26.isSmooth Y = true) :
    let c := Worm.lastVal Y
    Stair26.isSmooth (Worm.wormPred Y) = true ∧
    Worm.lastVal (Worm.wormPred Y) = c - 1 ∧
    Worm.B Y ≠ [] ∧
    Stair26.isSmoothFrom (c - 1) (Worm.B Y) = true ∧
    Worm.lastVal (Worm.B Y) = c - 1 := by
  intro c
  obtain ⟨hYne, hc1⟩ := Worm.isStripped_iff.mp hY
  obtain ⟨T, hYrev⟩ := reverse_stripped_eq hYne
  obtain ⟨G, t, H0, hT0, hG, ht⟩ := first_lt c (T ++ [0]) ⟨0, by simp, by omega⟩
  rcases list_snoc_cases H0 with rfl | ⟨H0', z, hz⟩
  · -- H0 = [], so T = G, t = 0, and every entry of Y is ≥ c
    have hrev_t : 0 :: T.reverse = t :: G.reverse := by
      have hrev := congrArg List.reverse hT0
      simpa [List.reverse_append, List.reverse_cons] using hrev
    have ht0 : t = 0 := by
      injection hrev_t with h0t _
      exact h0t.symm
    have hT_eq : T = G := by
      injection hrev_t with _ hT_rev
      exact reverse_inj hT_rev
    have hY_eq : Y = G.reverse ++ [c] := by
      have hr := congrArg List.reverse hYrev
      rw [List.reverse_reverse, hT_eq] at hr
      simpa using hr
    have hG_ge : ∀ x ∈ G.reverse, c ≤ x := fun x hx => hG x (List.mem_reverse.mp hx)
    have hc_eq1 : c = 1 := by
      cases hGr : G.reverse with
      | nil =>
        rw [hGr] at hY_eq
        rw [hY_eq] at hs
        simp [Stair26.isSmooth, Stair26.isSmoothFrom] at hs
        omega
      | cons g gs =>
        have hcg : c ≤ g := hG_ge g (hGr ▸ .head gs)
        rw [hGr] at hY_eq
        rw [hY_eq] at hs
        simp [Stair26.isSmooth, Stair26.isSmoothFrom] at hs
        omega
    have hwp : Worm.wormPred Y = G.reverse ++ [0] := by
      rw [hY_eq, hc_eq1, Worm.wormPred_append_nonempty _ [1] (by simp), Worm.wormPred_singleton]
    have hr0 : Worm.r Y = 0 := by
      unfold Worm.r
      rw [hY_eq, hc_eq1, Worm.lastVal_append_nonempty _ [1] (by simp), Worm.lastVal_singleton]
      apply rScan_ge 1 1 0 (G.reverse ++ [1])
      intro x hx
      rcases List.mem_append.mp hx with hgx | h1
      · have := hG_ge x hgx; omega
      · rcases List.mem_singleton.mp h1 with rfl; exact Nat.le_refl 1
    have hB_eq : Worm.B Y = G.reverse ++ [0] := by
      unfold Worm.B
      rw [hr0, List.drop_zero, hwp]
    have hs_wp : Stair26.isSmooth (Worm.wormPred Y) = true := by
      rw [hwp]
      exact isSmoothFrom_snoc_le 0 G.reverse (c := c) (d := 0) (by omega)
        (by rw [← hY_eq]; exact hs)
    refine ⟨hs_wp, ?_, ?_, ?_, ?_⟩
    · rw [hwp, Worm.lastVal_append_nonempty _ [0] (by simp), Worm.lastVal_singleton, hc_eq1]
    · rw [hB_eq]; simp
    · rw [hB_eq, hc_eq1]; exact hwp ▸ hs_wp
    · rw [hB_eq, Worm.lastVal_append_nonempty _ [0] (by simp), Worm.lastVal_singleton, hc_eq1]
  · -- H0 ≠ [], so H0 ends in 0
    obtain ⟨H1, hH0_eq⟩ := list_last_zero_of_append_zero G H0 T t (by rw [hz]; simp) hT0
    have hT_eq : T = G ++ t :: H1 := by
      have hrev := congrArg List.reverse hT0
      rw [hH0_eq] at hrev
      simp [List.reverse_append, List.append_assoc] at hrev
      exact hrev
    have hY_eq : Y = (H1.reverse ++ [t] ++ G.reverse) ++ [c] := by
      have hr := congrArg List.reverse hYrev
      rw [List.reverse_reverse, hT_eq] at hr
      simpa [List.append_assoc] using hr
    have hG_ge : ∀ x ∈ G.reverse, c ≤ x := fun x hx => hG x (List.mem_reverse.mp hx)
    have happ := Stair26.isSmoothFrom_append 0 (H1.reverse ++ [t]) (G.reverse ++ [c])
    have hY_assoc : Y = (H1.reverse ++ [t]) ++ (G.reverse ++ [c]) := by
      rw [hY_eq]; simp [List.append_assoc]
    rw [hY_assoc] at hs
    unfold Stair26.isSmooth at hs
    rw [happ] at hs
    simp only [Bool.and_eq_true] at hs
    have hlast_H1t : Worm.lastVal (H1.reverse ++ [t]) = t :=
      Worm.lastVal_append_nonempty H1.reverse [t] (by simp)
    have hemp_H1t : (H1.reverse ++ [t]).isEmpty = false := by
      cases H1.reverse <;> simp
    simp only [hemp_H1t, Bool.false_eq_true, ↓reduceIte, hlast_H1t] at hs
    have ht_eq : t = c - 1 := by
      cases hGr : G.reverse with
      | nil =>
        rw [hGr] at hs
        simp [Stair26.isSmoothFrom] at hs
        omega
      | cons g gs =>
        have hcg : c ≤ g := hG_ge g (hGr ▸ .head gs)
        rw [hGr] at hs
        simp [Stair26.isSmoothFrom] at hs
        omega
    have hwp : Worm.wormPred Y = (H1.reverse ++ [t] ++ G.reverse) ++ [c - 1] := by
      rw [hY_eq, Worm.wormPred_append_nonempty _ [c] (by simp), Worm.wormPred_singleton]
    have hr_eq : Worm.r Y = H1.length + 1 := by
      have hr_assoc : Y = H1.reverse ++ [t] ++ G.reverse ++ [c] := hY_eq
      rw [hr_assoc, r_decomp_eq H1.reverse G.reverse t c ht hG_ge, List.length_reverse]
    have hB_eq : Worm.B Y = G.reverse ++ [c - 1] := by
      unfold Worm.B
      rw [hwp, hr_eq]
      have hlen_ht : (H1.reverse ++ [t]).length = H1.length + 1 := by simp
      have hassoc : (H1.reverse ++ [t] ++ G.reverse) ++ [c - 1] =
          (H1.reverse ++ [t]) ++ (G.reverse ++ [c - 1]) := by simp [List.append_assoc]
      rw [hassoc, ← hlen_ht, drop_len_append]
    have hs_G : Stair26.isSmoothFrom (c - 1) (G.reverse ++ [c - 1]) = true :=
      isSmoothFrom_snoc_le (c - 1) G.reverse (c := c) (d := c - 1) (by omega)
        (by rw [← ht_eq]; exact hs.2)
    have hs_wp : Stair26.isSmooth (Worm.wormPred Y) = true := by
      unfold Stair26.isSmooth
      have hwp_assoc : Worm.wormPred Y = (H1.reverse ++ [t]) ++ (G.reverse ++ [c - 1]) := by
        rw [hwp]; simp [List.append_assoc]
      rw [hwp_assoc, Stair26.isSmoothFrom_append, hemp_H1t]
      simp only [Bool.false_eq_true, ↓reduceIte, hlast_H1t, Bool.and_eq_true]
      refine ⟨hs.1, ?_⟩
      rw [ht_eq]
      exact hs_G
    refine ⟨hs_wp, ?_, ?_, ?_, ?_⟩
    · rw [hwp, Worm.lastVal_append_nonempty _ [c - 1] (by simp), Worm.lastVal_singleton]
    · rw [hB_eq]; simp
    · rw [hB_eq]; exact hs_G
    · rw [hB_eq, Worm.lastVal_append_nonempty _ [c - 1] (by simp), Worm.lastVal_singleton]

/-- Smoothness preservation of `Worm.cand`: if `Y ++ 0^z` is smooth and `Y` is stripped,
    then `Worm.cand Y n` is smooth for every `n : Nat`. -/
theorem isSmooth_cand : ∀ {Y : Worm.Worm} (z n : Nat),
    Stair26.isSmooth (Y ++ List.replicate z 0) = true →
    Worm.isStripped Y = true →
    Stair26.isSmooth (Worm.cand Y n) = true := by
  intro Y z n hs hY
  have hsY : Stair26.isSmooth Y = true := by
    unfold Stair26.isSmooth at hs ⊢
    rw [Stair26.isSmoothFrom_append] at hs
    exact (Bool.and_eq_true _ _).mp hs |>.1
  obtain ⟨hwp_s, hwp_last, hB_ne, hB_s, hB_last⟩ := smooth_pred_B_spec hY hsY
  have hwp_ne : Worm.wormPred Y ≠ [] := by
    have := (Worm.isStripped_iff.mp hY).1
    intro hnil
    have hl := congrArg List.length hnil
    rw [Worm.wormPred_length] at hl
    exact this (List.eq_nil_of_length_eq_zero hl)
  have hwp_emp : (Worm.wormPred Y).isEmpty = false := by
    cases h : Worm.wormPred Y with
    | nil => exact absurd h hwp_ne
    | cons _ _ => rfl
  unfold Worm.cand Stair26.isSmooth
  rw [Stair26.isSmoothFrom_append]
  simp only [hwp_emp, Bool.false_eq_true, ↓reduceIte, hwp_last, Bool.and_eq_true]
  refine ⟨hwp_s, ?_⟩
  have htr := isSmoothFrom_periodic_truncStream hB_ne hB_s hB_last 0 n
  have hprev0 : prevAt (Worm.B Y) (Worm.lastVal Y - 1) 0 = Worm.lastVal Y - 1 := by
    simp [prevAt]
  rw [hprev0] at htr
  exact htr

/-! ## 6. Positive Smooth Step (`m26_positive`) -/

def C_pos26 : Nat := 50

private theorem mem_le_wormSize_sub_one : (G : List Nat) → ∀ g ∈ G, g + 1 ≤ Worm.wormSize G
  | [], _, hg => nomatch hg
  | x :: xs, g, hg => by
    simp only [Worm.wormSize_cons]
    rcases List.mem_cons.mp hg with rfl | htl
    · omega
    · have := mem_le_wormSize_sub_one xs g htl
      omega

theorem m26_positive (Y : Worm.Worm) (z : Nat) (h : Int)
    (hY : Worm.isStripped Y = true)
    (hsmooth : Stair26.isSmooth (Y ++ List.replicate z 0) = true) :
    ∃ dt : Nat,
      1 ≤ dt ∧
      dt ≤ C_pos26 * (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3 ∧
      runFrom M26 dt (D26 (Y ++ List.replicate z 0) h) =
        D26 (Worm.cand Y (z + 1)) (h - 2) ∧
      ∀ i : Nat, i < dt →
        ¬ ((runFrom M26 i (D26 (Y ++ List.replicate z 0) h)).state = some qMark26 ∧
           (runFrom M26 i (D26 (Y ++ List.replicate z 0) h)).tape
             (runFrom M26 i (D26 (Y ++ List.replicate z 0) h)).head = symMark26) := by
  have hsY : Stair26.isSmooth Y = true := by
    unfold Stair26.isSmooth at hsmooth ⊢
    rw [Stair26.isSmoothFrom_append] at hsmooth
    exact (Bool.and_eq_true _ _).mp hsmooth |>.1
  obtain ⟨hYne, hc1⟩ := Worm.isStripped_iff.mp hY
  let c := Worm.lastVal Y
  have hc_ge1 : 1 ≤ c := hc1
  obtain ⟨T, hYrev⟩ := reverse_stripped_eq hYne
  obtain ⟨G, t, H0, hT0, hG, ht⟩ := first_lt c (T ++ [0]) ⟨0, by simp, by omega⟩
  -- Deduce `t = c - 1` from smoothness of `Y`
  have ht_eq : t = c - 1 := by
    rcases list_snoc_cases H0 with rfl | ⟨H0', z0, hz0⟩
    · have hrev_t : 0 :: T.reverse = t :: G.reverse := by
        have hrev := congrArg List.reverse hT0
        simpa [List.reverse_append, List.reverse_cons] using hrev
      have ht0 : t = 0 := by
        injection hrev_t with h0t _
        exact h0t.symm
      have hT_eq : T = G := by
        injection hrev_t with _ hT_rev
        exact reverse_inj hT_rev
      have hY_eq : Y = G.reverse ++ [c] := by
        have hr := congrArg List.reverse hYrev
        rw [List.reverse_reverse, hT_eq] at hr
        simpa using hr
      have hG_ge : ∀ x ∈ G.reverse, c ≤ x := fun x hx => hG x (List.mem_reverse.mp hx)
      have hc_eq1 : c = 1 := by
        cases hGr : G.reverse with
        | nil =>
          rw [hGr] at hY_eq; rw [hY_eq] at hsY
          simp [Stair26.isSmooth, Stair26.isSmoothFrom] at hsY
          omega
        | cons g gs =>
          have hcg : c ≤ g := hG_ge g (hGr ▸ .head gs)
          rw [hGr] at hY_eq; rw [hY_eq] at hsY
          simp [Stair26.isSmooth, Stair26.isSmoothFrom] at hsY
          omega
      omega
    · obtain ⟨H1, hH0_eq⟩ := list_last_zero_of_append_zero G H0 T t (by rw [hz0]; simp) hT0
      have hT_eq : T = G ++ t :: H1 := by
        have hrev := congrArg List.reverse hT0
        rw [hH0_eq] at hrev
        simp [List.reverse_append, List.append_assoc] at hrev
        exact hrev
      have hY_eq : Y = (H1.reverse ++ [t]) ++ (G.reverse ++ [c]) := by
        have hr := congrArg List.reverse hYrev
        rw [List.reverse_reverse, hT_eq] at hr
        simpa [List.append_assoc] using hr
      have hG_ge : ∀ x ∈ G.reverse, c ≤ x := fun x hx => hG x (List.mem_reverse.mp hx)
      rw [hY_eq] at hsY
      unfold Stair26.isSmooth at hsY
      rw [Stair26.isSmoothFrom_append] at hsY
      simp only [Bool.and_eq_true] at hsY
      have hemp_H1t : (H1.reverse ++ [t]).isEmpty = false := by cases H1.reverse <;> simp
      have hlast_H1t : Worm.lastVal (H1.reverse ++ [t]) = t :=
        Worm.lastVal_append_nonempty H1.reverse [t] (by simp)
      simp only [hemp_H1t, Bool.false_eq_true, ↓reduceIte, hlast_H1t] at hsY
      cases hGr : G.reverse with
      | nil =>
        rw [hGr] at hsY
        simp [Stair26.isSmoothFrom] at hsY
        omega
      | cons g gs =>
        have hcg : c ≤ g := hG_ge g (hGr ▸ .head gs)
        rw [hGr] at hsY
        simp [Stair26.isSmoothFrom] at hsY
        omega
  -- `H = H0 ++ [0]` is nonempty because `A = [0]`
  let H := H0 ++ [0]
  have hHne : H ≠ [] := by simp [H]
  have hT0A : T ++ [0, 0] = G ++ t :: H := by
    have h00 : T ++ [0, 0] = (T ++ [0]) ++ [0] := by simp [List.append_assoc]
    rw [h00, hT0]
    dsimp [H]
    simp [List.append_assoc]
  -- 1. Input encoding
  have hRevIn : ([0, 0] ++ Y ++ List.replicate z 0).reverse =
      List.replicate z 0 ++ (c :: (G ++ t :: H)) := by
    rw [List.reverse_append, List.reverse_append, List.reverse_replicate, hYrev]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
    have h00 : [0, 0] = ([] : List Nat) ++ [0, 0] := rfl
    change List.replicate z 0 ++ (c :: (T ++ [0, 0])) = List.replicate z 0 ++ (c :: (G ++ t :: H))
    rw [hT0A]
  have hEncIn : encSeq26 ([0, 0] ++ Y ++ List.replicate z 0) =
      cells (List.replicate z .pU ++ List.replicate c .pX ++
        .pU :: (blocksG G ++ (List.replicate (c - 1) .pX ++ .pU :: pw H))) := by
    unfold encSeq26
    rw [hRevIn, pw_replicate_zero_append z (by simp)]
    rw [pw_cons_ne c (by cases G <;> simp)]
    rw [pw_append_blocksG G (t :: H) (by simp)]
    rw [pw_cons_ne t hHne, ht_eq]
    simp [List.append_assoc]
  -- 2. Donor `Worm.B Y` and candidate bridge
  have hS0_rev : ([0, 0] ++ Y).reverse = c :: (G ++ t :: H) := by
    rw [List.reverse_append, hYrev]
    change c :: (T ++ [0, 0]) = c :: (G ++ t :: H)
    rw [hT0A]
  have hS0_eq : [0, 0] ++ Y = H.reverse ++ [t] ++ G.reverse ++ [c] := by
    have hr := congrArg List.reverse hS0_rev
    rw [List.reverse_reverse] at hr
    rw [hr]
    simp [List.reverse_append, List.append_assoc]
  have hGrev : ∀ x ∈ G.reverse, c ≤ x := fun x hx => hG x (List.mem_reverse.mp hx)
  have hPredS0 : Worm.wormPred ([0, 0] ++ Y) = H.reverse ++ [t] ++ G.reverse ++ [c - 1] := by
    rw [hS0_eq]
    have hassoc : H.reverse ++ [t] ++ G.reverse ++ [c] = (H.reverse ++ [t] ++ G.reverse) ++ [c] := rfl
    rw [hassoc, Worm.wormPred_append_nonempty _ [c] (by simp), Worm.wormPred_singleton]
  have hrS0 : Worm.r ([0, 0] ++ Y) = H.length + 1 := by
    rw [hS0_eq, r_decomp_eq H.reverse G.reverse t c ht hGrev, List.length_reverse]
  have hBS0 : Worm.B ([0, 0] ++ Y) = G.reverse ++ [c - 1] := by
    unfold Worm.B
    rw [hPredS0, hrS0]
    have hlen_ht : (H.reverse ++ [t]).length = H.length + 1 := by simp
    have hassoc : H.reverse ++ [t] ++ G.reverse ++ [c - 1] =
        (H.reverse ++ [t]) ++ (G.reverse ++ [c - 1]) := by simp [List.append_assoc]
    rw [hassoc, ← hlen_ht, drop_len_append]
  have hBY : Worm.B Y = G.reverse ++ [c - 1] := by
    have hint := Worm.B_prefix_intact [0] hY
    change Worm.B ([0, 0] ++ Y) = Worm.B Y at hint
    rw [← hint, hBS0]
  let B0 := G.reverse ++ [c - 1]
  let Lout := Worm.truncStream (Worm.periodic B0) 0 (z + 1)
  have hCandS0 : [0, 0] ++ Worm.cand Y (z + 1) =
      (H.reverse ++ [t] ++ G.reverse ++ [c - 1]) ++ Lout := by
    have hint := (Worm.cand_prefix_intact [0] hY (z + 1)).symm
    change [0, 0] ++ Worm.cand Y (z + 1) = Worm.cand ([0, 0] ++ Y) (z + 1) at hint
    rw [hint]
    unfold Worm.cand
    rw [hPredS0, hBS0]
  let beta : List Pr := List.replicate (c - 1) Pr.pX ++ [Pr.pU] ++ blocksG G
  let rest : List Pr := List.replicate (c - 1) Pr.pX ++ Pr.pU :: pw H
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
  have hEncOut : encSeq26 ([0, 0] ++ Worm.cand Y (z + 1)) =
      cells (iter (cpy beta.length) (z + 1) ([.pU] ++ beta ++ rest)) := by
    unfold encSeq26
    rw [hCandS0]
    have hrev_out : ((H.reverse ++ [t] ++ G.reverse ++ [c - 1]) ++ Lout).reverse =
        Lout.reverse ++ ((c - 1) :: (G ++ (t :: H))) := by
      simp [List.reverse_append, List.append_assoc]
    rw [hrev_out]
    rw [pw_append_blocksG Lout.reverse _ (by simp)]
    rw [pw_cons_ne (c - 1) (by cases G <;> simp)]
    rw [pw_append_blocksG G (t :: H) (by simp)]
    rw [pw_cons_ne t hHne, ht_eq]
    rw [hCopy1, hC_blocks]
    dsimp [beta, rest]
    simp [List.append_assoc]
  -- 3. Size bound `N_sz := wormSize (Y ++ 0^z) + 2`
  let N_sz := Worm.wormSize (Y ++ List.replicate z 0) + 2
  have hN_bound : c + 1 + Worm.wormSize G + z + 1 ≤ N_sz := by
    have hszY : Worm.wormSize Y = (c + 1) + Worm.wormSize T := by
      rw [← wormSize_reverse Y, hYrev, Worm.wormSize_cons]
    have hszT0 : Worm.wormSize T + 2 = Worm.wormSize G + (t + 1) + Worm.wormSize H := by
      have h1 : Worm.wormSize (T ++ [0, 0]) = Worm.wormSize T + 2 := by
        rw [Worm.wormSize_append]; simp [Worm.wormSize_cons]
      rw [← h1, hT0A, Worm.wormSize_append, Worm.wormSize_cons]
      omega
    have hszYZ : Worm.wormSize (Y ++ List.replicate z 0) = Worm.wormSize Y + z := by
      rw [Worm.wormSize_append, Worm.wormSize_replicate_zero]
    dsimp [N_sz]
    omega
  have hN5 : 2 ≤ N_sz := by omega
  let k := beta.length
  have hk_val : k = c + Worm.wormSize G := by dsimp [k, beta]; simp; omega
  have hk1 : 1 ≤ k := by omega
  have hkN : k ≤ N_sz := by omega
  have hcN : c ≤ N_sz := by omega
  have hG_bound : ∀ g ∈ G, c ≤ g ∧ g ≤ N_sz := by
    intro g hg_mem
    refine ⟨hG g hg_mem, ?_⟩
    have hmem_le := mem_le_wormSize_sub_one G g hg_mem
    omega
  -- 4. Full physical `EvNoMark26` chain
  let b_word : Int := h + 2 * ↑(z + 1)
  let target := D26 (Worm.cand Y (z + 1)) (h - 2)
  have hEv : EvNoMark26 (50 * N_sz ^ 3) (D26 (Y ++ List.replicate z 0) h) (· = target) := by
    unfold D26
    rw [DSeq26_eq_KR, ← List.append_assoc [0, 0] Y _, hEncIn]
    have hcells_split :
        cells (List.replicate z .pU ++ List.replicate c .pX ++
          .pU :: (blocksG G ++ (List.replicate (c - 1) .pX ++ .pU :: pw H))) =
        cells (List.replicate z .pU) ++
          cells (List.replicate ((c - 1) + 1) .pX ++ .pU :: (blocksG G ++ rest)) := by
      have hc_eq : c = (c - 1) + 1 := by omega
      conv => lhs; rw [hc_eq]
      dsimp [rest]
      simp [cells_append, List.append_assoc]
    rw [hcells_split]
    have hRounds := rounds (N := (12 * N_sz * N_sz + 14 * N_sz + 1) + (8 * N_sz * N_sz + 20 * N_sz + 9))
      (S := N_sz)
      c rest b_word (rc (List.replicate (z + 1) .pO)) hc_ge1 G hG_bound
      [] .pO 0 0 ⟨.inr rfl, [], trivial, rfl⟩ (by omega) (by
        intro Q'' sep'' p'' m'' hQ'' hm'' heq
        have hQ_len : Q''.length + 1 + (p'' + (c - 1) + m'') = k := by
          have hl := congrArg List.length heq
          dsimp [k, beta]
          simp at hl ⊢
          omega
        dsimp [rest]
        refine round_fail_setup (N := 12 * N_sz * N_sz + 14 * N_sz + 1) Q'' sep'' p'' c m'' (pw H) b_word
          (rc (List.replicate (z + 1) .pO)) hc_ge1 hcN hm'' hQ'' (by rw [hQ_len]; exact hkN) (by
            intro W_all hW_all hW_eq
            have hW_beta : W_all ++ [.pU] = beta := by
              have hfull : [.pO] ++ (W_all ++ [.pU]) = [.pO] ++ beta := by
                have hassoc : [.pO] ++ (W_all ++ [.pU]) = ([.pO] ++ W_all) ++ [.pU] := by
                  simp
                rw [hassoc, hW_eq]
                dsimp [beta]
                simpa [List.append_assoc] using heq
              exact append_cancel_left [.pO] _ _ hfull
            let W0 := ([.pU] ++ W_all) ++ ([.pU] ++ rest)
            have hW0_eq : W0 = [.pU] ++ beta ++ rest := by
              dsimp [W0]
              rw [← hW_beta]
              simp [List.append_assoc]
            have hrest_XU : AllXU rest :=
              AllXU_append (AllXU_replicate_pX _) ⟨.inr rfl, AllXU_pw H⟩
            have hW0_XU : AllXU W0 :=
              AllXU_append (AllXU_append ⟨.inr rfl, trivial⟩ hW_all) ⟨.inr rfl, hrest_XU⟩
            have hW_len1 : W_all.length + 1 = k := by
              have := congrArg List.length hW_beta
              dsimp [k]; simp at this ⊢; omega
            have hk_W0 : k ≤ W0.length := by
              dsimp [W0]; simp; omega
            let W_fin := iter (cpy k) (z + 1) W0
            have hW_fin_XU : AllXU W_fin := AllXU_iter_cpy k (z + 1) hW0_XU
            have hW_fin_len : W_fin.length = (z + 1) + W0.length := iter_cpy_length k (z + 1) W0
            have hk_fin : k ≤ W_fin.length := by omega
            have hPfx_len : (W_fin.take k).length = k := List.length_take_of_le hk_fin
            have hPfx_XU : AllXU (W_fin.take k) := AllXU_take hW_fin_XU
            have hSettle : EvNoMark26 (0 + (W_fin.take k).length * (6 * (W_fin.take k).length + 8) + 1)
                (KL 5 (h + 2 * ↑k) (rc (W_fin.take k)) (cells (W_fin.drop k))) (· = target) :=
              settle_loop (W_fin.take k) (W_fin.drop k) (h + 2 * ↑k) hPfx_XU (by
                apply ev_done
                rw [hPfx_len, List.take_append_drop]
                have hb_fin : (h + 2 * ↑k) - 2 * ↑k - 2 = h - 2 := by omega
                rw [hb_fin]
                dsimp [target, D26]
                have hEncOut' : encSeq26 (0 :: 0 :: Worm.cand Y (z + 1)) =
                    cells (iter (cpy beta.length) (z + 1) ([.pU] ++ beta ++ rest)) := hEncOut
                rw [DSeq26_eq_KR, hEncOut', ← hW0_eq])
            have hCopy := copy_paid_loop k hk1 (z + 1) W0 (b_word + 2 * ↑(W_all.length + 1))
              hk_W0 hW0_XU (by
                have hb_copy : b_word + 2 * ↑(W_all.length + 1) - 2 * ↑(z + 1) = h + 2 * ↑k := by
                  dsimp [b_word]; omega
                rw [hb_copy]
                exact hSettle)
            have hW0_split : W0 = (Pr.pU :: W_all) ++ (Pr.pU :: rest) := by
              dsimp [W0]
            have hW0_pfx_len : (Pr.pU :: W_all).length = k := by simp; omega
            have htake_W0 : W0.take k = [.pU] ++ W_all := by
              rw [hW0_split, ← hW0_pfx_len, take_len_append]; rfl
            have hdrop_W0 : W0.drop k = [.pU] ++ rest := by
              rw [hW0_split, ← hW0_pfx_len, drop_len_append]; rfl
            rw [htake_W0, hdrop_W0] at hCopy
            have hrc_copy : rc (List.replicate (z + 1) .pO ++ ([.pU] ++ W_all)) =
                rc ([.pU] ++ W_all) ++ rc (List.replicate (z + 1) .pO) :=
              rc_append _ _
            rw [hrc_copy] at hCopy
            have hcells_copy : cells ([.pU] ++ rest) =
                cells ([.pU] ++ List.replicate (c - 1) .pX ++ .pU :: pw H) := by
              dsimp [rest]
            rw [hcells_copy] at hCopy
            refine ev_mono ?_ hCopy
            rw [hPfx_len]
            have hc1 : (z + 1) * (6 * k + 6) ≤ N_sz * (6 * N_sz + 6) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hc2 : k * (6 * k + 8) ≤ N_sz * (6 * N_sz + 8) :=
              Nat.mul_le_mul (by omega) (by omega)
            have hd1 : N_sz * (6 * N_sz + 6) = 6 * (N_sz * N_sz) + 6 * N_sz := by
              rw [Nat.mul_add, ← Nat.mul_assoc N_sz 6 N_sz, Nat.mul_comm N_sz 6, Nat.mul_assoc 6 N_sz N_sz]
            have hd2 : N_sz * (6 * N_sz + 8) = 6 * (N_sz * N_sz) + 8 * N_sz := by
              rw [Nat.mul_add, ← Nat.mul_assoc N_sz 6 N_sz, Nat.mul_comm N_sz 6, Nat.mul_assoc 6 N_sz N_sz, Nat.mul_comm N_sz 8]
            rw [hd1] at hc1
            rw [hd2] at hc2
            simp only [Nat.mul_assoc] at hc1 hc2 ⊢
            omega))
    have hb_head : (h + 2 + 2 * ↑z) + 2 * ↑(c - 1) + 4 =
        b_word + 2 * ↑(([] : List Pr).length + 1 + (0 + (c - 1) + 0) + 1) := by
      dsimp [b_word]; simp; omega
    have hrc_head :
        rc ([] ++ [.pO] ++ List.replicate 0 .pX ++ List.replicate (c - 1) .pG ++
            List.replicate 0 .pX ++ [.pU]) ++ rc (List.replicate (z + 1) .pO) =
        rc ([.pO] ++ List.replicate (c - 1) .pG ++ [.pU]) ++ rc (List.replicate (z + 1) .pO) := by
      simp
    rw [← hb_head, hrc_head] at hRounds
    have hHead := head_setup (c - 1) (h + 2 + 2 * ↑z) (rc (List.replicate (z + 1) .pO))
      (blocksG G ++ rest) hRounds
    have hU := uloop z 1 (h + 2) []
      (cells (List.replicate (c - 1 + 1) .pX ++ .pU :: (blocksG G ++ rest))) (by
        have h1z : 1 + z = z + 1 := by omega
        rw [h1z, List.append_nil]
        exact hHead)
    have hOpen := opening h (cells (List.replicate z .pU) ++
        cells (List.replicate (c - 1 + 1) .pX ++ .pU :: (blocksG G ++ rest))) (by
      have hrc1 : rc (List.replicate 1 .pO) ++ [] = rc [.pO] := by simp
      rw [← hrc1]
      exact hU)
    refine ev_mono ?_ hOpen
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
    have htail_step :
        ((12 * N_sz * N_sz + 14 * N_sz + 1) + (8 * N_sz * N_sz + 20 * N_sz + 9)) +
        (2 * (c - 1) + 6) + 2 * z + 10 ≤ 23 * (N_sz * N_sz * N_sz) := by
      have h12 : 12 * N_sz * N_sz = 12 * (N_sz * N_sz) := Nat.mul_assoc 12 N_sz N_sz
      have h8 : 8 * N_sz * N_sz = 8 * (N_sz * N_sz) := Nat.mul_assoc 8 N_sz N_sz
      omega
    omega
  rcases hEv with ⟨cf, dt, hdt_le, hs, rfl⟩
  have hdt_pos : 1 ≤ dt := by
    cases dt with
    | zero =>
      have heq_cfg : D26 (Y ++ List.replicate z 0) h = target := hs.1
      have hhead := congrArg Spec.Config.head heq_cfg
      dsimp [D26, DSeq26, target] at hhead
      omega
    | succ _ => omega
  have hpow_le : N_sz ^ 3 ≤ (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3 :=
    Nat.pow_le_pow_left (by dsimp [N_sz]; omega) 3
  have hdt_ub : dt ≤ C_pos26 * (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3 :=
    Nat.le_trans hdt_le (Nat.mul_le_mul_left C_pos26 hpow_le)
  exact ⟨dt, hdt_pos, hdt_ub, hs.1, stepsNoMark_no_mark11 hs⟩

end BeeperPA.Machine26Stair

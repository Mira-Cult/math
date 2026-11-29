import BeeperPA.Stair26.SmoothedRank

/-!
# Truncation & Lowering Closure of `SF`, Staircase Roots, Candidate Closure, and Greedy Property

Formalizes the second half of `kapila-stair-transition-beeper-26/README.md` §3:
- Raw prefix closure (`InSF_prefix`) and last-digit lowering closure (`InSF_snoc_le`) of `InSF`
- Staircase roots in `SF` (`stair_inSF`) and rank lower bound `tau_le_o_stripped_stair`
- Exact agreement of smoothed Beklemishev expansions (`expWorm_smoothFrom_exists`),
  giving `expWorm_inSF` and `cand_inSF`
- Periodic upper bound (`le_lex_periodic_of_inSF`) and smoothed greedy theorem (`cand_smooth_greedy`):
  `o (cand Y n) = max { β < o Y : smoothNorm β ≤ wormSize Y + n }` for stripped `Y ∈ SF`.
-/

set_option autoImplicit false

namespace BeeperPA.Stair26

open BeeperPA.Ordinal
open BeeperPA.Ordinal.E0
open BeeperPA.Worm
open BeeperPA.Worm.OrdinalExtra

/-! ## 1. Raw Truncation and Last-Digit Lowering Closure of `InSF` -/

theorem smoothFrom_append_nonempty (p : Nat) {U : Worm} (V : Worm) (hU : U ≠ []) :
    smoothFrom p (U ++ V) = smoothFrom p U ++ smoothFrom (lastVal U) V := by
  rw [smoothFrom_append]
  cases U with
  | nil => exact absurd rfl hU
  | cons _ _ => rfl

@[simp] theorem prevHeight_smoothFrom (p : Nat) (U : Worm) :
    prevHeight (smoothFrom p U) = if U.isEmpty then 0 else lastVal U := by
  cases U with
  | nil => rfl
  | cons u us =>
    have hne := smoothFrom_ne_nil p (cons_ne_nil_worm u us)
    rw [prevHeight_of_ne_nil hne, lastVal_smoothFrom p (cons_ne_nil_worm u us)]
    rfl

@[simp] theorem prevHeight_smoothFrom_zero (U : Worm) :
    prevHeight (smoothFrom 0 U) = prevHeight U :=
  prevHeight_smoothFrom 0 U

theorem isNF_pair_ge : (y x : Nat) → y ≤ x → isNF [x, y] = true
  | 0, x, _ => isNF_snoc_zero (isNF_singleton x)
  | y + 1, x, hle => by
    obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ x)
    rw [Nat.add_comm 1 x', isNF_eq]
    have hnall : isAllZero [x' + 1, y + 1] = false := rfl
    rw [if_neg (by rw [hnall]; decide)]
    dsimp only [headBlock, tailBlocks, nonIncBlocks, decrWorm_cons, Nat.add_sub_cancel, decrWorm_nil]
    exact isNF_pair_ge y x' (by omega)

/-- Key NF ramp-insertion lemma (`README.md` lines 287–298):
    if `P ++ [a]` is NF with `prevHeight P < t < a` and `v ≤ t`, then `P ++ [t, v]` is NF. -/
theorem isNF_insert_ramp_snoc_aux : (h : Nat) → ∀ (P : Worm) (t a v : Nat),
    maxLetter (P ++ [a]) ≤ h →
    isNF (P ++ [a]) = true →
    prevHeight P < t → t < a → v ≤ t →
    isNF (P ++ [t, v]) = true := by
  intro h
  induction h with
  | zero =>
    intro P t a _ hm _ _ hta _
    have hmem : a ∈ P ++ [a] := List.mem_append_right P (.head [])
    have := mem_le_maxLetter hmem
    omega
  | succ h ih =>
    intro P t a v hm hnf hpt hta hvt
    cases v with
    | zero =>
      have hPa_le : isNF (P ++ [t]) = true := isNF_snoc_le P (Nat.le_of_lt hta) hnf
      simpa [List.append_assoc] using isNF_snoc_zero hPa_le
    | succ v0 =>
      have ht1 : 1 ≤ t := by omega
      have ha2 : 2 ≤ a := by omega
      rcases Nat.eq_or_lt_of_le (Nat.zero_le (prevHeight P)) with hp0 | hp_pos
      · have hex_Bs : ∃ Bs : List Worm,
            blocks (P ++ [a]) = Bs ++ [[a]] ∧
            blocks (P ++ [t, v0 + 1]) = Bs ++ [[t, v0 + 1]] := by
          have ha_zf : isZeroFree [a] = true := by simp [isZeroFree]; omega
          have htv_zf : isZeroFree [t, v0 + 1] = true := by simp [isZeroFree]; omega
          cases P with
          | nil =>
            exact ⟨[], blocks_of_isZeroFree ha_zf, blocks_of_isZeroFree htv_zf⟩
          | cons x xs =>
            have hlast0 : lastVal (x :: xs) = 0 := by
              rw [prevHeight_of_ne_nil (cons_ne_nil_worm x xs)] at hp0
              exact hp0.symm
            obtain ⟨P0, hPeq, _⟩ := snoc_decomp (x :: xs) (cons_ne_nil_worm x xs)
            rw [hlast0] at hPeq
            refine ⟨blocks P0, ?_, ?_⟩
            · rw [hPeq, blocks_append_zero, blocks_of_isZeroFree ha_zf]
            · rw [hPeq, blocks_append_zero, blocks_of_isZeroFree htv_zf]
        obtain ⟨Bs, hbl_orig, hbl_new⟩ := hex_Bs
        have horig : BlockChainNF isNF (Bs ++ [[a]]) := by
          rw [← hbl_orig]; exact (isNF_iff_BlockChainNF (P ++ [a])).mp hnf
        have hdec_tv_nf : isNF [t - 1, v0] = true := isNF_pair_ge v0 (t - 1) (by omega)
        rw [isNF_iff_BlockChainNF, hbl_new]
        apply BlockChainNF_replace_tail horig
        · apply BlockChainNF_singleton_of_isNF
          intro _
          simpa using hdec_tv_nf
        · right
          refine ⟨cons_ne_nil_worm a [], ?_⟩
          intro C hC
          rcases List.mem_singleton.mp hC with rfl
          unfold theta
          simp only [decrWorm_cons, Nat.add_sub_cancel, decrWorm_nil]
          have hlt1 : o [t - 1, v0] < o [t - 1 + 1] := by
            simpa using o_lt_snoc_succ_of_isNF (W := []) (U := [v0]) (a := t - 1) hdec_tv_nf
          have ht_rw : t - 1 + 1 = t := by omega
          rw [ht_rw] at hlt1
          have hle2 : o [t] ≤ o [a - 1] := by
            rcases Nat.eq_or_lt_of_le (by omega : t ≤ a - 1) with heq | hlt
            · rw [heq]; exact le_refl _
            · simpa using le_of_lt (o_lt_snoc_of_lt [] hlt)
          exact le_of_lt (lt_of_lt_of_le hlt1 hle2)
      · have hP_ne : P ≠ [] := by intro hc; subst hc; simp at hp_pos
        let p := lastVal P
        have hp_eq : prevHeight P = p := prevHeight_of_ne_nil hP_ne
        rw [hp_eq] at hp_pos hpt
        obtain ⟨P_init, hPeq, _⟩ := snoc_decomp P hP_ne
        change P = P_init ++ [p] at hPeq
        have hex_D : ∃ Bs : List Worm, ∃ D0 : Worm,
            isZeroFree D0 = true ∧
            let D := D0 ++ [p]
            blocks (P ++ [a]) = Bs ++ [D ++ [a]] ∧
            blocks (P ++ [t, v0 + 1]) = Bs ++ [D ++ [t, v0 + 1]] := by
          have hp_ne : p ≠ 0 := by omega
          have ha_ne : a ≠ 0 := by omega
          have ht_ne : t ≠ 0 := by omega
          rcases zero_decomp P_init with hD0_zf | ⟨P0, D0, hD0_zf, rfl⟩
          · refine ⟨[], P_init, hD0_zf, ?_, ?_⟩
            · have hzf1 : isZeroFree ((P_init ++ [p]) ++ [a]) = true := by
                rw [isZeroFree_append, isZeroFree_append, hD0_zf]
                simp [isZeroFree, hp_ne, ha_ne]
              rw [hPeq, blocks_of_isZeroFree hzf1]; rfl
            · have hzf2 : isZeroFree ((P_init ++ [p]) ++ [t, v0 + 1]) = true := by
                rw [isZeroFree_append, isZeroFree_append, hD0_zf]
                simp [isZeroFree, hp_ne, ht_ne]
              rw [hPeq, blocks_of_isZeroFree hzf2]; rfl
          · refine ⟨blocks P0, D0, hD0_zf, ?_, ?_⟩
            · have hzf1 : isZeroFree ((D0 ++ [p]) ++ [a]) = true := by
                rw [isZeroFree_append, isZeroFree_append, hD0_zf]
                simp [isZeroFree, hp_ne, ha_ne]
              have heq1 : P ++ [a] = P0 ++ [0] ++ ((D0 ++ [p]) ++ [a]) := by
                rw [hPeq]; simp [List.append_assoc]
              rw [heq1, blocks_append_zero, blocks_of_isZeroFree hzf1]
            · have hzf2 : isZeroFree ((D0 ++ [p]) ++ [t, v0 + 1]) = true := by
                rw [isZeroFree_append, isZeroFree_append, hD0_zf]
                simp [isZeroFree, hp_ne, ht_ne]
              have heq2 : P ++ [t, v0 + 1] = P0 ++ [0] ++ ((D0 ++ [p]) ++ [t, v0 + 1]) := by
                rw [hPeq]; simp [List.append_assoc]
              rw [heq2, blocks_append_zero, blocks_of_isZeroFree hzf2]
        obtain ⟨Bs, D0, hD0_zf, hbl_orig, hbl_new⟩ := hex_D
        let D := D0 ++ [p]
        change blocks (P ++ [a]) = Bs ++ [D ++ [a]] at hbl_orig
        change blocks (P ++ [t, v0 + 1]) = Bs ++ [D ++ [t, v0 + 1]] at hbl_new
        have horig : BlockChainNF isNF (Bs ++ [D ++ [a]]) := by
          rw [← hbl_orig]; exact (isNF_iff_BlockChainNF (P ++ [a])).mp hnf
        have hDa_ne : D ++ [a] ≠ [] := append_singleton_ne_nil D a
        have hDa_zf : isZeroFree (D ++ [a]) = true := by
          unfold D
          rw [isZeroFree_append, isZeroFree_append, hD0_zf]
          simp [isZeroFree, show p ≠ 0 by omega, show a ≠ 0 by omega]
        have hDa_in : D ++ [a] ∈ blocks (P ++ [a]) := by
          rw [hbl_orig]; exact List.mem_append_right _ (.head [])
        have hdec_nf : isNF (decrWorm (D ++ [a])) = true :=
          horig.1 (D ++ [a]) (List.mem_append_right _ (.head [])) hDa_ne
        have hdec_m : maxLetter (decrWorm (D ++ [a])) ≤ h := by
          have hlt1 := maxLetter_decrWorm_lt hDa_ne hDa_zf
          have hle2 := blocks_maxLetter_le _ hDa_in
          omega
        let D' := decrWorm D
        have hdec_Da : decrWorm (D ++ [a]) = D' ++ [a - 1] := by
          dsimp only [D']; rw [decrWorm_append]; rfl
        rw [hdec_Da] at hdec_nf hdec_m
        have hp_dec : prevHeight D' = p - 1 := by
          dsimp only [D', D]
          rw [decrWorm_append]
          simp [prevHeight_snoc]
        have hdec_new_nf : isNF (D' ++ [t - 1, v0]) = true :=
          ih D' (t - 1) (a - 1) v0 hdec_m hdec_nf
            (by rw [hp_dec]; omega) (by omega) (by omega)
        have hdec_Dtv : decrWorm (D ++ [t, v0 + 1]) = D' ++ [t - 1, v0] := by
          dsimp only [D']; rw [decrWorm_append]; rfl
        rw [isNF_iff_BlockChainNF, hbl_new]
        apply BlockChainNF_replace_tail horig
        · apply BlockChainNF_singleton_of_isNF
          intro _
          rw [hdec_Dtv]
          exact hdec_new_nf
        · right
          refine ⟨hDa_ne, ?_⟩
          intro C hC
          rcases List.mem_singleton.mp hC with rfl
          unfold theta
          rw [hdec_Dtv, hdec_Da]
          have hnf_assoc : isNF (D' ++ [t - 1] ++ [v0]) = true := by
            simpa [List.append_assoc] using hdec_new_nf
          have hlt1 : o (D' ++ [t - 1] ++ [v0]) < o (D' ++ [t - 1 + 1]) :=
            o_lt_snoc_succ_of_isNF hnf_assoc
          have ht_rw : t - 1 + 1 = t := by omega
          rw [ht_rw] at hlt1
          have hlt1' : o (D' ++ [t - 1, v0]) < o (D' ++ [t]) := by
            simpa [List.append_assoc] using hlt1
          have hle2 : o (D' ++ [t]) ≤ o (D' ++ [a - 1]) := by
            rcases Nat.eq_or_lt_of_le (by omega : t ≤ a - 1) with heq | hlt
            · rw [heq]; exact le_refl _
            · exact le_of_lt (o_lt_snoc_of_lt D' hlt)
          exact le_of_lt (lt_of_lt_of_le hlt1' hle2)

theorem isNF_insert_ramp_snoc {P : Worm} {t a v : Nat}
    (hnf : isNF (P ++ [a]) = true)
    (hpt : prevHeight P < t) (hta : t < a) (hvt : v ≤ t) :
    isNF (P ++ [t, v]) = true :=
  isNF_insert_ramp_snoc_aux (maxLetter (P ++ [a])) P t a v (Nat.le_refl _) hnf hpt hta hvt

private theorem list_append_split : (A B P R : Worm) →
    A ++ B = P ++ R →
    (∃ M : Worm, A = P ++ M ∧ R = M ++ B) ∨
    (∃ K : Worm, K ≠ [] ∧ P = A ++ K ∧ B = K ++ R)
  | A, _, [], R, heq => .inl ⟨A, rfl, heq.symm⟩
  | [], B, p :: ps, R, heq => .inr ⟨p :: ps, cons_ne_nil_worm p ps, rfl, heq⟩
  | a :: as, B, p :: ps, R, heq => by
    simp only [List.cons_append] at heq
    injection heq with hap htl
    subst hap
    rcases list_append_split as B ps R htl with ⟨M, rfl, rfl⟩ | ⟨K, hKne, rfl, rfl⟩
    · exact .inl ⟨M, rfl, rfl⟩
    · exact .inr ⟨K, hKne, rfl, rfl⟩

private theorem prefix_rampSteps_snoc : (m q : Nat) → (U V : Worm) → U ≠ [] →
    rampSteps (q + 1) m ++ [q + 1 + m] = U ++ V →
    ∃ k : Nat, k ≤ m ∧ U = rampSteps (q + 1) k ++ [q + 1 + k]
  | 0, _, [], _, hne, _ => absurd rfl hne
  | 0, q, u :: us, V, _, heq => by
    simp only [rampSteps, Nat.add_zero, List.nil_append, List.cons_append] at heq
    injection heq with hu htl
    subst hu
    have hus : us = [] := (List.append_eq_nil_iff.mp htl.symm).1
    subst hus
    exact ⟨0, Nat.le_refl 0, rfl⟩
  | m + 1, _, [], _, hne, _ => absurd rfl hne
  | m + 1, q, u :: us, V, _, heq => by
    have hidx : q + 1 + (m + 1) = (q + 1) + 1 + m := by omega
    rw [rampSteps, List.cons_append, hidx] at heq
    simp only [List.cons_append] at heq
    injection heq with hu htl
    subst hu
    cases us with
    | nil =>
      exact ⟨0, Nat.zero_le _, rfl⟩
    | cons u2 us2 =>
      obtain ⟨k, hk, hU_tail⟩ :=
        prefix_rampSteps_snoc m (q + 1) (u2 :: us2) V (cons_ne_nil_worm u2 us2) htl
      refine ⟨k + 1, Nat.succ_le_succ hk, ?_⟩
      have hidx2 : q + 1 + (k + 1) = (q + 1) + 1 + k := by omega
      rw [rampSteps, List.cons_append, hidx2, hU_tail]

private theorem prefix_ramp_snoc (p a : Nat) (U V : Worm) (hU : U ≠ [])
    (heq : ramp (p + 1) a ++ [a] = U ++ V) :
    ∃ u : Nat, u ≤ a ∧ U = ramp (p + 1) u ++ [u] := by
  by_cases hle : a ≤ p + 1
  · rw [ramp_of_le hle, List.nil_append] at heq
    cases U with
    | nil => exact absurd rfl hU
    | cons u0 us =>
      simp only [List.cons_append] at heq
      injection heq with hu0 htl
      subst hu0
      have hus : us = [] := (List.append_eq_nil_iff.mp htl.symm).1
      subst hus
      exact ⟨a, Nat.le_refl a, by rw [ramp_of_le hle]; rfl⟩
  · have hrew : ramp (p + 1) a ++ [a] = rampSteps (p + 1) (a - (p + 1)) ++ [p + 1 + (a - (p + 1))] := by
      unfold ramp
      have hm : a = p + 1 + (a - (p + 1)) := by omega
      conv => lhs; arg 2; arg 1; rw [hm]
    rw [hrew] at heq
    obtain ⟨k, hk, hUk⟩ := prefix_rampSteps_snoc (a - (p + 1)) p U V hU heq
    refine ⟨p + 1 + k, by omega, ?_⟩
    unfold ramp
    have hsub : p + 1 + k - (p + 1) = k := by omega
    rwa [hsub]

private theorem smoothFrom_prefix_decomp :
    (X_rem : Worm) → (p : Nat) → (P R : Worm) → P ≠ [] →
    smoothFrom p X_rem = P ++ R →
    ∃ P_nf : Worm, ∃ u u_orig : Nat, ∃ X_tail : Worm,
      X_rem = P_nf ++ (u_orig :: X_tail) ∧
      u ≤ u_orig ∧
      smoothFrom p (P_nf ++ [u]) = P
  | [], _, P, _, hP, heq => by
    simp only [smoothFrom_nil] at heq
    exact absurd (List.append_eq_nil_iff.mp heq.symm).1 hP
  | a :: xs, p, P, R, hP, heq => by
    have hcons : smoothFrom p (a :: xs) = (ramp (p + 1) a ++ [a]) ++ smoothFrom a xs := by
      simp [smoothFrom_cons, List.append_assoc]
    rw [hcons] at heq
    rcases list_append_split (ramp (p + 1) a ++ [a]) (smoothFrom a xs) P R heq with
      ⟨M, hchunk, _⟩ | ⟨K, hKne, rfl, hrem⟩
    · obtain ⟨u, hu_le, rfl⟩ := prefix_ramp_snoc p a P M hP hchunk
      exact ⟨[], u, a, xs, rfl, hu_le, by simp [smoothFrom_cons]⟩
    · obtain ⟨P_nf, u, u_orig, X_tail, hxs_eq, hu_le, hK_eq⟩ :=
        smoothFrom_prefix_decomp xs a K R hKne hrem
      refine ⟨a :: P_nf, u, u_orig, X_tail, by simp [hxs_eq], hu_le, ?_⟩
      simp only [List.cons_append, smoothFrom_cons]
      rw [← hK_eq]
      simp [List.append_assoc]

/-- Every raw prefix of a word in `SF` is in `SF`. -/
theorem InSF_prefix {P : Worm} (R : Worm) (h : InSF (P ++ R)) : InSF P := by
  by_cases hP : P = []
  · subst hP; exact ⟨[], isNF_nil, rfl⟩
  · obtain ⟨X, hX_nf, hX_sm⟩ := h
    obtain ⟨P_nf, u, u_orig, X_tail, rfl, hu_le, hP_sm⟩ :=
      smoothFrom_prefix_decomp X 0 P R hP hX_sm
    have hnf_pre : isNF (P_nf ++ [u_orig]) = true := by
      have hsplit : P_nf ++ (u_orig :: X_tail) = (P_nf ++ [u_orig]) ++ X_tail := by
        simp [List.append_assoc]
      rw [hsplit] at hX_nf
      exact isNF_prefix X_tail hX_nf
    exact ⟨P_nf ++ [u], isNF_snoc_le P_nf hu_le hnf_pre, hP_sm⟩

theorem InSF_stripped {W : Worm} (h : InSF W) : InSF (splitTrailingZeros W).1 := by
  have hspec := (splitTrailingZeros_spec W).1
  rw [hspec] at h
  exact InSF_prefix _ h

private theorem snoc_inj : (A B : Worm) → {x y : Nat} →
    A ++ [x] = B ++ [y] → A = B ∧ x = y
  | [], [], _, _, heq => by injection heq with hxy; exact ⟨rfl, hxy⟩
  | [], b :: bs, _, _, heq => by
    injection heq with _ htl
    cases bs <;> nomatch htl
  | a :: as, [], _, _, heq => by
    injection heq with _ htl
    cases as <;> nomatch htl
  | a :: as, b :: bs, _, _, heq => by
    simp only [List.cons_append] at heq
    injection heq with hab htl
    subst hab
    obtain ⟨hAB, hxy⟩ := snoc_inj as bs htl
    exact ⟨congrArg (a :: ·) hAB, hxy⟩

/-- Lowering the final digit of any word in `SF` stays in `SF`. -/
theorem InSF_snoc_le {W : Worm} {v u : Nat} (hle : v ≤ u) (h : InSF (W ++ [u])) :
    InSF (W ++ [v]) := by
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt_vu
  · exact h
  · obtain ⟨X, hX_nf, hX_sm⟩ := h
    have hX_ne : X ≠ [] := by
      intro hc; subst hc; exact append_singleton_ne_nil W u hX_sm.symm
    obtain ⟨P, hXeq, _⟩ := snoc_decomp X hX_ne
    have ha_eq : lastVal X = u := by
      have h1 := lastVal_smoothFrom 0 hX_ne
      rw [hX_sm, lastVal_append_nonempty W [u] (cons_ne_nil_worm u []), lastVal_singleton] at h1
      exact h1.symm
    rw [ha_eq] at hXeq
    subst hXeq
    let p := prevHeight P
    have hsm_split : smoothFrom 0 (P ++ [u]) = (smoothFrom 0 P ++ ramp (p + 1) u) ++ [u] := by
      rw [smoothFrom_append 0 P [u]]
      change smoothFrom 0 P ++ smoothFrom p [u] = _
      simp [smoothFrom_cons, List.append_assoc]
    rw [hsm_split] at hX_sm
    obtain ⟨hW_eq, _⟩ := snoc_inj (smoothFrom 0 P ++ ramp (p + 1) u) W hX_sm
    subst hW_eq
    by_cases hu_le : u ≤ p + 1
    · rw [ramp_of_le hu_le, List.append_nil]
      refine ⟨P ++ [v], isNF_snoc_le P hle hX_nf, ?_⟩
      rw [smoothFrom_append 0 P [v]]
      change smoothFrom 0 P ++ smoothFrom p [v] = _
      rw [smoothFrom_of_le (by omega : v ≤ p + 1)]
      rfl
    · let t := u - 1
      have hpt : p < t := by omega
      have htu : t < u := by omega
      have hvt : v ≤ t := by omega
      have hramp_u : ramp (p + 1) u = ramp (p + 1) t ++ [t] := ramp_snoc (by omega : p + 1 < u)
      refine ⟨P ++ [t, v], isNF_insert_ramp_snoc hX_nf hpt htu hvt, ?_⟩
      have hPt_eq : P ++ [t, v] = (P ++ [t]) ++ [v] := by simp [List.append_assoc]
      rw [hPt_eq, smoothFrom_append 0 (P ++ [t]) [v]]
      change smoothFrom 0 (P ++ [t]) ++ smoothFrom (prevHeight (P ++ [t])) [v] = _
      rw [prevHeight_snoc, smoothFrom_of_le (by omega : v ≤ t + 1) [],
          smoothFrom_append 0 P [t]]
      change (smoothFrom 0 P ++ smoothFrom p [t]) ++ [v] = _
      rw [hramp_u]
      simp [smoothFrom_cons, List.append_assoc]

theorem InSF_wormPred {Y : Worm} (hY : InSF Y) (hstrip : isStripped Y = true) :
    InSF (wormPred Y) := by
  obtain ⟨hne, hlast⟩ := isStripped_iff.mp hstrip
  obtain ⟨init, hYeq, hWPeq⟩ := snoc_decomp Y hne
  rw [hYeq] at hY
  rw [hWPeq]
  exact InSF_snoc_le (by omega) hY

/-! ## 2. Staircase Roots (`stair_inSF`) and Rank Lower Bound -/

theorem streamPrefix_stair_eq_rampSteps : (m q : Nat) →
    streamPrefix (fun idx => idx + 1) q m = rampSteps (q + 1) m
  | 0, _ => rfl
  | m + 1, q => by
    simp [streamPrefix, rampSteps, streamPrefix_stair_eq_rampSteps m (q + 1)]

theorem streamPrefix_stair_eq_smooth (m : Nat) :
    streamPrefix (fun idx => idx + 1) 0 (m + 1) = smoothFrom 0 [m + 1] := by
  rw [streamPrefix_stair_eq_rampSteps (m + 1) 0]
  have h1 : rampSteps 1 (m + 1) = rampSteps 1 m ++ [1 + m] := by
    rw [rampSteps_add 1 m 1]; rfl
  rw [h1]
  unfold smoothFrom ramp
  have hsub : m + 1 - 1 = m := by omega
  have hadd : 1 + m = m + 1 := by omega
  rw [hsub, hadd]
  rfl

/-- Every staircase restart word `stair r` belongs to `SF`. -/
theorem stair_inSF (r : Nat) : InSF (stair r) := by
  unfold stair
  obtain ⟨m, v, hv, htrunc⟩ := truncStream_eq_streamPrefix_snoc (fun idx => idx + 1) 0 (r - 1)
  simp only [Nat.zero_add] at hv
  have hfull : InSF (streamPrefix (fun idx => idx + 1) 0 m ++ [m + 1]) := by
    have hsnoc := streamPrefix_snoc (fun idx => idx + 1) 0 m
    simp only [Nat.zero_add] at hsnoc
    rw [← hsnoc, streamPrefix_stair_eq_smooth m]
    exact ⟨[m + 1], isNF_singleton (m + 1), rfl⟩
  rw [htrunc]
  exact InSF_snoc_le hv hfull

theorem streamPrefix_prefix_truncStream (f : Nat → Nat) :
    (k idx n : Nat) → wormSize (streamPrefix f idx k) ≤ n →
    ∃ R : Worm, truncStream f idx n = streamPrefix f idx k ++ R
  | 0, idx, n, _ => ⟨truncStream f idx n, rfl⟩
  | k + 1, idx, n, hsz => by
    simp only [streamPrefix, wormSize_cons] at hsz
    have hgt : ¬ (n ≤ f idx) := by omega
    obtain ⟨R, hR⟩ := streamPrefix_prefix_truncStream f k (idx + 1) (n - (f idx + 1)) (by omega)
    refine ⟨R, ?_⟩
    rw [truncStream, if_neg hgt, hR]
    rfl

theorem wormSize_streamPrefix_stair_le : (k : Nat) →
    wormSize (streamPrefix (fun idx => idx + 1) 0 k) + 1 ≤ (k + 1) * (k + 2)
  | 0 => by simp [streamPrefix]
  | k + 1 => by
    have ih := wormSize_streamPrefix_stair_le k
    have hsnoc := streamPrefix_snoc (fun idx => idx + 1) 0 k
    simp only [Nat.zero_add] at hsnoc
    rw [hsnoc, wormSize_append, wormSize_singleton]
    change _ ≤ (k + 2) * (k + 3)
    have hmul : (k + 2) * (k + 3) = (k + 1) * (k + 2) + 2 * (k + 2) := by
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    omega

/-- Staircase rank lower bound: whenever `(k + 1) * (k + 2) ≤ r`, the stripped part of `stair r`
    has ordinal rank at least `tau (k + 1)`. -/
theorem tau_le_o_stripped_stair {k r : Nat} (hr : (k + 1) * (k + 2) ≤ r) :
    tau (k + 1) ≤ o (splitTrailingZeros (stair r)).1 := by
  cases k with
  | zero =>
    have hr2 : 2 ≤ r := hr
    have hst_starts : ∃ tail : Worm, stair r = 1 :: tail := by
      unfold stair
      rw [truncStream]
      by_cases hle : r - 1 ≤ 1
      · have heq1 : r - 1 = 1 := by omega
        rw [if_pos hle, heq1]
        exact ⟨[], rfl⟩
      · rw [if_neg hle]
        exact ⟨_, rfl⟩
    obtain ⟨tail, hst⟩ := hst_starts
    have hnall : isAllZero (stair r) = false := by rw [hst]; rfl
    have hspec := splitTrailingZeros_spec (stair r)
    rcases hsp : splitTrailingZeros (stair r) with ⟨Y, z⟩
    rw [hsp] at hspec
    have hstrip : isStripped Y = true := by
      rcases hspec.2 with ⟨_, hall, _⟩ | ⟨hs, _⟩
      · rw [hnall] at hall; cases hall
      · exact hs
    have hpos : (0 : E0) < o Y := o_pos_of_ne_nil (isStripped_iff.mp hstrip).1
    have h1 : (1 : E0) ≤ o Y := by
      have := succ_le_of_lt hpos
      rwa [zero_add] at this
    exact h1
  | succ m =>
    have hsz := wormSize_streamPrefix_stair_le (m + 1)
    obtain ⟨R, hR⟩ := streamPrefix_prefix_truncStream (fun idx => idx + 1) (m + 1) 0 (r - 1) (by omega)
    have hstair_eq : stair r = smoothFrom 0 [m + 1] ++ R := by
      unfold stair
      rw [hR, streamPrefix_stair_eq_smooth m]
    have ho_ge : tau (m + 2) ≤ o (stair r) := by
      have h1 : o (smoothFrom 0 [m + 1]) ≤ o (stair r) := by
        rw [hstair_eq]; exact o_le_of_prefix _ R
      rwa [o_smoothFrom_zero, o_singleton (m + 1)] at h1
    have hspec := (splitTrailingZeros_spec (stair r)).1
    rcases hsp : splitTrailingZeros (stair r) with ⟨Y, z⟩
    rw [hsp] at hspec
    have ho_split : o (stair r) = o Y + ofNat z := by
      conv => lhs; rw [hspec]
      exact o_append_replicate_zero Y z
    rw [ho_split] at ho_ge
    have hlim : (tau (m + 2)).isLimit = true := by
      rw [tau_succ (m + 1)]
      exact isLimit_omegaPow_of_ne_zero (omegaPow_ne_zero (tau m))
    rcases lt_or_ge (o Y) (tau (m + 2)) with hbad | hok
    · exact absurd (add_ofNat_lt_of_isLimit hlim hbad z) (not_lt_iff_le.mpr ho_ge)
    · exact hok

/-! ## 3. Smoothed Beklemishev Expansions, Candidate Closure (`cand_inSF`), and Greedy Property -/

private theorem lastVal_mem : {W : Worm} → W ≠ [] → lastVal W ∈ W
  | [], hne => absurd rfl hne
  | [_], _ => .head []
  | x :: y :: ys, _ => .tail x (lastVal_mem (cons_ne_nil_worm y ys))

private theorem exists_last_lt_split {c : Nat} (hc : 1 ≤ c) :
    (W_init : Worm) →
    ∃ P S : Worm, W_init = P ++ S ∧ prevHeight P < c ∧ (∀ x ∈ S, c ≤ x)
  | [] => ⟨[], [], rfl, by simp; omega, fun _ hx => nomatch hx⟩
  | w :: ws => by
    obtain ⟨P, S, hws, hP, hS⟩ := exists_last_lt_split hc ws
    cases P with
    | nil =>
      simp only [List.nil_append] at hws
      rcases Nat.lt_or_ge w c with hlt | hge
      · exact ⟨[w], S, by simp [hws], by change w < c; exact hlt, hS⟩
      · refine ⟨[], w :: S, by simp [hws], by simp; omega, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hge
        · exact hS x hmem
    | cons p0 ps =>
      refine ⟨w :: p0 :: ps, S, by simp [hws], ?_, hS⟩
      exact hP

private theorem rScan_ge_const (c : Nat) : (idx best : Nat) → {S : Worm} →
    (∀ x ∈ S, c ≤ x) → rScan c idx best S = best
  | _, best, [], _ => rfl
  | idx, best, s :: ss, hS => by
    have hs : ¬ (s < c) := by have := hS s (.head ss); omega
    simp only [rScan, hs, ↓reduceIte]
    exact rScan_ge_const c (idx + 1) best (fun x hx => hS x (.tail s hx))

private theorem rScan_prefix_last_lt {c : Nat} (_hc : 1 ≤ c) {P : Worm}
    (hP : prevHeight P < c) : rScan c 1 0 P = P.length := by
  cases P with
  | nil => rfl
  | cons p0 ps =>
    obtain ⟨P0, hPeq, _⟩ := snoc_decomp (p0 :: ps) (cons_ne_nil_worm p0 ps)
    rw [prevHeight_of_ne_nil (cons_ne_nil_worm p0 ps)] at hP
    let b := lastVal (p0 :: ps)
    change b < c at hP
    change p0 :: ps = P0 ++ [b] at hPeq
    rw [hPeq, rScan_append c 1 0 P0 [b]]
    simp only [rScan, hP, ↓reduceIte, List.length_append, List.length_singleton]
    omega

private theorem r_and_B_of_last_lt_split {P S : Worm} {c : Nat}
    (hc : 1 ≤ c) (hP : prevHeight P < c) (hS : ∀ x ∈ S, c ≤ x) :
    wormPred (P ++ S ++ [c]) = P ++ S ++ [c - 1] ∧
    B (P ++ S ++ [c]) = S ++ [c - 1] := by
  have hwp : wormPred (P ++ S ++ [c]) = P ++ S ++ [c - 1] := by
    rw [wormPred_append_nonempty (P ++ S) [c] (cons_ne_nil_worm c []), wormPred_singleton]
  have hlast : lastVal (P ++ S ++ [c]) = c := by
    rw [lastVal_append_nonempty (P ++ S) [c] (cons_ne_nil_worm c []), lastVal_singleton]
  have hr : r (P ++ S ++ [c]) = P.length := by
    unfold r
    rw [hlast, rScan_append _ 1 0 (P ++ S) [c], rScan_append _ 1 0 P S,
        rScan_prefix_last_lt hc hP, rScan_ge_const c _ _ hS]
    simp [rScan]
  refine ⟨hwp, ?_⟩
  unfold B
  rw [hwp, hr]
  have hassoc : P ++ S ++ [c - 1] = P ++ (S ++ [c - 1]) := by simp [List.append_assoc]
  rw [hassoc]
  simp

private theorem mem_rampSteps_ge (x : Nat) : (start m : Nat) → x ∈ rampSteps start m → start ≤ x
  | _, 0, hx => nomatch hx
  | start, m + 1, hx => by
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ start) (mem_rampSteps_ge x (start + 1) m hmem)

private theorem mem_smoothFrom_ge_of_ge {c : Nat} : (p : Nat) → (c ≤ p + 1) →
    {S : Worm} → (∀ x ∈ S, c ≤ x) → ∀ y ∈ smoothFrom p S, c ≤ y
  | _, _, [], _, _, hy => nomatch hy
  | p, hp, s :: ss, hS, y, hy => by
    have hs : c ≤ s := hS s (.head ss)
    rw [smoothFrom_cons] at hy
    rcases List.mem_append.mp hy with hramp | hcons
    · unfold ramp at hramp
      exact Nat.le_trans hp (mem_rampSteps_ge y (p + 1) (s - (p + 1)) hramp)
    · rcases List.mem_cons.mp hcons with rfl | hrest
      · exact hs
      · exact mem_smoothFrom_ge_of_ge s (by omega) (fun x hx => hS x (.tail s hx)) y hrest

private theorem smoothFrom_repeat_const (v : Nat) : (k : Nat) →
    smoothFrom v (repeatWorm [v] k) = repeatWorm [v] k
  | 0 => rfl
  | k + 1 => by
    change smoothFrom v (v :: repeatWorm [v] k) = v :: repeatWorm [v] k
    rw [smoothFrom_of_le (by omega), smoothFrom_repeat_const v k]

private theorem smoothFrom_repeat_block {L : Worm} (hL : L ≠ []) (v : Nat)
    (hlast : lastVal L = v) : (k : Nat) →
    smoothFrom v (repeatWorm L k) = repeatWorm (smoothFrom v L) k
  | 0 => rfl
  | k + 1 => by
    change smoothFrom v (L ++ repeatWorm L k) = smoothFrom v L ++ repeatWorm (smoothFrom v L) k
    rw [smoothFrom_append_nonempty v (repeatWorm L k) hL, hlast,
        smoothFrom_repeat_block hL v hlast k]

/-- For every stripped worm `X` and `k : Nat`, the `k`-th Beklemishev expansion of
    `smoothFrom 0 X` equals `smoothFrom 0 (expWorm X k')` for some `k' ∈ {k, k + 1}`. -/
theorem expWorm_smoothFrom_exists {X : Worm} (hstrip : isStripped X = true) (k : Nat) :
    ∃ k' : Nat, expWorm (smoothFrom 0 X) k = smoothFrom 0 (expWorm X k') := by
  obtain ⟨hXne, hc1⟩ := isStripped_iff.mp hstrip
  let c := lastVal X
  change 1 ≤ c at hc1
  obtain ⟨X_init, hX_snoc, _⟩ := snoc_decomp X hXne
  change X = X_init ++ [c] at hX_snoc
  obtain ⟨P_X, S_X, hinit_eq, hb_lt, hS_ge⟩ := exists_last_lt_split hc1 X_init
  have hX_eq : X = P_X ++ S_X ++ [c] := by rw [hX_snoc, hinit_eq]
  obtain ⟨hwp_X, hB_X⟩ := r_and_B_of_last_lt_split hc1 hb_lt hS_ge
  rw [← hX_eq] at hwp_X hB_X
  let b := prevHeight P_X
  change b < c at hb_lt
  cases S_X with
  | nil =>
    have hX_eq0 : X = P_X ++ [c] := by simpa using hX_eq
    have hwp_X0 : wormPred X = P_X ++ [c - 1] := by simpa using hwp_X
    have hB_X0 : B X = [c - 1] := by simpa using hB_X
    rcases (by omega : b = c - 1 ∨ b < c - 1) with hb_eq | hb_strict
    · refine ⟨k, ?_⟩
      have hY_eq : smoothFrom 0 X = smoothFrom 0 P_X ++ [] ++ [c] := by
        rw [hX_eq0, smoothFrom_append 0 P_X [c]]
        change smoothFrom 0 P_X ++ smoothFrom b [c] = _
        rw [smoothFrom_of_le (by omega : c ≤ b + 1)]
        simp
      have hp_PY : prevHeight (smoothFrom 0 P_X) < c := by
        rw [prevHeight_smoothFrom_zero]
        exact hb_lt
      obtain ⟨hwp_Y, hB_Y⟩ :=
        r_and_B_of_last_lt_split (P := smoothFrom 0 P_X) (S := []) hc1 hp_PY (fun _ hx => nomatch hx)
      rw [← hY_eq] at hwp_Y hB_Y
      have hwp_Y0 : wormPred (smoothFrom 0 X) = smoothFrom 0 P_X ++ [c - 1] := by simpa using hwp_Y
      have hB_Y0 : B (smoothFrom 0 X) = [c - 1] := by simpa using hB_Y
      unfold expWorm
      rw [hwp_Y0, hB_Y0, hwp_X0, hB_X0]
      have hexp_assoc : (P_X ++ [c - 1]) ++ repeatWorm [c - 1] k =
                        P_X ++ ([c - 1] ++ repeatWorm [c - 1] k) := by simp [List.append_assoc]
      rw [hexp_assoc, smoothFrom_append 0 P_X ([c - 1] ++ repeatWorm [c - 1] k)]
      change _ = smoothFrom 0 P_X ++ smoothFrom b ((c - 1) :: repeatWorm [c - 1] k)
      rw [smoothFrom_of_le (by omega : c - 1 ≤ b + 1), smoothFrom_repeat_const (c - 1) k]
      simp [List.append_assoc]
    · refine ⟨k + 1, ?_⟩
      let P_Y := smoothFrom 0 (P_X ++ [c - 1])
      have hY_eq : smoothFrom 0 X = P_Y ++ [] ++ [c] := by
        dsimp only [P_Y]
        rw [hX_eq0, smoothFrom_append 0 P_X [c], smoothFrom_append 0 P_X [c - 1]]
        change smoothFrom 0 P_X ++ smoothFrom b [c] =
               (smoothFrom 0 P_X ++ smoothFrom b [c - 1]) ++ [] ++ [c]
        simp only [smoothFrom_cons, List.append_nil]
        rw [ramp_snoc (by omega : b + 1 < c)]
        simp [List.append_assoc]
      have hp_PY : prevHeight P_Y < c := by
        dsimp only [P_Y]
        rw [prevHeight_smoothFrom_zero, prevHeight_snoc]
        omega
      obtain ⟨hwp_Y, hB_Y⟩ :=
        r_and_B_of_last_lt_split (P := P_Y) (S := []) hc1 hp_PY (fun _ hx => nomatch hx)
      rw [← hY_eq] at hwp_Y hB_Y
      have hwp_Y0 : wormPred (smoothFrom 0 X) = P_Y ++ [c - 1] := by simpa using hwp_Y
      have hB_Y0 : B (smoothFrom 0 X) = [c - 1] := by simpa using hB_Y
      unfold expWorm
      rw [hwp_Y0, hB_Y0, hwp_X0, hB_X0]
      change (P_Y ++ [c - 1]) ++ repeatWorm [c - 1] k =
             smoothFrom 0 ((P_X ++ [c - 1]) ++ ([c - 1] ++ repeatWorm [c - 1] k))
      rw [smoothFrom_append_nonempty 0 ([c - 1] ++ repeatWorm [c - 1] k)
            (append_singleton_ne_nil P_X (c - 1))]
      rw [lastVal_append_nonempty P_X [c - 1] (cons_ne_nil_worm (c - 1) []), lastVal_singleton]
      change (P_Y ++ [c - 1]) ++ repeatWorm [c - 1] k =
             P_Y ++ smoothFrom (c - 1) ((c - 1) :: repeatWorm [c - 1] k)
      rw [smoothFrom_of_le (Nat.le_succ (c - 1)), smoothFrom_repeat_const (c - 1) k]
      simp [List.append_assoc]
  | cons s0 S_rest =>
    refine ⟨k, ?_⟩
    have hs0_ge : c ≤ s0 := hS_ge s0 (.head S_rest)
    let P_Y := smoothFrom 0 P_X ++ ramp (b + 1) c
    let S_Y := smoothFrom (c - 1) (s0 :: S_rest)
    have hfirst_split : smoothFrom b (s0 :: S_rest) = ramp (b + 1) c ++ S_Y := by
      dsimp only [S_Y]
      rw [smoothFrom_cons, smoothFrom_cons]
      have hc_eq : c - 1 + 1 = c := by omega
      rw [hc_eq, ramp_split (lo := b + 1) (mid := c) (hi := s0) (by omega) hs0_ge,
          List.append_assoc]
    have hlast_SX : c ≤ lastVal (s0 :: S_rest) :=
      hS_ge _ (lastVal_mem (cons_ne_nil_worm s0 S_rest))
    have hne_PS : P_X ++ (s0 :: S_rest) ≠ [] :=
      fun hc => cons_ne_nil_worm s0 S_rest (List.append_eq_nil_iff.mp hc).2
    have hlast_PS : lastVal (P_X ++ (s0 :: S_rest)) = lastVal (s0 :: S_rest) :=
      lastVal_append_nonempty P_X (s0 :: S_rest) (cons_ne_nil_worm s0 S_rest)
    have hY_eq : smoothFrom 0 X = P_Y ++ S_Y ++ [c] := by
      rw [hX_eq, smoothFrom_append_nonempty 0 [c] hne_PS, hlast_PS,
          smoothFrom_of_le (by omega : c ≤ lastVal (s0 :: S_rest) + 1) [],
          smoothFrom_append 0 P_X (s0 :: S_rest)]
      change (smoothFrom 0 P_X ++ smoothFrom b (s0 :: S_rest)) ++ [c] = P_Y ++ S_Y ++ [c]
      rw [hfirst_split]
      dsimp only [P_Y]
      simp [List.append_assoc]
    have hp_PY : prevHeight P_Y < c := by
      dsimp only [P_Y]
      rcases (by omega : b = c - 1 ∨ b < c - 1) with hb_eq | hb_strict
      · rw [ramp_of_le (by omega : c ≤ b + 1), List.append_nil, prevHeight_smoothFrom_zero]
        exact hb_lt
      · rw [ramp_snoc (by omega : b + 1 < c), ← List.append_assoc, prevHeight_snoc]
        omega
    have hSY_ge : ∀ y ∈ S_Y, c ≤ y :=
      mem_smoothFrom_ge_of_ge (c - 1) (by omega) hS_ge
    obtain ⟨hwp_Y, hB_Y⟩ := r_and_B_of_last_lt_split hc1 hp_PY hSY_ge
    rw [← hY_eq] at hwp_Y hB_Y
    have hBY_sm : B (smoothFrom 0 X) = smoothFrom (c - 1) (B X) := by
      rw [hB_Y, hB_X, smoothFrom_append_nonempty (c - 1) [c - 1] (cons_ne_nil_worm s0 S_rest),
          smoothFrom_of_le (by omega : c - 1 ≤ lastVal (s0 :: S_rest) + 1) []]
      rfl
    have hBX_ne : B X ≠ [] := by rw [hB_X]; exact append_singleton_ne_nil _ (c - 1)
    have hBX_last : lastVal (B X) = c - 1 := by
      rw [hB_X, lastVal_append_nonempty _ [c - 1] (cons_ne_nil_worm (c - 1) []), lastVal_singleton]
    have hwp_sm : smoothFrom 0 (wormPred X) = wormPred (smoothFrom 0 X) := by
      rw [hwp_X, hwp_Y, smoothFrom_append_nonempty 0 [c - 1] hne_PS, hlast_PS,
          smoothFrom_of_le (by omega : c - 1 ≤ lastVal (s0 :: S_rest) + 1) [],
          smoothFrom_append 0 P_X (s0 :: S_rest)]
      change (smoothFrom 0 P_X ++ smoothFrom b (s0 :: S_rest)) ++ [c - 1] = P_Y ++ S_Y ++ [c - 1]
      rw [hfirst_split]
      dsimp only [P_Y]
      simp [List.append_assoc]
    have hwpX_ne : wormPred X ≠ [] := by rw [hwp_X]; exact append_singleton_ne_nil _ (c - 1)
    have hwpX_last : lastVal (wormPred X) = c - 1 := by
      rw [hwp_X, lastVal_append_nonempty _ [c - 1] (cons_ne_nil_worm (c - 1) []), lastVal_singleton]
    unfold expWorm
    rw [smoothFrom_append_nonempty 0 (repeatWorm (B X) k) hwpX_ne,
        hwp_sm, hwpX_last, smoothFrom_repeat_block hBX_ne (c - 1) hBX_last k, ← hBY_sm]

theorem isStripped_of_smoothFrom_isStripped {X : Worm}
    (hstrip : isStripped (smoothFrom 0 X) = true) : isStripped X = true := by
  obtain ⟨hne_sm, hlast_sm⟩ := isStripped_iff.mp hstrip
  have hXne : X ≠ [] := by intro hc; subst hc; exact hne_sm rfl
  rw [lastVal_smoothFrom 0 hXne] at hlast_sm
  exact isStripped_iff.mpr ⟨hXne, hlast_sm⟩

/-- Beklemishev expansions preserve `InSF` on stripped worms. -/
theorem expWorm_inSF {Y : Worm} (hY : InSF Y) (hstrip : isStripped Y = true) (k : Nat) :
    InSF (expWorm Y k) := by
  obtain ⟨X, hX_nf, rfl⟩ := hY
  have hX_strip : isStripped X = true := isStripped_of_smoothFrom_isStripped hstrip
  obtain ⟨k', heq⟩ := expWorm_smoothFrom_exists hX_strip k
  exact ⟨expWorm X k', isNF_expWorm hX_nf hX_strip k', heq.symm⟩

/-- Candidate closure on stripped worms in `SF`: `InSF Y → isStripped Y = true → InSF (cand Y n)`. -/
theorem cand_inSF_stripped {Y : Worm} (hY : InSF Y) (hstrip : isStripped Y = true) (n : Nat) :
    InSF (cand Y n) := by
  have hYne : Y ≠ [] := (isStripped_iff.mp hstrip).1
  have hBne : B Y ≠ [] := B_ne_nil hYne
  have hBlen : 1 ≤ (B Y).length := by
    cases h : B Y with | nil => exact absurd h hBne | cons _ _ => simp
  obtain ⟨m, v, hv, htrunc⟩ := truncStream_eq_streamPrefix_snoc (periodic (B Y)) 0 n
  simp only [Nat.zero_add] at hv
  have hlen_bound : 0 + (m + 1) ≤ (repeatWorm (B Y) (m + 1)).length := by
    rw [repeatWorm_length]
    have := Nat.mul_le_mul_left (m + 1) hBlen
    omega
  have hpref_eq := streamPrefix_eq_take_repeatWorm hBne (m + 1) 0 hlen_bound
  simp only [List.drop_zero] at hpref_eq
  have hexp_sf : InSF (expWorm Y (m + 1)) := expWorm_inSF hY hstrip (m + 1)
  have hexp_split : expWorm Y (m + 1) =
      (wormPred Y ++ streamPrefix (periodic (B Y)) 0 (m + 1)) ++
      (repeatWorm (B Y) (m + 1)).drop (m + 1) := by
    unfold expWorm
    rw [hpref_eq, List.append_assoc, List.take_append_drop]
  rw [hexp_split] at hexp_sf
  have hpref_sf : InSF (wormPred Y ++ streamPrefix (periodic (B Y)) 0 (m + 1)) :=
    InSF_prefix _ hexp_sf
  rw [streamPrefix_snoc, Nat.zero_add, ← List.append_assoc] at hpref_sf
  unfold cand
  rw [htrunc, ← List.append_assoc]
  exact InSF_snoc_le hv hpref_sf

/-- Candidate closure from any `W ∈ SF` after stripping trailing zeros. -/
theorem cand_inSF {W : Worm} (hW : InSF W)
    (hstrip : isStripped (splitTrailingZeros W).1 = true) (n : Nat) :
    InSF (cand (splitTrailingZeros W).1 n) :=
  cand_inSF_stripped (InSF_stripped hW) hstrip n

/-- `SF` analogue of Lemma 6.11: every `InSF` continuation `wormPred Y ++ Z` of a stripped
    `Y ∈ SF` satisfies `Z ≤_{lex} B(Y)^∞`. -/
theorem le_lex_periodic_of_inSF {Y Z : Worm}
    (hY : InSF Y) (hY_strip : isStripped Y = true)
    (hYZ : InSF (wormPred Y ++ Z)) :
    ∀ i < Z.length,
      (∀ j < i, Z.getD j 0 = periodic (B Y) j) →
      Z.getD i 0 ≤ periodic (B Y) i := by
  intro i hi hmatch
  suffices hnot_gt : ¬ (periodic (B Y) i < Z.getD i 0) by omega
  intro hgt
  obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY_strip
  have hBne : B Y ≠ [] := B_ne_nil hne
  have hBlen : 1 ≤ (B Y).length := by
    cases h : B Y with | nil => exact absurd h hBne | cons _ _ => simp
  let V := wormPred Y ++ Z.take (i + 1)
  have hV_sf : InSF V := by
    have hsplit : wormPred Y ++ Z = V ++ Z.drop (i + 1) := by
      unfold V; rw [List.append_assoc, List.take_append_drop]
    rw [hsplit] at hYZ
    exact InSF_prefix _ hYZ
  have hVY_lex : wormLtLex V Y = true := by
    obtain ⟨init, hYeq, hWPeq⟩ := snoc_decomp Y hne
    let c := lastVal Y
    have hc : lastVal Y = c := rfl
    rw [hc] at hYeq hWPeq hlast
    apply wormLtLex_decomp.mpr
    refine .inr ⟨init, Z.take (i + 1), [], c - 1, c, by omega, ?_, ?_⟩
    · unfold V; rw [hWPeq]
    · rw [hYeq, List.append_nil]
  have hoV_lt : o V < o Y := (wormLtLex_inSF_iff_o_lt hV_sf hY).mp hVY_lex
  obtain ⟨k0, hk0⟩ := exists_expWorm_gt hY_strip hoV_lt
  let k := Nat.max k0 (i + 1)
  have hoV_lt_k : o V < o (expWorm Y k) :=
    lt_of_lt_of_le hk0 (o_expWorm_mono hne (Nat.le_max_left k0 (i + 1)))
  let R := repeatWorm (B Y) k
  have hR_len : i + 1 ≤ R.length := by
    unfold R; rw [repeatWorm_length]
    have h1 : i + 1 ≤ k := Nat.le_max_right k0 (i + 1)
    have h2 : k * 1 ≤ k * (B Y).length := Nat.mul_le_mul_left k hBlen
    omega
  have htake_eq : R.take i = Z.take i := by
    apply take_eq_of_getD_eq i R Z (by omega) (by omega)
    intro j hj
    have hjl : j < (repeatWorm (B Y) k).length := by dsimp only [R] at hR_len; omega
    rw [← periodic_matches_repeatWorm (B Y) hBne k j hjl, hmatch j hj]
  let Rd := R.drop (i + 1)
  have hR_split : R = Z.take i ++ [periodic (B Y) i] ++ Rd := by
    have h1 : R = R.take (i + 1) ++ Rd := (List.take_append_drop (i + 1) R).symm
    have h2 : R.take (i + 1) = R.take i ++ [R.getD i 0] := take_succ_eq_snoc R (by omega)
    have hil : i < (repeatWorm (B Y) k).length := by dsimp only [R] at hR_len; omega
    rw [h2, htake_eq, ← periodic_matches_repeatWorm (B Y) hBne k i hil] at h1
    exact h1
  have hV_split : V = wormPred Y ++ Z.take i ++ [Z.getD i 0] ++ [] := by
    unfold V
    rw [take_succ_eq_snoc Z hi, ← List.append_assoc, List.append_nil]
  have hexp_lex : wormLtLex (expWorm Y k) V = true := by
    apply wormLtLex_decomp.mpr
    refine .inr ⟨wormPred Y ++ Z.take i, Rd, [], periodic (B Y) i, Z.getD i 0, hgt, ?_, hV_split⟩
    unfold expWorm
    change wormPred Y ++ R = _
    rw [hR_split]; simp [List.append_assoc]
  have hexp_sf : InSF (expWorm Y k) := expWorm_inSF hY hY_strip k
  have hexp_lt_V : o (expWorm Y k) < o V := (wormLtLex_inSF_iff_o_lt hexp_sf hV_sf).mp hexp_lex
  exact absurd (lt_trans hoV_lt_k hexp_lt_V) (lt_irrefl _)

/-- **Smoothed Greedy Theorem (`cand_smooth_greedy`)**:
    For every stripped worm `Y ∈ SF`, `cand Y n` attains the maximum ordinal `< o Y` among all
    ordinals `β` satisfying `smoothNorm β ≤ wormSize Y + n`. -/
theorem cand_smooth_greedy {Y : Worm} (hY : InSF Y) (hY_strip : isStripped Y = true)
    (n : Nat) {β : E0} (hβ_lt : β < o Y) (hβ_norm : smoothNorm β ≤ wormSize Y + n) :
    β ≤ o (cand Y n) := by
  let W_β := smoothFrom 0 (canonWorm β)
  have hW_sf : InSF W_β := ⟨canonWorm β, isNF_canonWorm β, rfl⟩
  have hW_o : o W_β = β := by
    dsimp only [W_β]
    rw [o_smoothFrom_zero, o_canonWorm]
  have hW_size : wormSize W_β ≤ wormSize Y + n := hβ_norm
  have hC_sf : InSF (cand Y n) := cand_inSF_stripped hY hY_strip n
  rw [← hW_o, ← wormLeLex_inSF_iff_o_le hW_sf hC_sf]
  have hWY_lex : wormLtLex W_β Y = true :=
    (wormLtLex_inSF_iff_o_lt hW_sf hY).mpr (by rwa [hW_o])
  obtain ⟨hne, hlast⟩ := isStripped_iff.mp hY_strip
  obtain ⟨init, hYeq, hWPeq⟩ := snoc_decomp Y hne
  let c := lastVal Y
  have hc : lastVal Y = c := rfl
  rw [hc] at hYeq hWPeq hlast
  rw [hYeq] at hWY_lex
  rcases wormLtLex_snoc_split init W_β hlast hWY_lex with hlt_wp | ⟨Z, hWZ⟩
  · rw [← hWPeq] at hlt_wp
    unfold wormLeLex
    rw [Bool.or_eq_true]; right
    exact wormLtLex_extend_right hlt_wp (truncStream (periodic (B Y)) 0 n)
  · rw [← hWPeq] at hWZ
    have hZ_size : wormSize Z ≤ n + 1 := by
      rw [hWZ, wormSize_append] at hW_size
      have hwp_sz := wormSize_wormPred hY_strip
      omega
    have hWZ_sf : InSF (wormPred Y ++ Z) := by rwa [← hWZ]
    have hZ_per := le_lex_periodic_of_inSF hY hY_strip hWZ_sf
    have hZ_le := truncStream_greedy (periodic (B Y)) Z 0 n hZ_size (by
      intro i hi hmatch
      simpa using hZ_per i hi (by simpa using hmatch))
    unfold cand
    rwa [hWZ, wormLeLex_append_left]

end BeeperPA.Stair26

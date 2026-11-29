import BeeperPA.Machine28_27.Base

/-!
# Shared Positive-Phase Physical Simulation Lemmas (`M28` and `M27`)

Proves Phases 1–5 for any `M : Spec.Machine` with `PosCompatible M` (instantiated for both
`M28` and `M27`), guaranteeing at every step `q < 27` and `¬ (q = 16 ∧ read = false)`:
- Phase 1 (`uloop`): flipped-coupon collector (`U ↦ O`, `6` steps per `U`).
- Phase 2 (`head_first`, `head_rest`, `head_setup`): dense comparison setup (`X^{c-1} ↦ G^{c-1}`).
- Phase 3 (`match_one`, `match_many`, `match_end`, `fail_setup`): 28/27-state dense comparator
  with the three-arm high scan (`20/25`, old `Q33/Q39`) and folded `Q6` calls (`24/9`, `4/13`).
- Phase 4 (`copy_fwd`, `copy_back_paid`, `copy_back_exhausted`): forward mark locator and
  paid/exhausted backward copy walks.
- Phase 5 (`settle_done`, `settle_slide_U`, `settle_slide_X`, `settle_loop`): mark-sliding
  settlement with real `U` padding (`countX P + 1` zeros).
-/

set_option autoImplicit false

namespace BeeperPA.Machine28_27

open BeeperPA

private theorem KR_nilR (q : Nat) (b : Int) (lr : List Bool) :
    KR q b lr [] = KR q b lr [false] :=
  (KR_padR q b lr []).symm

private theorem KR_guard1 (q : Nat) (b : Int) (r : List Bool) :
    KR q b [true] r = KR q b [true, false] r :=
  (KR_padL q b [true] r).symm

private theorem KR_guard2 (q : Nat) (b : Int) (r : List Bool) :
    KR q b [true] r = KR q b [true, false, false] r := by
  rw [KR_guard1, ← KR_padL q b [true, false] r]; rfl

theorem replicate_add_eq {α : Type} : (a b : Nat) → (x : α) →
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x
  | 0, _, _     => by simp
  | a + 1, b, x => by
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [List.replicate_succ, List.cons_append, replicate_add_eq a b x, this, List.replicate_succ]

/-! ## 1. Phase 1: Flipped-Coupon Collector (`uloop_one`, `uloop`) -/

theorem uloop_one {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (b : Int) (lr r : List Bool) {P : Spec.Config → Prop}
    (hk : EvPos M N (KR 14 (b + 2) (false :: true :: lr) (false :: r)) P) :
    EvPos M (N + 6) (KR 14 b lr (false :: true :: true :: r)) P := by
  have hRun : EvPos M _ (KR 14 b lr (false :: true :: true :: r)) P :=
    eRR hM rfl <|
    eRR hM rfl <|
    eRL hM rfl <|
    eLL hM rfl <|
    eLR hM rfl <|
    eRR hM rfl <|
      (by
        have hb : b + 1 + 1 - 1 + 1 = b + 2 := by omega
        rw [hb]; exact hk)
  exact ev_mono (by omega) hRun

theorem uloop {M : Spec.Machine} (hM : PosCompatible M) {N : Nat} {P : Spec.Config → Prop} :
    (z k : Nat) → (b : Int) → (lr0 r : List Bool) →
    EvPos M N (KR 14 (b + 2 * ↑z) (false :: rc (List.replicate (k + z) .pO) ++ lr0) (false :: r)) P →
    EvPos M (N + 6 * z) (KR 14 b (false :: rc (List.replicate k .pO) ++ lr0)
      (false :: cells (List.replicate z .pU) ++ r)) P
  | 0, _, _, _, _, hk => by simpa using hk
  | z + 1, k, b, lr0, r, hk => by
    simp only [List.replicate_succ, cells_cons, List.cons_append, fb, sb]
    have hinner := uloop hM z (k + 1) (b + 2) lr0 r (by
      have hb : (b + 2) + 2 * ↑z = b + 2 * ↑(z + 1) := by omega
      have hkz : (k + 1) + z = k + (z + 1) := by omega
      rw [hb, hkz]
      exact hk)
    have hstep := uloop_one hM b (false :: rc (List.replicate k .pO) ++ lr0)
      (cells (List.replicate z .pU) ++ r) (by
        have hrc : false :: true :: (false :: rc (List.replicate k .pO) ++ lr0) =
            false :: rc (List.replicate (k + 1) .pO) ++ lr0 := by
          rw [rc_replicate_snoc]; rfl
        rw [hrc]
        exact hinner)
    exact ev_mono (by omega) hstep

/-! ## 2. Phase 2: Dense Head Setup (`head_first`, `head_rest`, `head_setup`) -/

theorem head_first {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (b : Int) (lr0 r : List Bool) {P : Spec.Config → Prop}
    (hk : EvPos M N (KR 16 (b + 3) ([true, true, false, false] ++ lr0) r) P) :
    EvPos M (N + 3) (KR 14 b (false :: lr0) (false :: true :: false :: r)) P := by
  have hRun : EvPos M _ (KR 14 b (false :: lr0) (false :: true :: false :: r)) P :=
    eRR hM rfl <|
    eRR hM rfl <|
    eRR hM rfl <|
      (by
        have hb : b + 1 + 1 + 1 = b + 3 := by omega
        rw [hb]; exact hk)
  exact ev_mono (by omega) hRun

theorem head_rest {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (n : Nat) (b : Int) (lr : List Bool) (R : List Pr)
    {P : Spec.Config → Prop}
    (hk : EvPos M N (KR 18 (b + 2 * ↑n + 2) (rc (List.replicate n .pG ++ [.pU]) ++ lr) (cells R)) P) :
    EvPos M (N + 2 * n + 4) (KR 16 b lr (cells (List.replicate n .pX ++ .pU :: R))) P := by
  rw [cells_append]
  have hTail :
      EvPos M (N + 4) (KR 16 (b + 2 * ↑(List.replicate n Pr.pX).length)
        (rc ((List.replicate n Pr.pX).map (fun _ => Pr.pG)) ++ lr) (cells (.pU :: R))) P := by
    simp only [List.length_replicate, List.map_replicate, cells_cons, fb, sb]
    have h4 : EvPos M _ (KR 16 (b + 2 * ↑n) (rc (List.replicate n .pG) ++ lr) (true :: true :: cells R)) P :=
      eRR hM rfl <|
      eRL hM rfl <|
      eLR hM rfl <|
      eRR hM rfl <|
        (by
          have hb : b + 2 * ↑n + 1 + 1 = b + 2 * ↑n + 2 := by omega
          have hrc : true :: true :: (rc (List.replicate n .pG) ++ lr) =
              rc (List.replicate n .pG ++ [.pU]) ++ lr := by
            rw [rc_snoc]; rfl
          rw [hb, hrc]
          exact hk)
    exact ev_mono (by omega) h4
  have hRun := scanR hM 16 (fun _ => 17) (fun _ => .pG) (· = .pX)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate n .pX) (fun _ hp => List.eq_of_mem_replicate hp)
    b lr (cells (.pU :: R)) hTail
  exact ev_mono (by simp; omega) hRun

theorem head_setup {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (n : Nat) (b : Int) (lr0 : List Bool) (R : List Pr)
    {P : Spec.Config → Prop}
    (hk : EvPos M N (KR 18 (b + 2 * ↑n + 5)
      (rc ([.pG, .pU] ++ List.replicate n .pG ++ [.pU]) ++ lr0) (cells R)) P) :
    EvPos M (N + 2 * n + 7)
      (KR 14 b (false :: lr0) (false :: cells (List.replicate (n + 1) .pX ++ .pU :: R))) P := by
  simp only [List.replicate_succ, List.cons_append, cells_cons, fb, sb]
  have hRun :=
    head_first hM b lr0 (cells (List.replicate n .pX ++ .pU :: R)) <|
    head_rest hM n (b + 3) ([true, true, false, false] ++ lr0) R <|
      (by
        have hb : (b + 3) + 2 * ↑n + 2 = b + 2 * ↑n + 5 := by omega
        have hrc : rc (List.replicate n .pG ++ [.pU]) ++ ([true, true, false, false] ++ lr0) =
            rc ([.pG, .pU] ++ List.replicate n .pG ++ [.pU]) ++ lr0 := by
          have h1 : ([true, true, false, false] : List Bool) = rc [.pG, .pU] := rfl
          rw [h1, ← List.append_assoc, ← rc_append, List.append_assoc]
        rw [hb, hrc]
        exact hk)
  exact ev_mono (by omega) hRun

/-! ## 3. Phase 3: Dense Comparator (`match_one`, `match_many`, `match_end`, `fail_setup`) -/

theorem match_one {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (Pp : List Pr) (a m bb : Nat) (R : List Pr)
    (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hk : EvPos M N (KR 18 b
      (rc (Pp ++ List.replicate a .pG ++ List.replicate (m + 1) .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate (bb + 1) .pG ++ R))) P) :
    EvPos M (N + (4 * bb + 4 * m + 10)) (KR 18 b
      (rc (Pp ++ List.replicate (a + 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate bb .pG ++ .pX :: R))) P := by
  rw [cells_append, cells_replicate_pG, cells_cons]
  dsimp only [fb, sb]
  let lrInit := rc (Pp ++ List.replicate (a + 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0
  let rAfter := cells (List.replicate (bb + 1) .pG ++ R)
  let lrZone := rc (Pp ++ List.replicate a .pG) ++ lr0
  have hs1 : EvPos M (N + 2)
      (KR 23 ((b - 2 - 2 * ↑m) + 2 * ↑(List.replicate m Pr.pX).length)
        (rc (List.replicate m Pr.pX) ++ (false :: true :: lrZone)) (true :: true :: rAfter)) P := by
    simp only [List.length_replicate]
    have h : EvPos M _ (KR 23 (b - 2 - 2 * ↑m + 2 * ↑m)
        (rc (List.replicate m Pr.pX) ++ (false :: true :: lrZone)) (true :: true :: rAfter)) P :=
      eRR hM rfl <|
      eRR hM rfl <|
        (by
          have hb2 : (b - 2 - 2 * ↑m + 2 * ↑m) + 1 + 1 = b := by omega
          have hlr_end :
              true :: true :: (rc (List.replicate m .pX) ++ (false :: true :: lrZone)) =
              rc (Pp ++ List.replicate a .pG ++ List.replicate (m + 1) .pX ++ [.pU]) ++ lr0 := by
            dsimp only [lrZone]
            simp [rc_append, rc_cons, List.replicate_succ, fb, sb, List.append_assoc]
          rw [hb2, hlr_end]
          exact hk)
    exact ev_mono (by omega) h
  have hs2 := skipR hM 23 (fun _ => 22) (· = .pX)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate m .pX) (fun _ hp => List.eq_of_mem_replicate hp)
    (b - 2 - 2 * ↑m) (false :: true :: lrZone) (true :: true :: rAfter) hs1
  have hs3 : EvPos M (N + 2 + 2 * m + 3)
      (KL 20 ((b - 1 - 1) - 2 * ↑(List.replicate m Pr.pX).length)
        (false :: false :: lrZone) (cells (List.replicate m .pX) ++ (true :: true :: rAfter))) P := by
    simp only [List.length_replicate] at hs2 ⊢
    have h : EvPos M _ (KL 20 (b - 1 - 1 - 2 * ↑m) (false :: false :: lrZone)
        (cells (List.replicate m .pX) ++ (true :: true :: rAfter))) P :=
      eLL hM rfl <|
      eLR hM rfl <|
      eRR hM rfl <|
        (by
          have hb1 : (b - 1 - 1 - 2 * ↑m - 1) + 1 = b - 2 - 2 * ↑m := by omega
          rw [hb1]; exact hs2)
    exact ev_mono (by omega) h
  have hs4 := skipL hM 20 (fun _ => 21) (· = .pX)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate m .pX) (fun _ hp => List.eq_of_mem_replicate hp)
    (b - 1 - 1) (false :: false :: lrZone) (true :: true :: rAfter) hs3
  have hs5 : EvPos M (N + 2 + 2 * m + 3 + 2 * m + 2)
      (KL 19 ((b + ↑(2 * bb) + 1) - ↑(2 * bb + 1))
        lrInit (List.replicate (2 * bb + 1) false ++ (false :: cells R))) P := by
    simp only [List.length_replicate] at hs4
    have hb0 : (b + ↑(2 * bb) + 1) - ↑(2 * bb + 1) = b := by omega
    have hr0 : List.replicate (2 * bb + 1) false ++ (false :: cells R) = rAfter := by
      dsimp only [rAfter]
      rw [cells_append, cells_replicate_pG]
      have h2 : 2 * (bb + 1) = (2 * bb + 1) + 1 := by omega
      rw [h2, replicate_snoc (2 * bb + 1) false, List.append_assoc]; rfl
    have hlr0 : lrInit =
        true :: true :: (rc (List.replicate m .pX) ++ (false :: false :: lrZone)) := by
      dsimp only [lrInit, lrZone]
      rw [replicate_snoc a Pr.pG]
      simp [rc_append, rc_cons, fb, sb, List.append_assoc]
    rw [hb0, hr0, hlr0]
    have h : EvPos M _ (KL 19 b
        (true :: true :: (rc (List.replicate m .pX) ++ (false :: false :: lrZone))) rAfter) P :=
      eLL hM rfl <|
      eLL hM rfl <| hs4
    exact ev_mono (by omega) h
  have hs6 := scan1L hM (q := 19) (x := false) rfl
    (2 * bb + 1) (b + ↑(2 * bb) + 1) lrInit (false :: cells R) hs5
  have hs7 : EvPos M _ (KR 18 b lrInit (List.replicate (2 * bb) false ++ (true :: false :: cells R))) P :=
    scan1R hM rfl (2 * bb) b lrInit (true :: false :: cells R) <|
    eRR hM rfl <|
    eRL hM rfl <| hs6
  exact ev_mono (by omega) hs7

theorem match_many {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (Pp : List Pr) (R : List Pr) (b : Int) (lr0 : List Bool)
    {P : Spec.Config → Prop} :
    (i a m bb s : Nat) →
    EvPos M N (KR 18 b
      (rc (Pp ++ List.replicate a .pG ++ List.replicate (i + m) .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate (bb + i) .pG ++ List.replicate s .pX ++ R))) P →
    EvPos M (N + i * (4 * (bb + i) + 4 * (i + m) + 10)) (KR 18 b
      (rc (Pp ++ List.replicate (i + a) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate bb .pG ++ List.replicate (i + s) .pX ++ R))) P
  | 0, a, m, bb, s, hk => by
    have ha : 0 + a = a := Nat.zero_add a
    have hm : 0 + m = m := Nat.zero_add m
    have hb : bb + 0 = bb := Nat.add_zero bb
    have hs : 0 + s = s := Nat.zero_add s
    simpa [ha, hm, hb, hs] using hk
  | i + 1, a, m, bb, s, hk => by
    have hia : i + 1 + a = (i + a) + 1 := by omega
    have his : List.replicate bb Pr.pG ++ List.replicate (i + 1 + s) Pr.pX ++ R =
        List.replicate bb Pr.pG ++ (.pX :: (List.replicate (i + s) .pX ++ R)) := by
      have : i + 1 + s = (i + s) + 1 := by omega
      rw [this, List.replicate_succ]
      simp [List.append_assoc]
    rw [hia, his]
    have hinner := match_many hM Pp R b lr0 i a (m + 1) (bb + 1) s (by
      have him : i + (m + 1) = i + 1 + m := by omega
      have hbi : (bb + 1) + i = bb + (i + 1) := by omega
      rw [him, hbi]
      exact hk)
    have hstep := match_one hM Pp (i + a) m bb (List.replicate (i + s) .pX ++ R) b lr0 (by
      simpa [List.append_assoc] using hinner)
    refine ev_mono ?_ hstep
    have h2 : 4 * (bb + 1 + i) + 4 * (i + (m + 1)) + 10 =
        4 * (bb + (i + 1)) + 4 * (i + 1 + m) + 10 := by omega
    rw [h2]
    have hmul : (i + 1) * (4 * (bb + (i + 1)) + 4 * (i + 1 + m) + 10) =
        i * (4 * (bb + (i + 1)) + 4 * (i + 1 + m) + 10) +
        (4 * (bb + (i + 1)) + 4 * (i + 1 + m) + 10) := Nat.succ_mul i _
    omega

private theorem cells_pX_pU_eq (m : Nat) (rest : List Bool) :
    cells (List.replicate m .pX) ++ (true :: true :: rest) =
    true :: (cells (List.replicate m .pO) ++ (true :: rest)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, cells_cons, fb, sb, List.cons_append]
    rw [ih]

private theorem rc_pX_pU_eq (m : Nat) :
    true :: true :: rc (List.replicate m .pX) =
    true :: (rc (List.replicate m .pO) ++ [true]) := by
  unfold rc
  have h := congrArg List.reverse (cells_pX_pU_eq m [])
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil,
    List.nil_append, List.cons_append] at h
  exact h

/-- Three-arm high scan (`20/25`, old `Q33/Q39`) `match_end` on `M28` and `M27`. -/
theorem match_end {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (Pp : List Pr) (m bb s : Nat) (R : List Pr)
    (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hk : EvPos M N (KR 18 (b + 2 * ↑bb + 2 * ↑s + 4)
      (rc (Pp ++ [.pU] ++ List.replicate m .pX ++ [.pU] ++
           [.pX] ++ List.replicate bb .pG ++ List.replicate s .pX ++ [.pU]) ++ lr0)
      (cells R)) P) :
    EvPos M (N + (6 * bb + 4 * m + 2 * s + 14)) (KR 18 b
      (rc (Pp ++ [.pU] ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate bb .pG ++ .pX :: List.replicate s .pX ++ .pU :: R))) P := by
  let lrInit := rc (Pp ++ [.pU] ++ List.replicate m .pX ++ [.pU]) ++ lr0
  let W_bs := List.replicate bb Pr.pG ++ List.replicate s Pr.pX
  let rTail := cells (List.replicate s .pX ++ .pU :: R)
  let rAfterMark := false :: false :: (cells W_bs ++ cells (.pU :: R))
  have hcells_init :
      cells (List.replicate bb .pG ++ .pX :: List.replicate s .pX ++ .pU :: R) =
      List.replicate (2 * bb) false ++ (true :: false :: rTail) := by
    dsimp only [rTail]
    simp [cells_append, cells_replicate_pG, fb, sb, List.append_assoc]
  rw [hcells_init]
  have hs1 : EvPos M (N + 2)
      (KR 23 ((b + 2) + 2 * ↑W_bs.length)
        (rc W_bs ++ (false :: true :: lrInit))
        (cells (.pU :: R))) P := by
    simp only [cells_cons, fb, sb]
    have h : EvPos M _ (KR 23 ((b + 2) + 2 * ↑W_bs.length)
        (rc W_bs ++ (false :: true :: lrInit))
        (true :: true :: cells R)) P :=
      eRR hM rfl <|
      eRR hM rfl <|
        (by
          have hb_end : ((b + 2) + 2 * ↑W_bs.length) + 1 + 1 =
              b + 2 * ↑bb + 2 * ↑s + 4 := by
            dsimp [W_bs]; simp; omega
          have hlr_end :
              true :: true :: (rc W_bs ++ (false :: true :: lrInit)) =
              rc (Pp ++ [.pU] ++ List.replicate m .pX ++ [.pU] ++
                   [.pX] ++ List.replicate bb .pG ++ List.replicate s .pX ++ [.pU]) ++ lr0 := by
            dsimp only [lrInit, W_bs]
            simp [rc_append, rc_cons, fb, sb, List.append_assoc]
          rw [hb_end, hlr_end]
          exact hk)
    exact ev_mono (by omega) h
  have hs2 := skipR hM 23 (fun _ => 22) (fun p => p = .pG ∨ p = .pX)
    (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
    W_bs
    (by intro p hp
        rcases List.mem_append.mp hp with hg | hx
        · exact .inl (List.eq_of_mem_replicate hg)
        · exact .inr (List.eq_of_mem_replicate hx))
    (b + 2) (false :: true :: lrInit) (cells (.pU :: R)) hs1
  have hs3 : EvPos M (N + 2 + 2 * W_bs.length + 5)
      (KR 25 ((b - 1 - 2 * ↑m) + 2 * ↑(List.replicate m Pr.pO).length)
        (rc (List.replicate m .pO) ++ (true :: true :: true :: rc Pp ++ lr0))
        (true :: rAfterMark)) P := by
    simp only [List.length_replicate]
    dsimp only [rAfterMark]
    have h : EvPos M _ (KR 25 ((b - 1 - 2 * ↑m) + 2 * ↑m)
        (rc (List.replicate m .pO) ++ (true :: true :: true :: rc Pp ++ lr0))
        (true :: false :: false :: (cells W_bs ++ cells (.pU :: R)))) P :=
      eRR hM rfl <|
      eRR hM rfl <|
      eRL hM rfl <|
      eLR hM rfl <|
      eRR hM rfl <|
        (by
          have hb1 : ((b - 1 - 2 * ↑m + 2 * ↑m) + 1) + 1 + 1 = b + 2 := by omega
          have hlr1 :
              false :: true :: (true :: (rc (List.replicate m .pO) ++ (true :: true :: true :: rc Pp ++ lr0))) =
              false :: true :: lrInit := by
            dsimp only [lrInit]
            rw [rc_snoc, rc_append, rc_snoc]
            simp only [fb, sb]
            have hL : (true :: (rc (List.replicate m .pO) ++ (true :: true :: true :: rc Pp ++ lr0))) =
                (true :: (rc (List.replicate m .pO) ++ [true])) ++ (true :: true :: rc Pp ++ lr0) := by
              simp [List.append_assoc]
            rw [hL, ← rc_pX_pU_eq]
            simp [List.append_assoc]
          rw [hb1, hlr1]; exact hs2)
    exact ev_mono (by omega) h
  have hs4 := skipR hM 25 (fun _ => 20) (· = .pO)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate m .pO) (fun _ hp => List.eq_of_mem_replicate hp)
    (b - 1 - 2 * ↑m) (true :: true :: true :: rc Pp ++ lr0)
    (true :: rAfterMark) hs3
  have hs5 : EvPos M (N + 2 + 2 * W_bs.length + 5 + 2 * m + 2)
      (KL 20 ((b - 1 - 1) - 2 * ↑(List.replicate m Pr.pX).length)
        (true :: true :: rc Pp ++ lr0)
        (cells (List.replicate m .pX) ++ (true :: true :: rAfterMark))) P := by
    simp only [List.length_replicate, List.cons_append] at hs4 ⊢
    rw [cells_pX_pU_eq m rAfterMark]
    have h := eLR hM (q := 20) (x := true) rfl (eRR hM (q := 25) (x := true) rfl (by
      have hb_next : (b - 1 - 1 - 2 * ↑m) + 1 = b - 1 - 2 * ↑m := by omega
      rw [hb_next]
      exact hs4))
    exact ev_mono (by omega) h
  have hs6 := skipL hM 20 (fun _ => 21) (· = .pX)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate m .pX) (fun _ hp => List.eq_of_mem_replicate hp)
    (b - 1 - 1) (true :: true :: rc Pp ++ lr0)
    (true :: true :: rAfterMark) hs5
  have hs7 : EvPos M (N + 2 + 2 * W_bs.length + 5 + 2 * m + 2 + 2 * m + 2)
      (KL 19 ((b + ↑(2 * bb) + 1) - ↑(2 * bb + 1))
        lrInit (List.replicate (2 * bb + 1) false ++ (false :: rTail))) P := by
    simp only [List.length_replicate] at hs6
    have hb0 : (b + ↑(2 * bb) + 1) - ↑(2 * bb + 1) = b := by omega
    have hr0 : List.replicate (2 * bb + 1) false ++ (false :: rTail) = rAfterMark := by
      dsimp only [rAfterMark, W_bs, rTail]
      rw [cells_append (List.replicate s .pX), cells_append (List.replicate bb .pG), cells_replicate_pG]
      have hrep2 : List.replicate (2 * bb + 1) false ++ [false] =
          false :: false :: List.replicate (2 * bb) false := by
        rw [← replicate_snoc (2 * bb + 1) false]
        rfl
      have hassoc : List.replicate (2 * bb + 1) false ++
          (false :: (cells (List.replicate s .pX) ++ cells (.pU :: R))) =
          (List.replicate (2 * bb + 1) false ++ [false]) ++
            (cells (List.replicate s .pX) ++ cells (.pU :: R)) := by
        simp [List.append_assoc]
      rw [hassoc, hrep2]
      simp [List.append_assoc]
    have hlr0 : lrInit =
        true :: true :: (rc (List.replicate m .pX) ++ (true :: true :: rc Pp ++ lr0)) := by
      dsimp only [lrInit]
      rw [rc_snoc, rc_append, rc_snoc]
      simp [fb, sb, List.append_assoc]
    rw [hb0, hr0, hlr0]
    exact ev_mono (by omega) (eLL hM rfl (eLL hM rfl hs6))
  have hs8 := scan1L hM (q := 19) (x := false) rfl
    (2 * bb + 1) (b + ↑(2 * bb) + 1) lrInit (false :: rTail) hs7
  have hs9 : EvPos M _ (KR 18 b lrInit (List.replicate (2 * bb) false ++ (true :: false :: rTail))) P :=
    scan1R hM rfl (2 * bb) b lrInit (true :: false :: rTail) <|
    eRR hM rfl <|
    eRL hM rfl <| hs8
  refine ev_mono ?_ hs9
  dsimp [W_bs]; simp; omega

theorem fail_setup {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (Pp : List Pr) (p a m bb : Nat) (R : List Pr)
    (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hk : EvPos M N (KR 7 (b - 2 * ↑(p + a + m) - 2)
      (rc (Pp ++ [.pU]) ++ lr0)
      (cells (List.replicate (p + a + m) .pX ++ [.pO] ++ List.replicate bb .pX ++ .pU :: R))) P) :
    EvPos M (N + (4 * bb + 2 * p + 2 * a + 2 * m + 8)) (KR 18 b
      (rc (Pp ++ [.pU] ++ List.replicate p .pX ++ List.replicate a .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate bb .pG ++ .pU :: R))) P := by
  rw [cells_append, cells_replicate_pG, cells_cons]
  dsimp only [fb, sb]
  let lrInit := rc (Pp ++ [.pU] ++ List.replicate p .pX ++ List.replicate a .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0
  let W_am := List.replicate p Pr.pX ++ List.replicate a Pr.pG ++ List.replicate m Pr.pX
  let b0 : Int := (b - 1 - 1) - 2 * ↑W_am.length
  have hb_end : (b0 - 1) + 1 = b - 2 * ↑(p + a + m) - 2 := by
    dsimp [b0, W_am]; simp; omega
  have hlr_end : true :: true :: (rc Pp ++ lr0) = rc (Pp ++ [.pU]) ++ lr0 := by
    rw [rc_snoc]; rfl
  have hr_end :
      cells (W_am.map (fun _ => Pr.pX)) ++
        (false :: true :: (cells (List.replicate bb .pX) ++ (true :: true :: cells R))) =
      cells (List.replicate (p + a + m) .pX ++ [.pO] ++ List.replicate bb .pX ++ .pU :: R) := by
    dsimp [W_am]
    simp only [List.map_append, List.map_replicate, replicate_add_eq]
    simp [cells_append, fb, sb, List.append_assoc]
  have h0 : EvPos M N (KR 7 ((b0 - 1) + 1) (true :: true :: (rc Pp ++ lr0))
      (cells (W_am.map (fun _ => Pr.pX)) ++
        (false :: true :: (cells (List.replicate bb .pX) ++ (true :: true :: cells R))))) P := by
    rw [hb_end, hlr_end, hr_end]; exact hk
  have h1 := eRR hM (q := 13) (x := false) rfl h0
  have h2 := eLR hM (q := 4)  (x := true)  rfl h1
  have h3 := eLL hM (q := 3)  (x := true)  rfl h2
  have h4 := scanL hM 3 (fun _ => 2) (fun _ => .pX) (fun q => q = .pG ∨ q = .pX)
    (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
    W_am
    (by intro q hq
        rcases List.mem_append.mp hq with hpa | hm
        · rcases List.mem_append.mp hpa with hp0 | ha0
          · exact .inr (List.eq_of_mem_replicate hp0)
          · exact .inl (List.eq_of_mem_replicate ha0)
        · exact .inr (List.eq_of_mem_replicate hm))
    (b - 1 - 1) (true :: true :: (rc Pp ++ lr0))
    (false :: true :: (cells (List.replicate bb .pX) ++ (true :: true :: cells R))) h3
  have h5 := eLL hM (q := 15) (x := true) rfl h4
  have h6 := eLL hM (q := 0)  (x := true) rfl h5
  have hb1 : (b + 2 * ↑(List.replicate bb Pr.pG).length) - 2 * ↑(List.replicate bb Pr.pG).length = b := by
    omega
  have hlr1 : lrInit = true :: true :: (rc W_am ++ (true :: true :: (rc Pp ++ lr0))) := by
    dsimp only [lrInit, W_am]
    simp [rc_append, rc_cons, fb, sb, List.append_assoc]
  have hmap_bb : cells ((List.replicate bb Pr.pG).map (fun _ => Pr.pX)) = cells (List.replicate bb .pX) := by
    simp
  rw [← hb1, ← hlr1, ← hmap_bb] at h6
  have h7 := scanL hM 0 (fun _ => 1) (fun _ => .pX) (· = .pG)
    (by intro q hq; subst hq; exact ⟨rfl, rfl⟩)
    (List.replicate bb .pG) (fun _ hq => List.eq_of_mem_replicate hq)
    (b + 2 * ↑(List.replicate bb Pr.pG).length) lrInit (true :: true :: cells R) h6
  have hb0_eq : (b + ↑(2 * bb) + 1) - 1 = b + 2 * ↑(List.replicate bb Pr.pG).length := by
    simp
  have hrep : List.replicate (2 * bb) false ++ lrInit =
      rc (List.replicate bb .pG) ++ lrInit := by rw [rc_replicate_pG]
  rw [← hb0_eq, ← hrep] at h7
  have h8 := eLL hM (q := 1)  (x := false) rfl h7
  have h9 := eRL hM (q := 19) (x := true)  rfl h8
  have h10 := eRR hM (q := 18) (x := true) rfl h9
  have h11 := scan1R hM (q := 18) (x := false) rfl
    (2 * bb) b lrInit (true :: true :: cells R) h10
  have hN : N + 1 + 1 + 1 + 2 * W_am.length + 1 + 1 + 2 * (List.replicate bb Pr.pG).length +
      1 + 1 + 1 + 2 * bb ≤ N + (4 * bb + 2 * p + 2 * a + 2 * m + 8) := by
    dsimp [W_am]; simp; omega
  exact ev_mono hN h11

/-! ## 4. Phase 4: Copy Locator and Copy Return (`copy_fwd`, `copy_back_paid`, `copy_back_exhausted`) -/

theorem copy_fwd {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (WL WR : List Pr) (p : Pr) (W2 : List Pr)
    (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hWR : AllXU WR) (hp : XU p)
    (hk : EvPos M N (KL 8 (b + 2 * ↑WR.length) (rc (WL ++ WR) ++ lr0) (cells (p :: W2))) P) :
    EvPos M (N + 2 * WR.length + 1) (KR 7 b (rc WL ++ lr0) (cells (WR ++ mark p :: W2))) P := by
  rw [cells_append]
  have hs1 : EvPos M (N + 1)
      (KR 7 (b + 2 * ↑WR.length) (rc WR ++ (rc WL ++ lr0)) (cells (mark p :: W2))) P := by
    have hmp : cells (mark p :: W2) = false :: sb p :: cells W2 := by
      rcases hp with rfl | rfl <;> rfl
    have hp_cells : true :: sb p :: cells W2 = cells (p :: W2) := by
      rcases hp with rfl | rfl <;> rfl
    have hrc : rc WR ++ (rc WL ++ lr0) = rc (WL ++ WR) ++ lr0 := by
      rw [rc_append, List.append_assoc]
    rw [hmp, hrc]
    exact eRL hM (q := 7) rfl (by rw [hp_cells]; exact hk)
  have hs2 := skipR hM 7 (fun _ => 6) XU
    (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
    WR (mem_of_AllXU hWR) b (rc WL ++ lr0) (cells (mark p :: W2)) hs1
  exact ev_mono (by omega) hs2

theorem copy_back_paid {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (W1 : List Pr) (src : Pr) (V : List Pr) (k : Nat)
    (b : Int) {P : Spec.Config → Prop}
    (hW1 : AllXU W1) (hsrc : XU src)
    (hk : EvPos M N (KR 7 (b - 2 * ↑W1.length - 4)
      (rc [.pG] ++ rc (List.replicate k .pO))
      (cells (src :: W1 ++ mark src :: V))) P) :
    EvPos M (N + 2 * W1.length + 9)
      (KL 8 b (rc ([.pG] ++ W1 ++ [src]) ++ rc (List.replicate (k + 1) .pO)) (cells V)) P := by
  have hlr : rc ([.pG] ++ W1 ++ [src]) ++ rc (List.replicate (k + 1) .pO) =
      sb src :: fb src :: (rc W1 ++ (false :: false :: true :: false :: rc (List.replicate k .pO))) := by
    rw [rc_snoc, rc_append [.pG] W1, rc_singleton, rc_replicate_snoc]
    simp [fb, sb, List.append_assoc]
  rw [hlr]
  rcases hsrc with rfl | rfl
  · -- src = .pX
    dsimp only [fb, sb]
    have hs1 : EvPos M (N + 3)
        (KL 9 ((b - 1 - 1) - 2 * ↑W1.length)
          (false :: false :: true :: false :: rc (List.replicate k .pO))
          (cells W1 ++ (false :: false :: cells V))) P := by
      have h : EvPos M _ (KL 9 ((b - 1 - 1) - 2 * ↑W1.length)
          (false :: false :: true :: false :: rc (List.replicate k .pO))
          (cells W1 ++ (false :: false :: cells V))) P :=
        eLL hM rfl <|
        eLL hM rfl <|
        eLR hM rfl <|
          (by
            have hb_end : ((b - 1 - 1 - 2 * ↑W1.length) - 1) - 1 =
                b - 2 * ↑W1.length - 4 := by omega
            have hr_end : true :: false :: (cells W1 ++ (false :: false :: cells V)) =
                cells (.pX :: W1 ++ mark .pX :: V) := by
              simp [cells_append, mark, fb, sb]
            rw [hb_end, hr_end]; exact hk)
      exact ev_mono (by omega) h
    have hs2 := skipL hM 9 (fun _ => 10) XU
      (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      W1 (mem_of_AllXU hW1) (b - 1 - 1)
      (false :: false :: true :: false :: rc (List.replicate k .pO))
      (false :: false :: cells V) hs1
    have hs3 : EvPos M _ (KL 8 b
        (false :: true :: (rc W1 ++ (false :: false :: true :: false :: rc (List.replicate k .pO))))
        (cells V)) P :=
      eLL hM rfl (eLL hM rfl hs2)
    exact ev_mono (by omega) hs3
  · -- src = .pU
    dsimp only [fb, sb]
    have hs1 : EvPos M (N + 5)
        (KL 11 ((b - 1 - 1) - 2 * ↑W1.length)
          (false :: false :: true :: false :: rc (List.replicate k .pO))
          (cells W1 ++ (false :: true :: cells V))) P := by
      have h : EvPos M _ (KL 11 ((b - 1 - 1) - 2 * ↑W1.length)
          (false :: false :: true :: false :: rc (List.replicate k .pO))
          (cells W1 ++ (false :: true :: cells V))) P :=
        eLL hM rfl <|
        eLR hM rfl <|
        eRL hM rfl <|
        eLL hM rfl <|
        eLR hM rfl <|
          (by
            have hb_end : ((b - 1 - 1 - 2 * ↑W1.length) - 1) - 1 =
                b - 2 * ↑W1.length - 4 := by omega
            have hr_end : true :: true :: (cells W1 ++ (false :: true :: cells V)) =
                cells (.pU :: W1 ++ mark .pU :: V) := by
              simp [cells_append, mark, fb, sb]
            rw [hb_end, hr_end]; exact hk)
      exact ev_mono (by omega) h
    have hs2 := skipL hM 11 (fun q => match q with | .pX => 12 | _ => 26) XU
      (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      W1 (mem_of_AllXU hW1) (b - 1 - 1)
      (false :: false :: true :: false :: rc (List.replicate k .pO))
      (false :: true :: cells V) hs1
    have hs3 : EvPos M _ (KL 8 b
        (true :: true :: (rc W1 ++ (false :: false :: true :: false :: rc (List.replicate k .pO))))
        (cells V)) P :=
      eLL hM rfl (eLL hM rfl hs2)
    exact ev_mono (by omega) hs3

theorem copy_back_exhausted {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (W1 : List Pr) (src : Pr) (V : List Pr)
    (b : Int) {P : Spec.Config → Prop}
    (hW1 : AllXU W1) (hsrc : XU src)
    (hk : EvPos M N (KR 7 (b - 2 * ↑W1.length - 4) [true]
      (cells (src :: W1 ++ mark src :: V))) P) :
    EvPos M (N + 2 * W1.length + 9)
      (KL 8 b (rc ([.pG] ++ W1 ++ [src])) (cells V)) P := by
  rw [← KL_padL 8 b]
  have hlr : rc ([.pG] ++ W1 ++ [src]) ++ [false] =
      sb src :: fb src :: (rc W1 ++ [false, false, false]) := by
    rw [rc_snoc, rc_append [.pG] W1, rc_singleton]
    simp [fb, sb, List.append_assoc]
  rw [hlr]
  rcases hsrc with rfl | rfl
  · -- src = .pX
    dsimp only [fb, sb]
    have hs1 : EvPos M (N + 3)
        (KL 9 ((b - 1 - 1) - 2 * ↑W1.length) [false, false, false]
          (cells W1 ++ (false :: false :: cells V))) P := by
      have h : EvPos M _ (KL 9 ((b - 1 - 1) - 2 * ↑W1.length) [false, false, false]
          (cells W1 ++ (false :: false :: cells V))) P :=
        eLL hM rfl <|
        eLL hM rfl <|
        eLR hM rfl <|
          (by
            have hb_end : ((b - 1 - 1 - 2 * ↑W1.length) - 1) - 1 =
                b - 2 * ↑W1.length - 4 := by omega
            have hr_end : true :: false :: (cells W1 ++ (false :: false :: cells V)) =
                cells (.pX :: W1 ++ mark .pX :: V) := by
              simp [cells_append, mark, fb, sb]
            rw [hb_end, hr_end]; exact hk)
      exact ev_mono (by omega) h
    have hs2 := skipL hM 9 (fun _ => 10) XU
      (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      W1 (mem_of_AllXU hW1) (b - 1 - 1)
      [false, false, false] (false :: false :: cells V) hs1
    have hs3 : EvPos M _ (KL 8 b (false :: true :: (rc W1 ++ [false, false, false])) (cells V)) P :=
      eLL hM rfl (eLL hM rfl hs2)
    exact ev_mono (by omega) hs3
  · -- src = .pU
    dsimp only [fb, sb]
    have hs1 : EvPos M (N + 5)
        (KL 11 ((b - 1 - 1) - 2 * ↑W1.length) [false, false, false]
          (cells W1 ++ (false :: true :: cells V))) P := by
      have h : EvPos M _ (KL 11 ((b - 1 - 1) - 2 * ↑W1.length) [false, false, false]
          (cells W1 ++ (false :: true :: cells V))) P :=
        eLL hM rfl <|
        eLR hM rfl <|
        eRL hM rfl <|
        eLL hM rfl <|
        eLR hM rfl <|
          (by
            have hb_end : ((b - 1 - 1 - 2 * ↑W1.length) - 1) - 1 =
                b - 2 * ↑W1.length - 4 := by omega
            have hr_end : true :: true :: (cells W1 ++ (false :: true :: cells V)) =
                cells (.pU :: W1 ++ mark .pU :: V) := by
              simp [cells_append, mark, fb, sb]
            rw [hb_end, hr_end]; exact hk)
      exact ev_mono (by omega) h
    have hs2 := skipL hM 11 (fun q => match q with | .pX => 12 | _ => 26) XU
      (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      W1 (mem_of_AllXU hW1) (b - 1 - 1)
      [false, false, false] (false :: true :: cells V) hs1
    have hs3 : EvPos M _ (KL 8 b (true :: true :: (rc W1 ++ [false, false, false])) (cells V)) P :=
      eLL hM rfl (eLL hM rfl hs2)
    exact ev_mono (by omega) hs3

/-! ## 5. Phase 5: Mark-Sliding Settlement (`settle_done`, `settle_slide_U`, `settle_slide_X`, `settle_loop`) -/

theorem settle_done {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (p : Pr) (W2 : List Pr) (b : Int) {P : Spec.Config → Prop}
    (hp : XU p)
    (hk : EvPos M N (KR 14 (b - 3) [] (false :: cells (.pU :: p :: W2))) P) :
    EvPos M (N + 3) (KR 7 b [true] (cells (mark p :: W2))) P := by
  rw [KR_guard2]
  have hmp : cells (mark p :: W2) = false :: sb p :: cells W2 := by
    rcases hp with rfl | rfl <;> rfl
  rw [hmp]
  have hRun : EvPos M _ (KR 7 b [true, false, false] (false :: sb p :: cells W2)) P :=
    eRL hM rfl <|
    eLL hM rfl <|
    eLL hM rfl <|
      (by
        rw [KL_cons]
        have hb_end : b - 1 - 1 - 1 = b - 3 := by omega
        have hr_end : true :: true :: true :: sb p :: cells W2 = cells (.pU :: p :: W2) := by
          rcases hp with rfl | rfl <;> rfl
        rw [hb_end, hr_end]
        exact hk)
  exact ev_mono (by omega) hRun

theorem settle_slide_U {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (P0 : List Pr) (p : Pr) (W2 : List Pr) (b : Int)
    {P : Spec.Config → Prop}
    (hP0 : AllXU P0) (hp : XU p)
    (hk : EvPos M N (KR 7 b [true] (cells (P0 ++ mark .pU :: p :: W2))) P) :
    EvPos M (N + 4 * P0.length + 8) (KR 7 b [true] (cells (P0 ++ .pU :: mark p :: W2))) P := by
  let b1 : Int := b + 2 * ↑(P0.length + 1)
  let b0 : Int := (b1 - 1 - 1) - 2 * ↑P0.length
  have hb_end : (b0 - 1) + 1 = b := by dsimp [b0, b1]; omega
  have hr_end : cells P0 ++ (false :: true :: cells (p :: W2)) =
      cells (P0 ++ mark .pU :: p :: W2) := by
    simp [cells_append, mark, fb, sb]
  have h0 : EvPos M N (KR 7 ((b0 - 1) + 1) [true, false]
      (cells P0 ++ (false :: true :: cells (p :: W2)))) P := by
    rw [hb_end, hr_end, ← KR_guard1]; exact hk
  have h1 := eRR hM (q := 6)  (x := true)  rfl h0
  have h2 := eLR hM (q := 26) (x := false) rfl h1
  have h3 := eLL hM (q := 11) (x := true)  rfl h2
  have h4 := skipL hM 11 (fun q => match q with | .pX => 12 | _ => 26) XU
    (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
    P0 (mem_of_AllXU hP0) (b1 - 1 - 1) [true, false] (false :: true :: cells (p :: W2)) h3
  have h5 := eLL hM (q := 5) (x := true) rfl h4
  have h6 := eLL hM (q := 8) (x := true) rfl h5
  have hmp : false :: sb p :: cells W2 = cells (mark p :: W2) := by
    rcases hp with rfl | rfl <;> rfl
  have hp_cells : cells (p :: W2) = true :: sb p :: cells W2 := by
    rcases hp with rfl | rfl <;> rfl
  rw [hp_cells] at h6
  have h7 := eRL hM (q := 7) (x := false) rfl h6
  rw [hmp] at h7
  have hlen : b + 2 * ↑(P0 ++ [Pr.pU]).length = b1 := by dsimp [b1]; simp
  have hrc : rc (P0 ++ [Pr.pU]) ++ [true, false] = true :: true :: (rc P0 ++ [true, false]) := by
    rw [rc_snoc]; rfl
  rw [← hlen, ← hrc] at h7
  have h8 := skipR hM 7 (fun _ => 6) XU
    (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
    (P0 ++ [.pU]) (mem_of_AllXU (AllXU_append hP0 ⟨.inr rfl, trivial⟩))
    b [true, false] (cells (mark p :: W2)) h7
  have hrew : cells (P0 ++ [.pU]) ++ cells (mark p :: W2) = cells (P0 ++ .pU :: mark p :: W2) := by
    rw [← cells_append]; simp
  rw [← KR_guard1, hrew] at h8
  have hN : N + 1 + 1 + 1 + 2 * P0.length + 1 + 1 + 1 + 2 * (P0 ++ [Pr.pU]).length ≤
      N + 4 * P0.length + 8 := by simp; omega
  exact ev_mono hN h8

theorem settle_slide_X {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (P0 : List Pr) (p : Pr) (W2 : List Pr) (b : Int)
    {P : Spec.Config → Prop}
    (hP0 : AllXU P0) (hp : XU p)
    (hk : EvPos M N (KR 7 (b - 2) [true] (cells (.pU :: P0 ++ mark .pX :: p :: W2))) P) :
    EvPos M (N + 4 * P0.length + 10) (KR 7 b [true] (cells (P0 ++ .pX :: mark p :: W2))) P := by
  let b1 : Int := b + 2 * ↑(P0.length + 1)
  let b0 : Int := (b1 - 1 - 1) - 2 * ↑P0.length
  have hb_end : (b0 - 1) - 1 = b - 2 := by dsimp [b0, b1]; omega
  have hr_end : true :: true :: (cells P0 ++ (false :: false :: cells (p :: W2))) =
      cells (.pU :: P0 ++ mark .pX :: p :: W2) := by
    simp [cells_append, mark, fb, sb]
  have h0 : EvPos M N (KR 7 ((b0 - 1) - 1) [true]
      (true :: true :: (cells P0 ++ (false :: false :: cells (p :: W2))))) P := by
    rw [hb_end, hr_end]; exact hk
  have h1 := eLR hM (q := 13) (x := false) rfl h0
  have h2 := eLL hM (q := 10) (x := false) rfl h1
  have h3 := eLL hM (q := 9)  (x := true)  rfl h2
  have h4 := skipL hM 9 (fun _ => 10) XU
    (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
    P0 (mem_of_AllXU hP0) (b1 - 1 - 1) [true, false, false]
    (false :: false :: cells (p :: W2)) h3
  have h5 := eLL hM (q := 24) (x := true)  rfl h4
  have h6 := eLL hM (q := 8)  (x := false) rfl h5
  have hmp : false :: sb p :: cells W2 = cells (mark p :: W2) := by
    rcases hp with rfl | rfl <;> rfl
  have hp_cells : cells (p :: W2) = true :: sb p :: cells W2 := by
    rcases hp with rfl | rfl <;> rfl
  rw [hp_cells] at h6
  have h7 := eRL hM (q := 7) (x := false) rfl h6
  rw [hmp] at h7
  have hlen : b + 2 * ↑(P0 ++ [Pr.pX]).length = b1 := by dsimp [b1]; simp
  have hrc : rc (P0 ++ [Pr.pX]) ++ [true, false, false] =
      false :: true :: (rc P0 ++ [true, false, false]) := by
    rw [rc_snoc]; rfl
  rw [← hlen, ← hrc] at h7
  have h8 := skipR hM 7 (fun _ => 6) XU
    (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
    (P0 ++ [.pX]) (mem_of_AllXU (AllXU_append hP0 ⟨.inl rfl, trivial⟩))
    b [true, false, false] (cells (mark p :: W2)) h7
  have hrew : cells (P0 ++ [.pX]) ++ cells (mark p :: W2) = cells (P0 ++ .pX :: mark p :: W2) := by
    rw [← cells_append]; simp
  rw [← KR_guard2, hrew] at h8
  have hN : N + 1 + 1 + 1 + 2 * P0.length + 1 + 1 + 1 + 2 * (P0 ++ [Pr.pX]).length ≤
      N + 4 * P0.length + 10 := by simp; omega
  exact ev_mono hN h8

private theorem list_snoc_cases {α : Type} : (xs : List α) →
    xs = [] ∨ ∃ ys y, xs = ys ++ [y]
  | [] => .inl rfl
  | x :: xs => by
    rcases list_snoc_cases xs with rfl | ⟨ys, y, rfl⟩
    · exact .inr ⟨[], x, rfl⟩
    · exact .inr ⟨x :: ys, y, rfl⟩

private theorem settle_loop_aux {M : Spec.Machine} (hM : PosCompatible M)
    {N L : Nat} {P : Spec.Config → Prop} :
    (M_cnt : Nat) → (Pfx : List Pr) → (p : Pr) → (W2 : List Pr) → (b : Int) →
    countX Pfx + Pfx.length = M_cnt → Pfx.length ≤ L → AllXU Pfx → XU p →
    EvPos M N (KR 14 (b - 2 * ↑(countX Pfx) - 3) []
      (false :: cells (List.replicate (countX Pfx + 1) .pU ++ Pfx ++ p :: W2))) P →
    EvPos M (N + M_cnt * (4 * L + 8) + 3) (KR 7 b [true] (cells (Pfx ++ mark p :: W2))) P
  | 0, Pfx, p, W2, b, hM_cnt, _, _, hp, hk => by
    have hnil : Pfx = [] := by
      cases Pfx with
      | nil => rfl
      | cons _ _ => simp at hM_cnt
    subst hnil
    have hb : b - 2 * ↑(countX []) - 3 = b - 3 := by simp
    rw [hb] at hk
    simpa using settle_done hM p W2 b hp hk
  | M_cnt + 1, Pfx, p, W2, b, hM_cnt, hlen, hPfx, hp, hk => by
    rcases list_snoc_cases Pfx with rfl | ⟨P0, q, rfl⟩
    · simp at hM_cnt
    · obtain ⟨hP0, hq, _⟩ := AllXU_split hPfx
      have hlenP0 : P0.length + 1 ≤ L := by simpa using hlen
      rcases hq with rfl | rfl
      · -- q = .pX
        have hcx : countX (P0 ++ [.pX]) = countX P0 + 1 := by
          rw [countX_append]; simp
        have hM' : countX (.pU :: P0) + (.pU :: P0).length = M_cnt := by
          simp only [countX_cons_pU, List.length_cons]
          simp only [hcx, List.length_append, List.length_singleton] at hM_cnt
          omega
        have hlen' : (.pU :: P0).length ≤ L := by simp; omega
        have ih := settle_loop_aux hM M_cnt (.pU :: P0) .pX (p :: W2) (b - 2) hM' hlen'
          ⟨.inr rfl, hP0⟩ (.inl rfl) (by
            have hb' : (b - 2) - 2 * ↑(countX (.pU :: P0)) - 3 =
                b - 2 * ↑(countX (P0 ++ [.pX])) - 3 := by
              simp [hcx]; omega
            have hr' : List.replicate (countX (.pU :: P0) + 1) Pr.pU ++ (.pU :: P0) ++ .pX :: p :: W2 =
                List.replicate (countX (P0 ++ [.pX]) + 1) Pr.pU ++ (P0 ++ [.pX]) ++ p :: W2 := by
              simp only [countX_cons_pU, hcx]
              have hrep : List.replicate (countX P0 + 1 + 1) Pr.pU =
                  List.replicate (countX P0 + 1) Pr.pU ++ [Pr.pU] := replicate_snoc _ Pr.pU
              rw [hrep]
              simp [List.append_assoc]
            rw [hb', hr']
            exact hk)
        have hstep := settle_slide_X hM P0 p W2 b hP0 hp ih
        refine ev_mono ?_ (by simpa [List.append_assoc] using hstep)
        have h4 : 4 * P0.length + 10 ≤ 4 * L + 8 := by omega
        have hmul : (M_cnt + 1) * (4 * L + 8) = M_cnt * (4 * L + 8) + (4 * L + 8) := Nat.succ_mul M_cnt _
        omega
      · -- q = .pU
        have hcx : countX (P0 ++ [.pU]) = countX P0 := by
          rw [countX_append]; simp
        have hM' : countX P0 + P0.length = M_cnt := by
          simp only [hcx, List.length_append, List.length_singleton] at hM_cnt
          omega
        have hlen' : P0.length ≤ L := by omega
        have ih := settle_loop_aux hM M_cnt P0 .pU (p :: W2) b hM' hlen' hP0 (.inr rfl) (by
          simp only [hcx, List.append_assoc] at hk ⊢
          exact hk)
        have hstep := settle_slide_U hM P0 p W2 b hP0 hp ih
        refine ev_mono ?_ (by simpa [List.append_assoc] using hstep)
        have h4 : 4 * P0.length + 8 ≤ 4 * L + 8 := by omega
        have hmul : (M_cnt + 1) * (4 * L + 8) = M_cnt * (4 * L + 8) + (4 * L + 8) := Nat.succ_mul M_cnt _
        omega

theorem settle_loop {M : Spec.Machine} (hM : PosCompatible M)
    {N L : Nat} (Pfx : List Pr) (p : Pr) (W2 : List Pr) (b : Int)
    {P : Spec.Config → Prop}
    (hlen : Pfx.length ≤ L) (hPfx : AllXU Pfx) (hp : XU p)
    (hk : EvPos M N (KR 14 (b - 2 * ↑(countX Pfx) - 3) []
      (false :: cells (List.replicate (countX Pfx + 1) .pU ++ Pfx ++ p :: W2))) P) :
    EvPos M (N + (countX Pfx + Pfx.length) * (4 * L + 8) + 3)
      (KR 7 b [true] (cells (Pfx ++ mark p :: W2))) P :=
  settle_loop_aux hM (countX Pfx + Pfx.length) Pfx p W2 b rfl hlen hPfx hp hk

end BeeperPA.Machine28_27

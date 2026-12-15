import BeeperPA.Machine26Stair.Base

/-!
# Positive & Common Phase Simulation Lemmas (`M26`)

Proves Phases 0–4 on `EvNoMark26`, guaranteeing at every step `q < 26` and
`¬ (q = 11 ∧ read = false)`:
- Phase 0 (`opening`): `10` steps from `KR 19 b [] (false :: false :: r)` to
  `KR 22 (b + 2) (rc [.pO]) r`.
- Phase 1 (`uloop`): flipped-coupon collector (`U ↦ O`, `2` steps per `U`).
- Phase 2 (`head_first`, `head_rest`, `head_setup`): positive head setup
  (`X ↦ O`, `X^{c-1} ↦ G^{c-1}`).
- Phase 3 (`match_one`, `match_many`, `match_end`, `fail_setup`): smooth comparator
  (`13/14/15/16/17/18/20`) and delayed delimiter restoration (`8/9/21/3/4/5`).
- Phase 4 (`copy_one_paid`, `settle_one`, `settle_done`): paid FIFO copy (`KL 5` loop)
  and exhausted source restoration to `KR 19`.
-/

set_option autoImplicit false

namespace BeeperPA.Machine26Stair

open BeeperPA

theorem eLL_nil {N : Nat} {q q' : Nat} {b : Int} {r : List Bool} {w : Bool}
    {P : Spec.Config → Prop}
    (hd : noMarkDelta q false = some { write := w, dir := .L, next := some q' })
    (hk : EvNoMark26 N (KL q' (b - 1) [] (w :: r)) P) :
    EvNoMark26 (N + 1) (KL q b [] r) P := by
  rw [← KL_padL q b [] r]
  exact eLL hd hk

theorem eLR_nil {N : Nat} {q q' : Nat} {b : Int} {r : List Bool} {w : Bool}
    {P : Spec.Config → Prop}
    (hd : noMarkDelta q false = some { write := w, dir := .R, next := some q' })
    (hk : EvNoMark26 N (KR q' b [w] r) P) :
    EvNoMark26 (N + 1) (KL q b [] r) P := by
  rw [← KL_padL q b [] r]
  exact eLR hd hk

/-! ## 1. Phase 0: Opening (`opening`) -/

theorem opening {N : Nat} (b : Int) (r : List Bool) {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 22 (b + 2) (rc [.pO]) r) P) :
    EvNoMark26 (N + 10) (KR 19 b [] (false :: false :: r)) P := by
  have hRun : EvNoMark26 _ (KR 19 b [] (false :: false :: r)) P :=
    eRL     (q := 19) (x := false) rfl <|
    eLL_nil (q := 7)               rfl <|
    eLR_nil (q := 24)              rfl <|
    eRR     (q := 25) (x := false) rfl <|
    eRR     (q := 3)  (x := true)  rfl <|
    eRL     (q := 4)  (x := false) rfl <|
    eLL     (q := 5)  (x := true)  rfl <|
    eLR     (q := 2)  (x := false) rfl <|
    eRR     (q := 22) (x := true)  rfl <|
    eRR     (q := 10) (x := true)  rfl <|
      (by
        have hb : (((((b - 1) + 1) + 1) - 1) + 1 + 1) = b + 2 := by omega
        have hrc : [true, false, false, false] = (rc [.pO] ++ [false]) ++ [false] := rfl
        rw [hb, hrc, KR_padL, KR_padL]
        exact hk)
  exact ev_mono (by omega) hRun

/-! ## 2. Phase 1: Flipped-Coupon Collector (`uloop`) -/

theorem uloop {N : Nat} (z k : Nat) (b : Int) (lr0 r : List Bool)
    {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 22 (b + 2 * ↑z) (rc (List.replicate (k + z) .pO) ++ lr0) r) P) :
    EvNoMark26 (N + 2 * z)
      (KR 22 b (rc (List.replicate k .pO) ++ lr0) (cells (List.replicate z .pU) ++ r)) P := by
  have hRun := scanR 22 (fun _ => 10) (fun _ => .pO) (· = .pU)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate z .pU) (fun _ hp => List.eq_of_mem_replicate hp)
    b (rc (List.replicate k .pO) ++ lr0) r (by
      have hlen : (List.replicate z Pr.pU).length = z := List.length_replicate
      have hrc : rc ((List.replicate z Pr.pU).map (fun _ => Pr.pO)) ++
            (rc (List.replicate k .pO) ++ lr0) =
          rc (List.replicate (k + z) .pO) ++ lr0 := by
        rw [List.map_replicate, ← List.append_assoc, ← rc_append, replicate_add_eq]
      rw [hlen, hrc]
      exact hk)
  simpa using hRun

/-! ## 3. Phase 2: Positive Head Setup (`head_first`, `head_rest`, `head_setup`) -/

theorem head_first {N : Nat} (b : Int) (lr0 r : List Bool) {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 11 (b + 2) (rc [.pO] ++ lr0) r) P) :
    EvNoMark26 (N + 2) (KR 22 b lr0 (true :: false :: r)) P := by
  have hRun : EvNoMark26 _ (KR 22 b lr0 (true :: false :: r)) P :=
    eRR (q := 22) (x := true)  rfl <|
    eRR (q := 10) (x := false) rfl <|
      (by
        have hb : b + 1 + 1 = b + 2 := by omega
        have hrc : true :: false :: lr0 = rc [.pO] ++ lr0 := rfl
        rw [hb, hrc]
        exact hk)
  exact ev_mono (by omega) hRun

theorem head_rest {N : Nat} (n : Nat) (b : Int) (lr : List Bool) (R : List Pr)
    {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 13 (b + 2 * ↑n + 2) (rc (List.replicate n .pG ++ [.pU]) ++ lr) (cells R)) P) :
    EvNoMark26 (N + 2 * n + 4) (KR 11 b lr (cells (List.replicate n .pX ++ .pU :: R))) P := by
  rw [cells_append]
  have hTail :
      EvNoMark26 (N + 4) (KR 11 (b + 2 * ↑(List.replicate n Pr.pX).length)
        (rc ((List.replicate n Pr.pX).map (fun _ => Pr.pG)) ++ lr) (cells (.pU :: R))) P := by
    simp only [List.length_replicate, List.map_replicate, cells_cons, fb, sb]
    have h4 : EvNoMark26 _ (KR 11 (b + 2 * ↑n) (rc (List.replicate n .pG) ++ lr) (true :: true :: cells R)) P :=
      eRR (q := 11) (x := true)  rfl <|
      eRL (q := 12) (x := true)  rfl <|
      eLR (q := 16) (x := false) rfl <|
      eRR (q := 17) (x := true)  rfl <|
        (by
          have hb : b + 2 * ↑n + 1 + 1 = b + 2 * ↑n + 2 := by omega
          have hrc : true :: true :: (rc (List.replicate n .pG) ++ lr) =
              rc (List.replicate n .pG ++ [.pU]) ++ lr := by
            rw [rc_snoc]; rfl
          rw [hb, hrc]
          exact hk)
    exact ev_mono (by omega) h4
  have hRun := scanR 11 (fun _ => 12) (fun _ => .pG) (· = .pX)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate n .pX) (fun _ hp => List.eq_of_mem_replicate hp)
    b lr (cells (.pU :: R)) hTail
  exact ev_mono (by simp; omega) hRun

theorem head_setup {N : Nat} (n : Nat) (b : Int) (lr0 : List Bool) (R : List Pr)
    {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 13 (b + 2 * ↑n + 4)
      (rc ([.pO] ++ List.replicate n .pG ++ [.pU]) ++ lr0) (cells R)) P) :
    EvNoMark26 (N + 2 * n + 6)
      (KR 22 b lr0 (cells (List.replicate (n + 1) .pX ++ .pU :: R))) P := by
  simp only [List.replicate_succ, List.cons_append, cells_cons, fb, sb]
  have hRun :=
    head_first b lr0 (cells (List.replicate n .pX ++ .pU :: R)) <|
    head_rest n (b + 2) (rc [.pO] ++ lr0) R <|
      (by
        have hb : (b + 2) + 2 * ↑n + 2 = b + 2 * ↑n + 4 := by omega
        have hrc : rc (List.replicate n .pG ++ [.pU]) ++ (rc [.pO] ++ lr0) =
            rc ([.pO] ++ List.replicate n .pG ++ [.pU]) ++ lr0 := by
          rw [← List.append_assoc, ← rc_append, List.append_assoc]
        rw [hb, hrc]
        exact hk)
  exact ev_mono (by omega) hRun

/-! ## 4. Phase 3: Smooth Comparator (`match_one`, `match_many`, `match_end`, `fail_setup`) -/

theorem match_one {N : Nat} (Pp : List Pr) (a m bb : Nat) (R : List Pr)
    (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 13 b
      (rc (Pp ++ List.replicate a .pG ++ List.replicate (m + 1) .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate (bb + 1) .pG ++ R))) P) :
    EvNoMark26 (N + (4 * bb + 4 * m + 10)) (KR 13 b
      (rc (Pp ++ List.replicate (a + 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate bb .pG ++ .pX :: R))) P := by
  rw [cells_append, cells_replicate_pG, cells_cons]
  dsimp only [fb, sb]
  let lrInit := rc (Pp ++ List.replicate (a + 1) .pG ++ List.replicate m .pX ++ [.pU]) ++ lr0
  let rAfter := cells (List.replicate (bb + 1) .pG ++ R)
  let lrZone := rc (Pp ++ List.replicate a .pG) ++ lr0
  have hs1 : EvNoMark26 (N + 2)
      (KR 18 ((b - 2 - 2 * ↑m) + 2 * ↑(List.replicate m Pr.pX).length)
        (rc (List.replicate m Pr.pX) ++ (false :: true :: lrZone)) (true :: true :: rAfter)) P := by
    simp only [List.length_replicate]
    have h : EvNoMark26 _ (KR 18 (b - 2 - 2 * ↑m + 2 * ↑m)
        (rc (List.replicate m Pr.pX) ++ (false :: true :: lrZone)) (true :: true :: rAfter)) P :=
      eRR (q := 18) (x := true) rfl <|
      eRR (q := 17) (x := true) rfl <|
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
  have hs2 := skipR 18 (fun _ => 17) (· = .pX)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate m .pX) (fun _ hp => List.eq_of_mem_replicate hp)
    (b - 2 - 2 * ↑m) (false :: true :: lrZone) (true :: true :: rAfter) hs1
  have hs3 : EvNoMark26 (N + 2 + 2 * m + 3)
      (KL 15 ((b - 1 - 1) - 2 * ↑(List.replicate m Pr.pX).length)
        (false :: false :: lrZone) (cells (List.replicate m .pX) ++ (true :: true :: rAfter))) P := by
    simp only [List.length_replicate] at hs2 ⊢
    have h : EvNoMark26 _ (KL 15 (b - 1 - 1 - 2 * ↑m) (false :: false :: lrZone)
        (cells (List.replicate m .pX) ++ (true :: true :: rAfter))) P :=
      eLL (q := 15) (x := false) rfl <|
      eLR (q := 16) (x := false) rfl <|
      eRR (q := 17) (x := false) rfl <|
        (by
          have hb1 : (b - 1 - 1 - 2 * ↑m - 1) + 1 = b - 2 - 2 * ↑m := by omega
          rw [hb1]; exact hs2)
    exact ev_mono (by omega) h
  have hs4 := skipL 15 (fun _ => 16) (· = .pX)
    (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
    (List.replicate m .pX) (fun _ hp => List.eq_of_mem_replicate hp)
    (b - 1 - 1) (false :: false :: lrZone) (true :: true :: rAfter) hs3
  have hs5 : EvNoMark26 (N + 2 + 2 * m + 3 + 2 * m + 2)
      (KL 14 ((b + ↑(2 * bb) + 1) - ↑(2 * bb + 1))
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
    have h : EvNoMark26 _ (KL 14 b
        (true :: true :: (rc (List.replicate m .pX) ++ (false :: false :: lrZone))) rAfter) P :=
      eLL (q := 14) (x := true) rfl <|
      eLL (q := 1)  (x := true) rfl <| hs4
    exact ev_mono (by omega) h
  have hs6 := scan1L (q := 14) (x := false) rfl
    (2 * bb + 1) (b + ↑(2 * bb) + 1) lrInit (false :: cells R) hs5
  have hs7 : EvNoMark26 _ (KR 13 b lrInit (List.replicate (2 * bb) false ++ (true :: false :: cells R))) P :=
    scan1R (q := 13) (x := false) rfl (2 * bb) b lrInit (true :: false :: cells R) <|
    eRR (q := 13) (x := true)  rfl <|
    eRL (q := 14) (x := false) rfl <| hs6
  exact ev_mono (by omega) hs7

theorem match_many {N : Nat} (Pp : List Pr) (R : List Pr) (b : Int) (lr0 : List Bool)
    {P : Spec.Config → Prop} :
    (i a m bb s : Nat) →
    EvNoMark26 N (KR 13 b
      (rc (Pp ++ List.replicate a .pG ++ List.replicate (i + m) .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate (bb + i) .pG ++ List.replicate s .pX ++ R))) P →
    EvNoMark26 (N + i * (4 * (bb + i) + 4 * (i + m) + 10)) (KR 13 b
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
    have hinner := match_many Pp R b lr0 i a (m + 1) (bb + 1) s (by
      have him : i + (m + 1) = i + 1 + m := by omega
      have hbi : (bb + 1) + i = bb + (i + 1) := by omega
      rw [him, hbi]
      exact hk)
    have hstep := match_one Pp (i + a) m bb (List.replicate (i + s) .pX ++ R) b lr0 (by
      simpa [List.append_assoc] using hinner)
    refine ev_mono ?_ hstep
    have h2 : 4 * (bb + 1 + i) + 4 * (i + (m + 1)) + 10 =
        4 * (bb + (i + 1)) + 4 * (i + 1 + m) + 10 := by omega
    rw [h2]
    have hmul : (i + 1) * (4 * (bb + (i + 1)) + 4 * (i + 1 + m) + 10) =
        i * (4 * (bb + (i + 1)) + 4 * (i + 1 + m) + 10) +
        (4 * (bb + (i + 1)) + 4 * (i + 1 + m) + 10) := Nat.succ_mul i _
    omega

theorem match_end {N : Nat} (Pp : List Pr) (sep : Pr) (hsep : sep = .pU ∨ sep = .pO)
    (m bb s : Nat) (R : List Pr) (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 13 (b + 2 * ↑bb + 2 * ↑s + 4)
      (rc (Pp ++ [sep] ++ List.replicate m .pX ++ [.pU] ++
           [.pX] ++ List.replicate bb .pG ++ List.replicate s .pX ++ [.pU]) ++ lr0)
      (cells R)) P) :
    EvNoMark26 (N + (6 * bb + 4 * m + 2 * s + 16)) (KR 13 b
      (rc (Pp ++ [sep] ++ List.replicate m .pX ++ [.pU]) ++ lr0)
      (cells (List.replicate bb .pG ++ .pX :: List.replicate s .pX ++ .pU :: R))) P := by
  have hsb_sep : sb sep = true := by rcases hsep with rfl | rfl <;> rfl
  let lrInit := rc (Pp ++ [sep] ++ List.replicate m .pX ++ [.pU]) ++ lr0
  let W_bs := List.replicate bb Pr.pG ++ List.replicate s Pr.pX
  let rTail := cells (List.replicate s .pX ++ .pU :: R)
  let rAfterMark := false :: false :: (cells W_bs ++ cells (.pU :: R))
  have hcells_init :
      cells (List.replicate bb .pG ++ .pX :: List.replicate s .pX ++ .pU :: R) =
      List.replicate (2 * bb) false ++ (true :: false :: rTail) := by
    dsimp only [rTail]
    simp [cells_append, cells_replicate_pG, fb, sb, List.append_assoc]
  rw [hcells_init]
  have hs1 : EvNoMark26 (N + 2)
      (KR 18 ((b + 2) + 2 * ↑W_bs.length)
        (rc W_bs ++ (false :: true :: lrInit))
        (cells (.pU :: R))) P := by
    simp only [cells_cons, fb, sb]
    have h : EvNoMark26 _ (KR 18 ((b + 2) + 2 * ↑W_bs.length)
        (rc W_bs ++ (false :: true :: lrInit))
        (true :: true :: cells R)) P :=
      eRR (q := 18) (x := true) rfl <|
      eRR (q := 17) (x := true) rfl <|
        (by
          have hb_end : ((b + 2) + 2 * ↑W_bs.length) + 1 + 1 =
              b + 2 * ↑bb + 2 * ↑s + 4 := by
            dsimp [W_bs]; simp; omega
          have hlr_end :
              true :: true :: (rc W_bs ++ (false :: true :: lrInit)) =
              rc (Pp ++ [sep] ++ List.replicate m .pX ++ [.pU] ++
                   [.pX] ++ List.replicate bb .pG ++ List.replicate s .pX ++ [.pU]) ++ lr0 := by
            dsimp only [lrInit, W_bs]
            simp [rc_append, rc_cons, fb, sb, List.append_assoc]
          rw [hb_end, hlr_end]
          exact hk)
    exact ev_mono (by omega) h
  have hs2 := skipR 18 (fun _ => 17) (fun p => p = .pG ∨ p = .pX)
    (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
    W_bs
    (by intro p hp
        rcases List.mem_append.mp hp with hg | hx
        · exact .inl (List.eq_of_mem_replicate hg)
        · exact .inr (List.eq_of_mem_replicate hx))
    (b + 2) (false :: true :: lrInit) (cells (.pU :: R)) hs1
  have hs3 : EvNoMark26 (N + 2 + 2 * W_bs.length + 4 + (2 * m + 2))
      (KR 20 (b - 2 - 2 * ↑m)
        (true :: (fb sep :: rc Pp ++ lr0))
        (cells (List.replicate m .pX ++ [.pU]) ++ rAfterMark)) P := by
    dsimp only [rAfterMark]
    have h : EvNoMark26 (N + 2 + 2 * W_bs.length + 4)
        (KR 20 ((b - 2 - 2 * ↑m) + 2 * ↑m + 2)
          (rc (List.replicate m .pX ++ [.pU]) ++ (true :: (fb sep :: rc Pp ++ lr0)))
          (false :: false :: (cells W_bs ++ cells (.pU :: R)))) P :=
      eRR (q := 20) (x := false) rfl <|
      eRL (q := 15) (x := false) rfl <|
      eLR (q := 16) (x := false) rfl <|
      eRR (q := 17) (x := false) rfl <|
        (by
          have hb_next : (b - 2 - 2 * ↑m) + 2 * ↑m + 2 + 1 + 1 = b + 2 := by omega
          have hlr_next : false :: true :: (rc (List.replicate m .pX ++ [.pU]) ++
                (true :: (fb sep :: rc Pp ++ lr0))) =
              false :: true :: lrInit := by
            dsimp only [lrInit]
            rw [rc_snoc, rc_snoc, rc_append (Pp ++ [sep]) (List.replicate m .pX),
                rc_append Pp [sep], rc_singleton, hsb_sep]
            simp [fb, sb, List.append_assoc]
          rw [hb_next, hlr_next]
          exact hs2)
    have hscan := skipR_20_pX_pU m (b - 2 - 2 * ↑m) (true :: (fb sep :: rc Pp ++ lr0))
      (false :: false :: (cells W_bs ++ cells (.pU :: R))) h
    exact ev_mono (by omega) hscan
  have hs4 : EvNoMark26 (N + 2 + 2 * W_bs.length + 4 + (2 * m + 2) + 1 + 2 * m)
      (KL 15 (b - 2)
        (rc (List.replicate m .pX) ++ (true :: (fb sep :: rc Pp ++ lr0)))
        (true :: true :: rAfterMark)) P := by
    have h15 : EvNoMark26 (N + 2 + 2 * W_bs.length + 4 + (2 * m + 2) + 1)
        (KL 15 ((b - 2) - 2 * ↑(List.replicate m Pr.pX).length)
          (true :: (fb sep :: rc Pp ++ lr0))
          (cells (List.replicate m .pX) ++ (true :: true :: rAfterMark))) P :=
      eLR (q := 15) (x := true) rfl (by
        have hb : (b - 2) - 2 * ↑(List.replicate m Pr.pX).length = b - 2 - 2 * ↑m := by
          simp
        have hcells_m : cells (List.replicate m .pX) ++ (true :: true :: rAfterMark) =
            cells (List.replicate m .pX ++ [.pU]) ++ rAfterMark := by
          simp [cells_append, fb, sb]
        rw [hb, hcells_m]
        exact hs3)
    have hskip := skipL 15 (fun _ => 16) (· = .pX)
      (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
      (List.replicate m .pX) (fun _ hp => List.eq_of_mem_replicate hp)
      (b - 2) (true :: (fb sep :: rc Pp ++ lr0)) (true :: true :: rAfterMark) h15
    simp only [List.length_replicate] at hskip
    exact hskip
  have hs5 : EvNoMark26 (N + 2 + 2 * W_bs.length + 4 + (2 * m + 2) + 1 + 2 * m + 2)
      (KL 14 ((b + ↑(2 * bb) + 1) - ↑(2 * bb + 1))
        lrInit (List.replicate (2 * bb + 1) false ++ (false :: rTail))) P := by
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
        true :: true :: (rc (List.replicate m .pX) ++ (true :: (fb sep :: rc Pp ++ lr0))) := by
      dsimp only [lrInit]
      rw [rc_snoc, rc_append, rc_snoc, hsb_sep]
      simp [fb, sb, List.append_assoc]
    rw [hb0, hr0, hlr0]
    exact eLL (q := 14) (x := true) rfl (eLL (q := 1) (x := true) rfl (by
      have hb1 : b - 1 - 1 = b - 2 := by omega
      rw [hb1]; exact hs4))
  have hs6 := scan1L (q := 14) (x := false) rfl
    (2 * bb + 1) (b + ↑(2 * bb) + 1) lrInit (false :: rTail) hs5
  have hW_len : W_bs.length = bb + s := by dsimp [W_bs]; simp
  have hs7 : EvNoMark26 (N + 2 + 2 * W_bs.length + 4 + (2 * m + 2) + 1 + 2 * m + 2 + (2 * bb + 1) + 2 + 2 * bb)
      (KR 13 b lrInit (List.replicate (2 * bb) false ++ (true :: false :: rTail))) P := by
    have hrun := scan1R (q := 13) (x := false) rfl (2 * bb) b lrInit (true :: false :: rTail) <|
      eRR (q := 13) (x := true)  rfl <|
      eRL (q := 14) (x := false) rfl <| hs6
    exact ev_mono (by omega) hrun
  rw [hW_len] at hs7
  exact ev_mono (by omega) hs7

theorem fail_setup {N : Nat} (W_all : List Pr) (bb : Nat) (R : List Pr)
    (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hW : AllXU W_all)
    (hk : EvNoMark26 N (KL 5 (b - 2) (rc ([.pU] ++ W_all) ++ lr0)
      (cells ([.pU] ++ List.replicate bb .pX ++ .pU :: R))) P) :
    EvNoMark26 (N + (4 * bb + 4 * W_all.length + 9)) (KR 13 b
      (rc ([.pO] ++ W_all ++ [.pU]) ++ lr0)
      (cells (List.replicate bb .pG ++ .pU :: R))) P := by
  rw [cells_append, cells_replicate_pG, cells_cons]
  dsimp only [fb, sb]
  let lrInit := rc ([.pO] ++ W_all ++ [.pU]) ++ lr0
  have h1 : EvNoMark26 (N + (2 * W_all.length + 1))
      (KR 4 (b - 2 - 2 * ↑W_all.length) (true :: true :: lr0)
        (cells W_all ++ (false :: true :: (cells (List.replicate bb .pX) ++ (true :: true :: cells R))))) P := by
    have h :=
      skipR 4 (fun _ => 3) XU
        (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
        W_all (mem_of_AllXU hW) (b - 2 - 2 * ↑W_all.length)
        (true :: true :: lr0) (false :: true :: (cells (List.replicate bb .pX) ++ (true :: true :: cells R))) <|
      eRL (q := 4) (x := false) rfl <|
        (by
          have hb_end : ((b - 2 - 2 * ↑W_all.length) + 2 * ↑W_all.length) = b - 2 := by omega
          have hrc_end : rc W_all ++ (true :: true :: lr0) = rc ([.pU] ++ W_all) ++ lr0 := by
            rw [rc_append [.pU] W_all, List.append_assoc]; rfl
          have hr_end : true :: true :: (cells (List.replicate bb .pX) ++ (true :: true :: cells R)) =
              cells ([.pU] ++ List.replicate bb .pX ++ .pU :: R) := by
            simp [cells_append, fb, sb]
          rw [hb_end, hrc_end, hr_end]
          exact hk)
    exact ev_mono (by omega) h
  have h2 : EvNoMark26 (N + (2 * W_all.length + 1) + 2 * W_all.length + 3)
      (KL 8 (b - 2) (rc W_all ++ (true :: false :: lr0))
        (false :: true :: (cells (List.replicate bb .pX) ++ (true :: true :: cells R)))) P := by
    have h :=
      skipL 8 (fun p => match p with | .pX => 9 | _ => 21) XU
        (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
        W_all (mem_of_AllXU hW) (b - 2) (true :: false :: lr0)
        (false :: true :: (cells (List.replicate bb .pX) ++ (true :: true :: cells R))) <|
      eLL (q := 8)  (x := true)  rfl <|
      eLR (q := 21) (x := false) rfl <|
      eRR (q := 3)  (x := true)  rfl <|
        (by
          have hb_next : (b - 2 - 2 * ↑W_all.length - 1) + 1 = b - 2 - 2 * ↑W_all.length := by omega
          rw [hb_next]; exact h1)
    exact ev_mono (by omega) h
  have h3 : EvNoMark26 (N + (2 * W_all.length + 1) + 2 * W_all.length + 3 + 2 + 2 * bb + 3)
      (KR 13 (b + ↑(2 * bb)) (List.replicate (2 * bb) false ++ lrInit) (true :: true :: cells R)) P := by
    have hbb_len : (List.replicate bb Pr.pG).length = bb := List.length_replicate
    have hmap_bb : cells ((List.replicate bb Pr.pG).map (fun _ => Pr.pX)) =
        cells (List.replicate bb .pX) := by simp
    have hrep_bb : List.replicate (2 * bb) false = rc (List.replicate bb .pG) := by
      rw [rc_replicate_pG]
    have hlr_init : lrInit = true :: true :: (rc W_all ++ (true :: false :: lr0)) := by
      dsimp only [lrInit]
      rw [rc_snoc, rc_append [.pO] W_all, rc_singleton]
      simp [fb, sb, List.append_assoc]
    have h : EvNoMark26 (N + (2 * W_all.length + 1) + 2 * W_all.length + 3 + 2 + 2 * (List.replicate bb Pr.pG).length + 3)
        (KR 13 (b + ↑(2 * bb)) (rc (List.replicate bb .pG) ++ lrInit) (true :: true :: cells R)) P :=
      eRR (q := 13) (x := true)  rfl <|
      eRL (q := 14) (x := true)  rfl <|
      eLL (q := 1)  (x := false) rfl <|
      (by
        have hb_scan : ((b + ↑(2 * bb) + 1) - 1) - 2 * ↑(List.replicate bb Pr.pG).length = b := by
          rw [hbb_len]; omega
        rw [hlr_init]
        exact scanL 0 (fun _ => 1) (fun _ => .pX) (· = .pG)
          (by intro p hp; subst hp; exact ⟨rfl, rfl⟩)
          (List.replicate bb .pG) (fun _ hp => List.eq_of_mem_replicate hp)
          ((b + ↑(2 * bb) + 1) - 1) (true :: true :: (rc W_all ++ (true :: false :: lr0)))
          (true :: true :: cells R) (by
            rw [hmap_bb, hb_scan]
            exact eLL (q := 0) (x := true) rfl <| eLL (q := 2) (x := true) rfl <| (by
              have hb1 : b - 1 - 1 = b - 2 := by omega
              rw [hb1]; exact h2)))
    rw [hrep_bb]
    rw [hbb_len] at h
    exact ev_mono (by omega) h
  have h4 := scan1R (q := 13) (x := false) rfl (2 * bb) b lrInit (true :: true :: cells R) h3
  exact ev_mono (by omega) h4

/-! ## 5. Phase 4: Paid FIFO Copy (`copy_one_paid`) & Exhausted Settlement (`settle_one`, `settle_done`) -/

theorem copy_one_paid {N : Nat} (Pfx : List Pr) (p : Pr) (R : List Pr) (rem : Nat)
    (b : Int) (lr0 : List Bool) {P : Spec.Config → Prop}
    (hPfx : AllXU Pfx) (hp : XU p)
    (hk : EvNoMark26 N (KL 5 (b - 2)
      (rc (List.replicate rem .pO ++ (p :: Pfx)) ++ lr0) (cells (p :: R))) P) :
    EvNoMark26 (N + (6 * Pfx.length + 6)) (KL 5 b
      (rc (List.replicate (rem + 1) .pO ++ Pfx ++ [p]) ++ lr0) (cells R)) P := by
  have hlr : rc (List.replicate (rem + 1) .pO ++ Pfx ++ [p]) ++ lr0 =
      sb p :: fb p :: (rc Pfx ++ (true :: false :: (rc (List.replicate rem .pO) ++ lr0))) := by
    rw [rc_snoc, rc_append (List.replicate (rem + 1) .pO) Pfx, rc_replicate_snoc]
    simp [fb, sb, List.append_assoc]
  rw [hlr]
  rcases hp with rfl | rfl
  · -- p = .pX
    dsimp only [fb, sb]
    have hR : EvNoMark26 (N + 2 * Pfx.length + 2)
        (KR 3 (b - 3 - 2 * ↑Pfx.length) (true :: (rc (List.replicate rem .pO) ++ lr0))
          (false :: cells Pfx ++ (false :: false :: cells R))) P := by
      have h :=
        eRR (q := 3) (x := false) rfl <|
        skipR 4 (fun _ => 3) XU
          (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
          Pfx (mem_of_AllXU hPfx) ((b - 3 - 2 * ↑Pfx.length) + 1)
          (false :: true :: (rc (List.replicate rem .pO) ++ lr0))
          (false :: false :: cells R) (by
            have hb_end : ((b - 3 - 2 * ↑Pfx.length) + 1) + 2 * ↑Pfx.length = b - 2 := by omega
            rw [hb_end]
            exact eRL (q := 4) (x := false) rfl (by
              have hrc_f : rc Pfx ++ (false :: true :: (rc (List.replicate rem .pO) ++ lr0)) =
                  rc (List.replicate rem .pO ++ (.pX :: Pfx)) ++ lr0 := by
                rw [rc_append (List.replicate rem .pO) (.pX :: Pfx), rc_cons]
                simp [fb, sb, List.append_assoc]
              have hr_f : true :: false :: cells R = cells (.pX :: R) := rfl
              rw [hrc_f, hr_f]
              exact hk))
      exact ev_mono (by omega) h
    have hL : EvNoMark26 (N + 2 * Pfx.length + 4 + 4 * Pfx.length + 2) (KL 5 b
        (false :: true :: (rc Pfx ++ (true :: false :: (rc (List.replicate rem .pO) ++ lr0))))
        (cells R)) P :=
      eLL (q := 5)  (x := false) rfl <|
      eLL (q := 19) (x := true)  rfl <| (by
        have hb1 : b - 1 - 1 = b - 2 := by omega
        rw [hb1]
        exact skipL6 Pfx hPfx (b - 2) (true :: false :: (rc (List.replicate rem .pO) ++ lr0))
          (false :: false :: cells R) (by
            have h : EvNoMark26 (N + 2 * Pfx.length + 4)
                (KL 6 (b - 2 - 2 * ↑Pfx.length) (true :: false :: (rc (List.replicate rem .pO) ++ lr0))
                  (cells Pfx ++ (false :: false :: cells R))) P :=
              eLL (q := 6)  (x := true)  rfl <|
              eLR (q := 23) (x := false) rfl <|
                (by
                  have hb : (b - 2 - 2 * ↑Pfx.length - 1) = b - 3 - 2 * ↑Pfx.length := by omega
                  rw [hb]
                  exact hR)
            exact h))
    exact ev_mono (by omega) hL
  · -- p = .pU
    dsimp only [fb, sb]
    have hR : EvNoMark26 (N + 2 * Pfx.length + 2)
        (KR 3 (b - 3 - 2 * ↑Pfx.length) (true :: (rc (List.replicate rem .pO) ++ lr0))
          (true :: cells Pfx ++ (false :: true :: cells R))) P := by
      have h :=
        eRR (q := 3) (x := true) rfl <|
        skipR 4 (fun _ => 3) XU
          (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
          Pfx (mem_of_AllXU hPfx) ((b - 3 - 2 * ↑Pfx.length) + 1)
          (true :: true :: (rc (List.replicate rem .pO) ++ lr0))
          (false :: true :: cells R) (by
            have hb_end : ((b - 3 - 2 * ↑Pfx.length) + 1) + 2 * ↑Pfx.length = b - 2 := by omega
            rw [hb_end]
            exact eRL (q := 4) (x := false) rfl (by
              have hrc_f : rc Pfx ++ (true :: true :: (rc (List.replicate rem .pO) ++ lr0)) =
                  rc (List.replicate rem .pO ++ (.pU :: Pfx)) ++ lr0 := by
                rw [rc_append (List.replicate rem .pO) (.pU :: Pfx), rc_cons]
                simp [fb, sb, List.append_assoc]
              have hr_f : true :: true :: cells R = cells (.pU :: R) := rfl
              rw [hrc_f, hr_f]
              exact hk))
      exact ev_mono (by omega) h
    have hL : EvNoMark26 (N + 2 * Pfx.length + 4 + 2 * Pfx.length + 2) (KL 5 b
        (true :: true :: (rc Pfx ++ (true :: false :: (rc (List.replicate rem .pO) ++ lr0))))
        (cells R)) P :=
      eLL (q := 5) (x := true) rfl <|
      eLL (q := 2) (x := true) rfl <| (by
        have hb1 : b - 1 - 1 = b - 2 := by omega
        rw [hb1]
        exact skipL 8 (fun q => match q with | .pX => 9 | _ => 21) XU
          (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
          Pfx (mem_of_AllXU hPfx) (b - 2) (true :: false :: (rc (List.replicate rem .pO) ++ lr0))
          (false :: true :: cells R) (by
            have h : EvNoMark26 (N + 2 * Pfx.length + 4)
                (KL 8 (b - 2 - 2 * ↑Pfx.length) (true :: false :: (rc (List.replicate rem .pO) ++ lr0))
                  (cells Pfx ++ (false :: true :: cells R))) P :=
              eLL (q := 8)  (x := true)  rfl <|
              eLR (q := 21) (x := false) rfl <|
                (by
                  have hb : (b - 2 - 2 * ↑Pfx.length - 1) = b - 3 - 2 * ↑Pfx.length := by omega
                  rw [hb]
                  exact hR)
            exact h))
    exact ev_mono (by omega) hL

theorem settle_one {N : Nat} (Pfx : List Pr) (p : Pr) (R : List Pr)
    (b : Int) {P : Spec.Config → Prop}
    (hPfx : AllXU Pfx) (hp : XU p)
    (hk : EvNoMark26 N (KL 5 (b - 2) (rc Pfx) (cells (p :: R))) P) :
    EvNoMark26 (N + (6 * Pfx.length + 8)) (KL 5 b (rc (Pfx ++ [p])) (cells R)) P := by
  rw [rc_snoc]
  rcases hp with rfl | rfl
  · -- p = .pX
    dsimp only [fb, sb]
    have hR : EvNoMark26 (N + 2 * Pfx.length + 2)
        (KR 3 (b - 3 - 2 * ↑Pfx.length) [false, false]
          (false :: cells Pfx ++ (false :: false :: cells R))) P := by
      have h :=
        eRR (q := 3) (x := false) rfl <|
        skipR 4 (fun _ => 3) XU
          (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
          Pfx (mem_of_AllXU hPfx) ((b - 3 - 2 * ↑Pfx.length) + 1)
          [false, false, false] (false :: false :: cells R) (by
            have hb_end : ((b - 3 - 2 * ↑Pfx.length) + 1) + 2 * ↑Pfx.length = b - 2 := by omega
            rw [hb_end]
            exact eRL (q := 4) (x := false) rfl (by
              have hr_f : true :: false :: cells R = cells (.pX :: R) := rfl
              rw [hr_f]
              have hpad : rc Pfx ++ [false, false, false] =
                  ((rc Pfx ++ [false]) ++ [false]) ++ [false] := by
                simp [List.append_assoc]
              rw [hpad, KL_padL, KL_padL, KL_padL]
              exact hk))
      exact ev_mono (by omega) h
    have hL : EvNoMark26 (N + 2 * Pfx.length + 6 + 4 * Pfx.length + 2) (KL 5 b (false :: true :: rc Pfx) (cells R)) P :=
      eLL (q := 5)  (x := false) rfl <|
      eLL (q := 19) (x := true)  rfl <| (by
        have hb1 : b - 1 - 1 = b - 2 := by omega
        rw [hb1, ← List.append_nil (rc Pfx)]
        exact skipL6 Pfx hPfx (b - 2) [] (false :: false :: cells R) (by
          have h : EvNoMark26 (N + 2 * Pfx.length + 6)
              (KL 6 (b - 2 - 2 * ↑Pfx.length) [] (cells Pfx ++ (false :: false :: cells R))) P :=
            eLL_nil (q := 6)  rfl <|
            eLL_nil (q := 7)  rfl <|
            eLR_nil (q := 24) rfl <|
            eRR     (q := 25) (x := false) rfl <|
              (by
                have hb : ((b - 2 - 2 * ↑Pfx.length - 1 - 1) + 1) = b - 3 - 2 * ↑Pfx.length := by
                  omega
                rw [hb]
                exact hR)
          exact h))
    exact ev_mono (by omega) hL
  · -- p = .pU
    dsimp only [fb, sb]
    have hR : EvNoMark26 (N + 2 * Pfx.length + 2)
        (KR 3 (b - 3 - 2 * ↑Pfx.length) [false, false]
          (false :: cells Pfx ++ (false :: true :: cells R))) P := by
      have h :=
        eRR (q := 3) (x := false) rfl <|
        skipR 4 (fun _ => 3) XU
          (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
          Pfx (mem_of_AllXU hPfx) ((b - 3 - 2 * ↑Pfx.length) + 1)
          [false, false, false] (false :: true :: cells R) (by
            have hb_end : ((b - 3 - 2 * ↑Pfx.length) + 1) + 2 * ↑Pfx.length = b - 2 := by omega
            rw [hb_end]
            exact eRL (q := 4) (x := false) rfl (by
              have hr_f : true :: true :: cells R = cells (.pU :: R) := rfl
              rw [hr_f]
              have hpad : rc Pfx ++ [false, false, false] =
                  ((rc Pfx ++ [false]) ++ [false]) ++ [false] := by
                simp [List.append_assoc]
              rw [hpad, KL_padL, KL_padL, KL_padL]
              exact hk))
      exact ev_mono (by omega) h
    have hL : EvNoMark26 (N + 2 * Pfx.length + 6 + 2 * Pfx.length + 2) (KL 5 b (true :: true :: rc Pfx) (cells R)) P :=
      eLL (q := 5) (x := true) rfl <|
      eLL (q := 2) (x := true) rfl <| (by
        have hb1 : b - 1 - 1 = b - 2 := by omega
        rw [hb1, ← List.append_nil (rc Pfx)]
        exact skipL 8 (fun q => match q with | .pX => 9 | _ => 21) XU
          (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
          Pfx (mem_of_AllXU hPfx) (b - 2) [] (false :: true :: cells R) (by
            have h : EvNoMark26 (N + 2 * Pfx.length + 6)
                (KL 8 (b - 2 - 2 * ↑Pfx.length) [] (cells Pfx ++ (false :: true :: cells R))) P :=
              eLL_nil (q := 8)  rfl <|
              eLL_nil (q := 9)  rfl <|
              eLR_nil (q := 24) rfl <|
              eRR     (q := 25) (x := true) rfl <|
                (by
                  have hb : ((b - 2 - 2 * ↑Pfx.length - 1 - 1) + 1) = b - 3 - 2 * ↑Pfx.length := by
                    omega
                  rw [hb]
                  exact hR)
            exact h))
    exact ev_mono (by omega) hL

theorem settle_done {N : Nat} (b : Int) (R : List Pr) {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 19 (b - 2) [] (false :: false :: cells R)) P) :
    EvNoMark26 (N + 1) (KL 5 b [] (cells R)) P := by
  refine eLL_nil (q := 5) rfl ?_
  rw [← KL_padL 19 (b - 1) [] (false :: cells R)]
  dsimp only [List.nil_append]
  rw [KL_cons]
  have hb : (b - 1) - 1 = b - 2 := by omega
  rw [hb]
  exact hk

end BeeperPA.Machine26Stair

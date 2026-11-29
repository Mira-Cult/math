import BeeperPA.Machine26Stair.Copy

/-!
# All-Zero Restart Theorem (`m26_restart`) for `M26`

Proves that from `D26 (List.replicate ζ 0) h` (`1 ≤ ζ`), `M26` executes:
1. Opening (`10` steps) + collector (`2 * ζ + 2` steps) to `KR 22 (h + 2 * ↑(ζ + 2))`,
2. Terminal author (`7` raw steps, executing the marked transition `(qMark26 = 11, symMark26 = false)`
   at offset `2 * ζ + 13` and again 4 steps later) to `KL 8`,
3. Initial U-step (`14` no-mark steps) to `KL 5` with `rem = ζ` coupons,
4. Generational FIFO loop (`f(U) = U X`, `f(X) = X`) and blank-exterior drain (`KL 5`),
settling at `D26 (Stair26.stair (ζ + 2)) h` in `≤ C_rest26 * (ζ + 5) ^ deg_rest26` steps
(`C_rest26 = 20`, `deg_rest26 = 2`).
-/

set_option autoImplicit false

namespace BeeperPA.Machine26Stair

open BeeperPA

def C_rest26 : Nat := 20
def deg_rest26 : Nat := 2

private theorem runFrom_one (M : Spec.Machine) (c : Spec.Config) :
    runFrom M 1 c = Spec.step M c := rfl

private theorem KR_head_false (q : Nat) (b : Int) (lr : List Bool) :
    (KR q b lr []).tape (KR q b lr []).head = false := by
  rw [← KR_padR q b lr []]
  exact zipperTape_at_head b lr false []

/-! ## 1. Terminal Author (`7` Raw Steps, Reaching Marked Arm `(11, false)`) -/

theorem terminal_author_raw (r : Nat) (h : Int) :
    let start := KR 22 (h + 2 * ↑r) (rc (List.replicate r .pO)) []
    runFrom M26 7 start =
      KL 8 (h + 2 * ↑(r + 1)) (rc (List.replicate r .pO ++ [.pG])) (cells [.pO]) ∧
    (runFrom M26 1 start).state = some qMark26 ∧
    (runFrom M26 1 start).tape (runFrom M26 1 start).head = symMark26 := by
  intro start
  let lr0 := rc (List.replicate r Pr.pO)
  have hs1 : runFrom M26 1 start = KR 11 (h + 2 * ↑r + 1) (false :: lr0) [] := by
    dsimp [start, lr0]
    rw [← KR_padR 22 (h + 2 * ↑r) (rc (List.replicate r .pO)) []]
    exact step_KR_R (q := 22) (x := false) rfl
  have hmark_st : (runFrom M26 1 start).state = some qMark26 := by
    rw [hs1]; rfl
  have hmark_tp : (runFrom M26 1 start).tape (runFrom M26 1 start).head = symMark26 := by
    rw [hs1, KR_head_false]; rfl
  have hs2 : runFrom M26 1 (KR 11 (h + 2 * ↑r + 1) (false :: lr0) []) =
      KL 2 (h + 2 * ↑r + 1) (false :: lr0) [true] := by
    rw [runFrom_one, ← KR_padR 11 (h + 2 * ↑r + 1) (false :: lr0) []]
    exact step_KR_L (q := 11) (x := false) rfl
  have hs3 : runFrom M26 1 (KL 2 (h + 2 * ↑r + 1) (false :: lr0) [true]) =
      KR 22 (h + 2 * ↑r + 1) (false :: lr0) [true] := by
    rw [runFrom_one]
    exact step_KL_R (q := 2) (x := false) rfl
  have hs4 : runFrom M26 1 (KR 22 (h + 2 * ↑r + 1) (false :: lr0) [true]) =
      KR 10 (h + 2 * ↑r + 2) (false :: false :: lr0) [] := by
    rw [runFrom_one, step_KR_R (q := 22) (x := true) rfl]
    have hb : h + 2 * ↑r + 1 + 1 = h + 2 * ↑r + 2 := by omega
    rw [hb]
  have hs5 : runFrom M26 1 (KR 10 (h + 2 * ↑r + 2) (false :: false :: lr0) []) =
      KR 11 (h + 2 * ↑r + 3) (true :: false :: false :: lr0) [] := by
    rw [runFrom_one, ← KR_padR 10 (h + 2 * ↑r + 2) (false :: false :: lr0) []]
    dsimp only [List.nil_append]
    rw [step_KR_R (q := 10) (x := false) rfl]
    have hb : h + 2 * ↑r + 2 + 1 = h + 2 * ↑r + 3 := by omega
    rw [hb]
  have hs6 : runFrom M26 1 (KR 11 (h + 2 * ↑r + 3) (true :: false :: false :: lr0) []) =
      KL 2 (h + 2 * ↑r + 3) (true :: false :: false :: lr0) [true] := by
    rw [runFrom_one, ← KR_padR 11 (h + 2 * ↑r + 3) (true :: false :: false :: lr0) []]
    exact step_KR_L (q := 11) (x := false) rfl
  have hs7 : runFrom M26 1 (KL 2 (h + 2 * ↑r + 3) (true :: false :: false :: lr0) [true]) =
      KL 8 (h + 2 * ↑(r + 1)) (rc (List.replicate r .pO ++ [.pG])) (cells [.pO]) := by
    rw [runFrom_one]
    have hstep := step_KL_L (q := 2) (b := h + 2 * ↑r + 3) (x := true)
      (lr := false :: false :: lr0) (r := [true]) (by rfl)
    rw [hstep]
    have hb : (h + 2 * ↑r + 3) - 1 = h + 2 * ↑(r + 1) := by omega
    have hrc : false :: false :: lr0 = rc (List.replicate r .pO ++ [.pG]) := by
      dsimp [lr0]; rw [rc_snoc]; rfl
    rw [hb, hrc]
    rfl
  have h7 : (7 : Nat) = 1 + 1 + 1 + 1 + 1 + 1 + 1 := rfl
  have hrun : runFrom M26 7 start =
      KL 8 (h + 2 * ↑(r + 1)) (rc (List.replicate r .pO ++ [.pG])) (cells [.pO]) := by
    rw [h7, runFrom_add, runFrom_add, runFrom_add, runFrom_add, runFrom_add, runFrom_add,
        hs1, hs2, hs3, hs4, hs5, hs6, hs7]
  exact ⟨hrun, hmark_st, hmark_tp⟩

/-! ## 2. Restart `KL 5` Transition Primitives (`EvNoMark26`) -/

private theorem restart_U_consume2 {N : Nat} (rem : Nat) (b : Int) (r_tail : List Bool)
    {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 4 b (rc (List.replicate rem .pO ++ [.pG, .pX, .pU])) r_tail) P) :
    EvNoMark26 (N + 13)
      (KL 8 b (rc (List.replicate (rem + 2) .pO ++ [.pG])) r_tail) P := by
  have hlr : rc (List.replicate (rem + 2) .pO ++ [.pG]) =
      false :: false :: true :: false :: true :: false :: rc (List.replicate rem .pO) := by
    rw [rc_snoc, rc_replicate_snoc, rc_replicate_snoc]; rfl
  rw [hlr]
  have hRun : EvNoMark26 _ (KL 8 b
      (false :: false :: true :: false :: true :: false :: rc (List.replicate rem .pO)) r_tail) P :=
    eLL (q := 8)  (x := false) rfl <|
    eLL (q := 9)  (x := false) rfl <|
    eLR (q := 24) (x := true)  rfl <|
    eRR (q := 23) (x := true)  rfl <|
    eRL (q := 19) (x := false) rfl <|
    eLL (q := 7)  (x := true)  rfl <|
    eLL (q := 6)  (x := false) rfl <|
    eLL (q := 7)  (x := false) rfl <|
    eLR (q := 24) (x := true)  rfl <|
    eRR (q := 23) (x := false) rfl <|
    eRR (q := 3)  (x := false) rfl <|
    eRR (q := 4)  (x := true)  rfl <|
    eRR (q := 3)  (x := true)  rfl <|
      (by
        have hb : (((((((((b - 1) - 1) + 1) - 1) - 1) - 1) + 1) + 1) + 1) + 1 = b := by omega
        have hrc_out :
            true :: true :: false :: true :: false :: false :: rc (List.replicate rem .pO) =
            rc (List.replicate rem .pO ++ [.pG, .pX, .pU]) := by
          rw [rc_append (List.replicate rem .pO) [.pG, .pX, .pU]]; rfl
        rw [hb, hrc_out]
        exact hk)
  exact ev_mono (by omega) hRun

theorem restart_init_U {N : Nat} (rem : Nat) (h : Int) {P : Spec.Config → Prop}
    (hk : EvNoMark26 N
      (KL 5 (h + 2 * ↑(rem + 3)) (rc (List.replicate rem .pO ++ [.pG] ++ [.pX, .pU])) (cells [.pU])) P) :
    EvNoMark26 (N + 14)
      (KL 8 (h + 2 * ↑(rem + 3)) (rc (List.replicate (rem + 2) .pO ++ [.pG])) (cells [.pO])) P := by
  have h1 : EvNoMark26 (N + 1)
      (KR 4 (h + 2 * ↑(rem + 3)) (rc (List.replicate rem .pO ++ [.pG, .pX, .pU])) [false, true]) P :=
    eRL (q := 4) (x := false) rfl (by
      have hrc : rc (List.replicate rem .pO ++ [.pG, .pX, .pU]) =
          rc (List.replicate rem .pO ++ [.pG] ++ [.pX, .pU]) := by
        simp [List.append_assoc]
      rw [hrc]; exact hk)
  have h2 := restart_U_consume2 rem (h + 2 * ↑(rem + 3)) [false, true] h1
  exact ev_mono (by omega) h2

theorem restart_step_X {N : Nat} (Pfx' R : List Pr) (rem : Nat) (b : Int)
    {P : Spec.Config → Prop} (hPfx' : AllXU Pfx')
    (hk : EvNoMark26 N (KL 5 (b - 2)
      (rc (List.replicate rem .pO ++ [.pG] ++ [.pX] ++ Pfx')) (cells (.pX :: R))) P) :
    EvNoMark26 (N + (6 * Pfx'.length + 8)) (KL 5 b
      (rc (List.replicate (rem + 1) .pO ++ [.pG] ++ (Pfx' ++ [.pX]))) (cells R)) P := by
  have hlr_in : rc (List.replicate (rem + 1) .pO ++ [.pG] ++ (Pfx' ++ [.pX])) =
      false :: true :: (rc Pfx' ++ false :: false :: true :: false :: rc (List.replicate rem .pO)) := by
    have ha : List.replicate (rem + 1) Pr.pO ++ [Pr.pG] ++ (Pfx' ++ [Pr.pX]) =
        (List.replicate (rem + 1) Pr.pO ++ [Pr.pG]) ++ (Pfx' ++ [Pr.pX]) := rfl
    rw [ha, rc_append, rc_snoc Pfx' Pr.pX, rc_snoc, rc_replicate_snoc]; rfl
  rw [hlr_in]
  have hSkipR : EvNoMark26 (N + (2 * Pfx'.length + 1))
      (KR 4 (b - 2 - 2 * ↑Pfx'.length)
        (rc (List.replicate rem .pO ++ [.pG] ++ [.pX]))
        (cells Pfx' ++ (false :: false :: cells R))) P := by
    have hsk :=
      skipR 4 (fun _ => 3) XU
        (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
        Pfx' (mem_of_AllXU hPfx') (b - 2 - 2 * ↑Pfx'.length)
        (rc (List.replicate rem .pO ++ [.pG] ++ [.pX]))
        (false :: false :: cells R)
        (eRL (q := 4) (x := false) rfl (by
          have hb2 : (b - 2 - 2 * ↑Pfx'.length) + 2 * ↑Pfx'.length = b - 2 := by omega
          have hlr2 : rc Pfx' ++ rc (List.replicate rem .pO ++ [.pG] ++ [.pX]) =
              rc (List.replicate rem .pO ++ [.pG] ++ [.pX] ++ Pfx') := by
            rw [← rc_append, List.append_assoc]
          rw [hb2, hlr2]
          exact hk))
    exact ev_mono (by omega) hsk
  have hTail : EvNoMark26 (N + (2 * Pfx'.length + 6))
      (KL 6 (b - 2 - 2 * ↑Pfx'.length)
        (false :: false :: true :: false :: rc (List.replicate rem .pO))
        (cells Pfx' ++ (false :: false :: cells R))) P := by
    have h5 : EvNoMark26 (N + (2 * Pfx'.length + 1) + 1 + 1 + 1 + 1 + 1)
        (KL 6 (b - 2 - 2 * ↑Pfx'.length)
          (false :: false :: true :: false :: rc (List.replicate rem .pO))
          (cells Pfx' ++ (false :: false :: cells R))) P :=
      eLL (q := 6)  (x := false) rfl <|
      eLL (q := 7)  (x := false) rfl <|
      eLR (q := 24) (x := true)  rfl <|
      eRR (q := 23) (x := false) rfl <|
      eRR (q := 3)  (x := false) rfl <|
        (by
          have hb1 : (((((b - 2 - 2 * ↑Pfx'.length) - 1) - 1) + 1) + 1) =
              b - 2 - 2 * ↑Pfx'.length := by omega
          have hlr1 : false :: true :: false :: false :: rc (List.replicate rem .pO) =
              rc (List.replicate rem .pO ++ [.pG] ++ [.pX]) := by
            rw [rc_append, rc_append]; rfl
          rw [hb1, hlr1]
          exact hSkipR)
    exact ev_mono (by omega) h5
  have hSkipL := skipL6 Pfx' hPfx' (b - 2) (false :: false :: true :: false :: rc (List.replicate rem .pO))
    (false :: false :: cells R) hTail
  have hRun : EvNoMark26 _ (KL 5 b
      (false :: true :: (rc Pfx' ++ false :: false :: true :: false :: rc (List.replicate rem .pO)))
      (cells R)) P :=
    eLL (q := 5)  (x := false) rfl <|
    eLL (q := 19) (x := true)  rfl <|
      (by
        have hb0 : b - 1 - 1 = b - 2 := by omega
        rw [hb0]; exact hSkipL)
  exact ev_mono (by omega) hRun

theorem restart_step_U_ge2 {N : Nat} (Pfx' R : List Pr) (rem : Nat) (b : Int)
    {P : Spec.Config → Prop} (hPfx' : AllXU Pfx')
    (hk : EvNoMark26 N (KL 5 (b - 2)
      (rc (List.replicate rem .pO ++ [.pG] ++ [.pX, .pU] ++ Pfx')) (cells (.pU :: R))) P) :
    EvNoMark26 (N + (4 * Pfx'.length + 16)) (KL 5 b
      (rc (List.replicate (rem + 2) .pO ++ [.pG] ++ (Pfx' ++ [.pU]))) (cells R)) P := by
  have hlr_in : rc (List.replicate (rem + 2) .pO ++ [.pG] ++ (Pfx' ++ [.pU])) =
      true :: true :: (rc Pfx' ++ rc (List.replicate (rem + 2) .pO ++ [.pG])) := by
    have ha : List.replicate (rem + 2) Pr.pO ++ [Pr.pG] ++ (Pfx' ++ [Pr.pU]) =
        (List.replicate (rem + 2) Pr.pO ++ [Pr.pG]) ++ (Pfx' ++ [Pr.pU]) := rfl
    rw [ha, rc_append, rc_snoc Pfx' Pr.pU]; rfl
  rw [hlr_in]
  have hSkipR :=
    skipR 4 (fun _ => 3) XU
      (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      Pfx' (mem_of_AllXU hPfx') (b - 2 - 2 * ↑Pfx'.length)
      (rc (List.replicate rem .pO ++ [.pG, .pX, .pU]))
      (false :: true :: cells R)
      (eRL (q := 4) (x := false) rfl (by
        have hb2 : (b - 2 - 2 * ↑Pfx'.length) + 2 * ↑Pfx'.length = b - 2 := by omega
        have hlr2 : rc Pfx' ++ rc (List.replicate rem .pO ++ [.pG, .pX, .pU]) =
            rc (List.replicate rem .pO ++ [.pG] ++ [.pX, .pU] ++ Pfx') := by
          rw [← rc_append]; simp [List.append_assoc]
        rw [hb2, hlr2]
        exact hk))
  have hMid := restart_U_consume2 rem (b - 2 - 2 * ↑Pfx'.length)
    (cells Pfx' ++ (false :: true :: cells R)) hSkipR
  have hSkipL :=
    skipL 8 (fun p => match p with | .pX => 9 | _ => 21) XU
      (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      Pfx' (mem_of_AllXU hPfx') (b - 2)
      (rc (List.replicate (rem + 2) .pO ++ [.pG]))
      (false :: true :: cells R) hMid
  have hRun : EvNoMark26 _ (KL 5 b
      (true :: true :: (rc Pfx' ++ rc (List.replicate (rem + 2) .pO ++ [.pG]))) (cells R)) P :=
    eLL (q := 5) (x := true) rfl <|
    eLL (q := 2) (x := true) rfl <|
      (by
        have hb0 : b - 1 - 1 = b - 2 := by omega
        rw [hb0]; exact hSkipL)
  exact ev_mono (by omega) hRun

theorem restart_step_U_one {N : Nat} (Pfx' R : List Pr) (b : Int)
    {P : Spec.Config → Prop} (hPfx' : AllXU Pfx')
    (hk : EvNoMark26 N (KL 5 (b - 2)
      (rc ([.pG] ++ [.pU] ++ Pfx')) (cells (.pU :: R))) P) :
    EvNoMark26 (N + (4 * Pfx'.length + 16)) (KL 5 b
      (rc (List.replicate 1 .pO ++ [.pG] ++ (Pfx' ++ [.pU]))) (cells R)) P := by
  have hlr_in : rc (List.replicate 1 .pO ++ [.pG] ++ (Pfx' ++ [.pU])) =
      true :: true :: (rc Pfx' ++ [false, false, true, false]) := by
    have ha : List.replicate 1 Pr.pO ++ [Pr.pG] ++ (Pfx' ++ [Pr.pU]) =
        (List.replicate 1 Pr.pO ++ [Pr.pG]) ++ (Pfx' ++ [Pr.pU]) := rfl
    rw [ha, rc_append, rc_snoc Pfx' Pr.pU]; rfl
  rw [hlr_in]
  have hSkipR :=
    skipR 4 (fun _ => 3) XU
      (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      Pfx' (mem_of_AllXU hPfx') (b - 2 - 2 * ↑Pfx'.length)
      (rc [.pG, .pU]) (false :: true :: cells R)
      (eRL (q := 4) (x := false) rfl (by
        have hb2 : (b - 2 - 2 * ↑Pfx'.length) + 2 * ↑Pfx'.length = b - 2 := by omega
        have hlr2 : rc Pfx' ++ rc [.pG, .pU] = rc ([.pG] ++ [.pU] ++ Pfx') := by
          rw [← rc_append]; rfl
        rw [hb2, hlr2]
        exact hk))
  have hPad : EvNoMark26 (N + 2 * Pfx'.length + 1)
      (KR 4 (b - 2 - 2 * ↑Pfx'.length) [true, true, false, false, false]
        (cells Pfx' ++ (false :: true :: cells R))) P := by
    have hrc : [true, true, false, false, false] = rc [.pG, .pU] ++ [false] := rfl
    rw [hrc, KR_padL]
    exact ev_mono (by omega) hSkipR
  have hMid : EvNoMark26 (N + 2 * Pfx'.length + 1 + 13)
      (KL 8 (b - 2 - 2 * ↑Pfx'.length) [false, false, true, false]
        (cells Pfx' ++ (false :: true :: cells R))) P := by
    have h13 : EvNoMark26 _ (KL 8 (b - 2 - 2 * ↑Pfx'.length) [false, false, true, false]
        (cells Pfx' ++ (false :: true :: cells R))) P :=
      eLL     (q := 8)  (x := false) rfl <|
      eLL     (q := 9)  (x := false) rfl <|
      eLR     (q := 24) (x := true)  rfl <|
      eRR     (q := 23) (x := true)  rfl <|
      eRL     (q := 19) (x := false) rfl <|
      eLL     (q := 7)  (x := true)  rfl <|
      eLL     (q := 6)  (x := false) rfl <|
      eLL     (q := 7)  (x := false) rfl <|
      eLR_nil (q := 24)              rfl <|
      eRR     (q := 25) (x := false) rfl <|
      eRR     (q := 3)  (x := false) rfl <|
      eRR     (q := 4)  (x := true)  rfl <|
      eRR     (q := 3)  (x := true)  rfl <|
        (by
          have hb : b - 2 - 2 * ↑Pfx'.length - 1 - 1 + 1 - 1 - 1 - 1 + 1 + 1 + 1 + 1 =
              b - 2 - 2 * ↑Pfx'.length := by omega
          rw [hb]
          exact hPad)
    exact ev_mono (by omega) h13
  have hSkipL :=
    skipL 8 (fun p => match p with | .pX => 9 | _ => 21) XU
      (by rintro p (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      Pfx' (mem_of_AllXU hPfx') (b - 2) [false, false, true, false]
      (false :: true :: cells R) hMid
  have hRun : EvNoMark26 _ (KL 5 b (true :: true :: (rc Pfx' ++ [false, false, true, false])) (cells R)) P :=
    eLL (q := 5) (x := true) rfl <|
    eLL (q := 2) (x := true) rfl <|
      (by
        have hb0 : b - 1 - 1 = b - 2 := by omega
        rw [hb0]; exact hSkipL)
  exact ev_mono (by omega) hRun

theorem restart_drain_one {N : Nat} (Pfx' : List Pr) (p : Pr) (R : List Pr) (b : Int)
    {P : Spec.Config → Prop} (hPfx' : AllXU Pfx') (hp : XU p)
    (hk : EvNoMark26 N (KL 5 (b - 2) (rc ([.pG] ++ Pfx')) (cells (p :: R))) P) :
    EvNoMark26 (N + (6 * Pfx'.length + 8)) (KL 5 b (rc ([.pG] ++ (Pfx' ++ [p]))) (cells R)) P := by
  have hfb : fb p = true := by rcases hp with rfl | rfl <;> rfl
  have hSkipR : EvNoMark26 (N + (2 * Pfx'.length + 1))
      (KR 4 (b - 2 - 2 * ↑Pfx'.length) [false, false, false]
        (cells Pfx' ++ (false :: sb p :: cells R))) P := by
    have hrc : [false, false, false] = rc [.pG] ++ [false] := rfl
    rw [hrc, KR_padL]
    have hsk := skipR 4 (fun _ => 3) XU
      (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
      Pfx' (mem_of_AllXU hPfx') (b - 2 - 2 * ↑Pfx'.length)
      (rc [.pG]) (false :: sb p :: cells R)
      (eRL (q := 4) (x := false) rfl (by
        have hb2 : (b - 2 - 2 * ↑Pfx'.length) + 2 * ↑Pfx'.length = b - 2 := by omega
        have hlr2 : rc Pfx' ++ rc [.pG] = rc ([.pG] ++ Pfx') := by rw [← rc_append]
        have hr2 : true :: sb p :: cells R = cells (p :: R) := by rw [cells_cons, hfb]
        rw [hb2, hlr2, hr2]
        exact hk))
    exact ev_mono (by omega) hsk
  rcases hp with rfl | rfl
  · -- `p = .pX`
    have hlr_in : rc ([.pG] ++ (Pfx' ++ [.pX])) = false :: true :: (rc Pfx' ++ [false, false]) := by
      rw [rc_append, rc_snoc]; rfl
    rw [hlr_in]
    have hTail : EvNoMark26 (N + (2 * Pfx'.length + 6))
        (KL 6 (b - 2 - 2 * ↑Pfx'.length) [false, false]
          (cells Pfx' ++ (false :: false :: cells R))) P := by
      have h5 : EvNoMark26 (N + (2 * Pfx'.length + 1) + 1 + 1 + 1 + 1 + 1)
          (KL 6 (b - 2 - 2 * ↑Pfx'.length) [false, false]
            (cells Pfx' ++ (false :: false :: cells R))) P :=
        eLL     (q := 6)  (x := false) rfl <|
        eLL     (q := 7)  (x := false) rfl <|
        eLR_nil (q := 24)              rfl <|
        eRR     (q := 25) (x := false) rfl <|
        eRR     (q := 3)  (x := false) rfl <|
          (by
            have hb : (((((b - 2 - 2 * ↑Pfx'.length) - 1) - 1) + 1) + 1) =
                b - 2 - 2 * ↑Pfx'.length := by omega
            rw [hb]
            exact hSkipR)
      exact ev_mono (by omega) h5
    have hSkipL := skipL6 Pfx' hPfx' (b - 2) [false, false] (false :: false :: cells R) hTail
    have hRun : EvNoMark26 _ (KL 5 b (false :: true :: (rc Pfx' ++ [false, false])) (cells R)) P :=
      eLL (q := 5)  (x := false) rfl <|
      eLL (q := 19) (x := true)  rfl <|
        (by
          have hb0 : b - 1 - 1 = b - 2 := by omega
          rw [hb0]; exact hSkipL)
    exact ev_mono (by omega) hRun
  · -- `p = .pU`
    have hlr_in : rc ([.pG] ++ (Pfx' ++ [.pU])) = true :: true :: (rc Pfx' ++ [false, false]) := by
      rw [rc_append, rc_snoc]; rfl
    rw [hlr_in]
    have hTail : EvNoMark26 (N + (2 * Pfx'.length + 6))
        (KL 8 (b - 2 - 2 * ↑Pfx'.length) [false, false]
          (cells Pfx' ++ (false :: true :: cells R))) P := by
      have h5 : EvNoMark26 (N + (2 * Pfx'.length + 1) + 1 + 1 + 1 + 1 + 1)
          (KL 8 (b - 2 - 2 * ↑Pfx'.length) [false, false]
            (cells Pfx' ++ (false :: true :: cells R))) P :=
        eLL     (q := 8)  (x := false) rfl <|
        eLL     (q := 9)  (x := false) rfl <|
        eLR_nil (q := 24)              rfl <|
        eRR     (q := 25) (x := true)  rfl <|
        eRR     (q := 3)  (x := false) rfl <|
          (by
            have hb : (((((b - 2 - 2 * ↑Pfx'.length) - 1) - 1) + 1) + 1) =
                b - 2 - 2 * ↑Pfx'.length := by omega
            rw [hb]
            exact hSkipR)
      exact ev_mono (by omega) h5
    have hSkipL :=
      skipL 8 (fun q => match q with | .pX => 9 | _ => 21) XU
        (by rintro q (rfl | rfl) <;> exact ⟨rfl, rfl⟩)
        Pfx' (mem_of_AllXU hPfx') (b - 2) [false, false] (false :: true :: cells R) hTail
    have hRun : EvNoMark26 _ (KL 5 b (true :: true :: (rc Pfx' ++ [false, false])) (cells R)) P :=
      eLL (q := 5) (x := true) rfl <|
      eLL (q := 2) (x := true) rfl <|
        (by
          have hb0 : b - 1 - 1 = b - 2 := by omega
          rw [hb0]; exact hSkipL)
    exact ev_mono (by omega) hRun

theorem restart_drain_done {N : Nat} (R : List Pr) (b : Int) {P : Spec.Config → Prop}
    (hk : EvNoMark26 N (KR 19 (b - 2) [] (false :: false :: cells R)) P) :
    EvNoMark26 (N + 1) (KL 5 b (rc [.pG]) (cells R)) P := by
  have hrc : rc [.pG] = [false, false] := rfl
  rw [hrc]
  exact eLL (q := 5) (x := false) rfl (by
    rw [KL_cons]
    have hb : (b - 1) - 1 = b - 2 := by omega
    rw [hb]
    exact hk)

/-! ## 3. Restart Drain & Generational FIFO Loop (`stair (ζ + 2)`) -/

private theorem list_snoc_cases_r {α : Type} : (xs : List α) →
    xs = [] ∨ ∃ ys y, xs = ys ++ [y]
  | [] => .inl rfl
  | x :: xs => by
    rcases list_snoc_cases_r xs with rfl | ⟨ys, y, rfl⟩
    · exact .inr ⟨[], x, rfl⟩
    · exact .inr ⟨x :: ys, y, rfl⟩

private theorem AllXU_blk (a : Nat) : AllXU (blk a) :=
  ⟨.inr rfl, AllXU_replicate_pX a⟩

private theorem AllXU_reverse : {W : List Pr} → AllXU W → AllXU W.reverse
  | [], _ => trivial
  | p :: ps, ⟨hp, hps⟩ => by
    rw [List.reverse_cons]
    exact AllXU_append (AllXU_reverse hps) ⟨hp, trivial⟩

private theorem restart_drain_aux {N L : Nat} {P : Spec.Config → Prop} :
    (m : Nat) → (Pfx R : List Pr) → (b : Int) →
    Pfx.length = m → m ≤ L → AllXU Pfx →
    EvNoMark26 N (KR 19 (b - 2 * ↑Pfx.length - 2) [] (false :: false :: cells (Pfx ++ R))) P →
    EvNoMark26 (N + m * (6 * L + 8) + 1) (KL 5 b (rc ([.pG] ++ Pfx)) (cells R)) P
  | 0, Pfx, R, b, hm, _, _, hk => by
    have hnil : Pfx = [] := List.eq_nil_of_length_eq_zero hm
    subst hnil
    simp only [List.length_nil, Int.ofNat_zero, Int.mul_zero, Int.sub_zero, List.nil_append,
               List.append_nil] at hk ⊢
    simpa using restart_drain_done R b hk
  | m + 1, Pfx, R, b, hm, hmL, hPfx, hk => by
    rcases list_snoc_cases_r Pfx with rfl | ⟨Pfx', p, rfl⟩
    · simp at hm
    · obtain ⟨hPfx', hp, _⟩ := AllXU_split hPfx
      have hlen' : Pfx'.length = m := by simp at hm; omega
      have ih := restart_drain_aux (N := N) (L := L) m Pfx' (p :: R) (b - 2) hlen'
        (Nat.le_trans (Nat.le_succ m) hmL) hPfx' (by
          have hb : (b - 2) - 2 * ↑Pfx'.length - 2 = b - 2 * ↑(Pfx' ++ [p]).length - 2 := by
            simp; omega
          have hcells : cells (Pfx' ++ p :: R) = cells ((Pfx' ++ [p]) ++ R) := by
            simp [List.append_assoc]
          rw [hb, hcells]
          exact hk)
      have hstep := restart_drain_one Pfx' p R b hPfx' hp ih
      refine ev_mono ?_ hstep
      have hmul : (m + 1) * (6 * L + 8) = m * (6 * L + 8) + (6 * L + 8) := Nat.succ_mul m _
      omega

private theorem restart_drain {N L : Nat} (Pfx R : List Pr) (b : Int) {P : Spec.Config → Prop}
    (hL : Pfx.length ≤ L) (hPfx : AllXU Pfx)
    (hk : EvNoMark26 N (KR 19 (b - 2 * ↑Pfx.length - 2) [] (false :: false :: cells (Pfx ++ R))) P) :
    EvNoMark26 (N + Pfx.length * (6 * L + 8) + 1) (KL 5 b (rc ([.pG] ++ Pfx)) (cells R)) P :=
  restart_drain_aux Pfx.length Pfx R b rfl hL hPfx hk

private theorem blk_take_add1 (a t : Nat) (ht1 : 1 ≤ t) (ht : t ≤ a) :
    (blk a).take (t + 1) = (blk a).take t ++ [.pX] := by
  unfold blk
  cases t with
  | zero => omega
  | succ t' =>
    have hle : t' + 1 ≤ a := by omega
    simp only [List.take_succ_cons]
    have h1 : (List.replicate a Pr.pX).take t' = List.replicate t' Pr.pX := by
      have : List.replicate a Pr.pX = List.replicate a Pr.pX ++ [] := by simp
      rw [this, take_replicate_append Pr.pX (m := t') (n := a) (by omega)]
    have h2 : (List.replicate a Pr.pX).take (t' + 1) = List.replicate (t' + 1) Pr.pX := by
      have : List.replicate a Pr.pX = List.replicate a Pr.pX ++ [] := by simp
      rw [this, take_replicate_append Pr.pX hle]
    rw [h1, h2, replicate_snoc]
    rfl

private theorem blk_take_full (a : Nat) : (blk a).take (a + 1) = blk a := by
  have hlen : (blk a).length = a + 1 := by unfold blk; simp
  rw [← hlen, List.take_length]

private theorem seqRange_map_succ : (s m : Nat) → (seqRange s m).map (· + 1) = seqRange (s + 1) m
  | _, 0     => rfl
  | s, m + 1 => by
    simp only [seqRange_succ, List.map_cons, seqRange_map_succ (s + 1) m]

private theorem bl_seqRange_snoc (s m : Nat) :
    bl (seqRange s m) ++ blk (s + m) = bl (seqRange s (m + 1)) := by
  rw [seqRange_snoc s m, bl_append, bl_singleton]

private theorem bl_take_eq_prefix (n t r : Nat) (ht : t ≤ n + 3)
    (hsum : (bl (seqRange 1 n)).length + (n + 2) + t = r) :
    ∀ M : Nat, r ≤ M → n + 2 ≤ M →
    (bl (seqRange 1 M)).take r = bl (seqRange 1 n) ++ blk (n + 1) ++ (blk (n + 2)).take t := by
  intro M _ hnM
  have hseq : seqRange 1 M =
      seqRange 1 n ++ [n + 1] ++ [n + 2] ++ seqRange (n + 3) (M - (n + 2)) := by
    have hM : M = (n + 2) + (M - (n + 2)) := by omega
    conv => lhs; rw [hM]
    rw [seqRange_append 1 (n + 2) (M - (n + 2))]
    have h1 : 1 + (n + 2) = n + 3 := by omega
    have h2 : 1 + (n + 1) = n + 2 := by omega
    have h0 : 1 + n = n + 1 := by omega
    rw [h1, seqRange_snoc 1 (n + 1), h2, seqRange_snoc 1 n, h0]
  rw [hseq, bl_append, bl_append, bl_append, bl_singleton, bl_singleton]
  have hU_len : (bl (seqRange 1 n) ++ blk (n + 1)).length = (bl (seqRange 1 n)).length + (n + 2) := by
    have hbl : (blk (n + 1)).length = n + 2 := by unfold blk; simp
    simp [hbl]
  have hge : (bl (seqRange 1 n) ++ blk (n + 1)).length ≤ r := by rw [hU_len]; omega
  have hassoc : bl (seqRange 1 n) ++ blk (n + 1) ++ blk (n + 2) ++ bl (seqRange (n + 3) (M - (n + 2))) =
      (bl (seqRange 1 n) ++ blk (n + 1)) ++ (blk (n + 2) ++ bl (seqRange (n + 3) (M - (n + 2)))) := by
    simp [List.append_assoc]
  rw [hassoc, take_append_of_ge _ _ hge, hU_len]
  have hsub : r - ((bl (seqRange 1 n)).length + (n + 2)) = t := by omega
  have hle_blk : t ≤ (blk (n + 2)).length := by
    have hbl : (blk (n + 2)).length = n + 3 := by unfold blk; simp
    omega
  rw [hsub, List.take_append_of_le_length hle_blk, List.append_assoc]

private theorem restart_loop_bound {N r : Nat} (h : Int) {P : Spec.Config → Prop}
    (hk_done : ∀ M : Nat, r ≤ M →
      EvNoMark26 N (KR 19 h [] (false :: false :: cells (((bl (seqRange 1 M)).take r).reverse ++ [.pU]))) P) :
    ∀ (B rem n : Nat),
      rem ≤ B →
      1 ≤ rem →
      (bl (seqRange 1 n)).length + (blk (n + 1)).length + rem = r →
      EvNoMark26 (N + (r - (bl (seqRange 1 n)).length) * (6 * r + 16) + 1)
        (KL 5 (h + 2 * ↑(r + 1 - (bl (seqRange 1 n)).length))
          (rc (List.replicate rem .pO ++ [.pG] ++ (blk (n + 1)).reverse))
          (cells ((bl (seqRange 1 n)).reverse ++ [.pU]))) P := by
  intro B
  induction B with
  | zero =>
    intro rem _ hB hrem _
    omega
  | succ B ih_B =>
    intro rem n hB hrem hlen
    let acc := bl (seqRange 1 n)
    have hblk_l : (blk (n + 1)).length = n + 2 := by unfold blk; simp
    have hacc_len : acc.length + (n + 2) + rem = r := by
      dsimp [acc]; rw [← hblk_l]; exact hlen
    have hblk_xu : AllXU (blk (n + 1)).reverse := AllXU_reverse (AllXU_blk (n + 1))
    -- Common drain closure when `rem_cur = 0` at `t` emitted glyphs of `blk (n + 2)` and `j` remaining `.pX`s
    have hDrainAt : ∀ (j t : Nat) (b_cur : Int),
        t ≤ n + 3 →
        j ≤ n + 1 →
        acc.length + (n + 2) + t = r →
        b_cur = h + 2 * ↑(r + 1 - (acc.length + (n + 1 - j + 1))) →
        EvNoMark26 (N + (r - (acc.length + (n + 1 - j + 1))) * (6 * r + 16) + 1)
          (KL 5 b_cur
            (rc (List.replicate 0 .pO ++ [.pG] ++
              (((blk (n + 2)).take t).reverse ++ List.replicate j .pX)))
            (cells (List.replicate (n + 1 - j) .pX ++ .pU :: (acc.reverse ++ [.pU])))) P := by
      intro j t b_cur ht hn_j hsum hb_cur
      let Pfx := ((blk (n + 2)).take t).reverse ++ List.replicate j .pX
      let R := List.replicate (n + 1 - j) .pX ++ .pU :: (acc.reverse ++ [.pU])
      have hPfx_xu : AllXU Pfx :=
        AllXU_append (AllXU_reverse (AllXU_take (AllXU_blk (n + 2)))) (AllXU_replicate_pX j)
      have hPfx_len : Pfx.length = t + j := by
        dsimp [Pfx]
        have htk : ((blk (n + 2)).take t).length = t := by
          rw [List.length_take]
          have : (blk (n + 2)).length = n + 3 := by unfold blk; simp
          omega
        simp [htk]
      have hPfx_le : Pfx.length ≤ r := by omega
      have hPfx_R : Pfx ++ R =
          ((bl (seqRange 1 (max r (n + 2)))).take r).reverse ++ [.pU] := by
        have htake := bl_take_eq_prefix n t r ht hsum (max r (n + 2))
          (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        rw [htake]
        have hblk_rev : (blk (n + 1)).reverse = List.replicate (n + 1) .pX ++ [.pU] := by
          unfold blk; simp [List.reverse_cons]
        have hj_add : j + (n + 1 - j) = n + 1 := by omega
        dsimp [Pfx, R, acc]
        simp only [List.reverse_append, hblk_rev, List.append_assoc]
        rw [← List.append_assoc (List.replicate j Pr.pX), replicate_add_eq j (n + 1 - j) Pr.pX, hj_add]
        simp
      have hDrain := restart_drain (N := N) (L := r) Pfx R b_cur hPfx_le hPfx_xu (by
        have hb_end : b_cur - 2 * ↑Pfx.length - 2 = h := by
          rw [hb_cur, hPfx_len]; omega
        rw [hb_end, hPfx_R]
        exact hk_done (max r (n + 2)) (Nat.le_max_left _ _))
      have hlen_rem : Pfx.length = r - (acc.length + (n + 1 - j + 1)) := by
        rw [hPfx_len]; omega
      rw [← hlen_rem]
      have hDrain' : EvNoMark26 (N + Pfx.length * (6 * r + 8) + 1)
          (KL 5 b_cur
            (rc (List.replicate 0 .pO ++ [.pG] ++
              (((blk (n + 2)).take t).reverse ++ List.replicate j .pX)))
            (cells (List.replicate (n + 1 - j) .pX ++ .pU :: (acc.reverse ++ [.pU])))) P := by
        have hrc_eq : [.pG] ++ Pfx =
            List.replicate 0 Pr.pO ++ [Pr.pG] ++
              ((List.take t (blk (n + 2))).reverse ++ List.replicate j Pr.pX) := by
          simp [Pfx]
        rw [← hrc_eq]
        exact hDrain
      refine ev_mono ?_ hDrain'
      have hmul : Pfx.length * (6 * r + 8) ≤ Pfx.length * (6 * r + 16) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    -- Inner loop across the `j` remaining `.pX`s of `(blk (n + 1)).reverse`
    have hXloop : ∀ (j t : Nat) (b_cur : Int) (rem_cur : Nat),
        t = (n + 1 - j) + 2 →
        j ≤ n + 1 →
        acc.length + (n + 2) + t + rem_cur = r →
        b_cur = h + 2 * ↑(r + 1 - (acc.length + (n + 1 - j + 1))) →
        EvNoMark26 (N + (r - (acc.length + (n + 1 - j + 1))) * (6 * r + 16) + 1)
          (KL 5 b_cur
            (rc (List.replicate rem_cur .pO ++ [.pG] ++
              (((blk (n + 2)).take t).reverse ++ List.replicate j .pX)))
            (cells (List.replicate (n + 1 - j) .pX ++ .pU :: (acc.reverse ++ [.pU])))) P := by
      intro j
      induction j with
      | zero =>
        intro t b_cur rem_cur ht _ hsum hb_cur
        have ht_eq : t = n + 3 := by omega
        subst ht_eq
        rcases Nat.eq_zero_or_pos rem_cur with rfl | hrem_pos
        · exact hDrainAt 0 (n + 3) b_cur (by omega) (by omega) (by omega) hb_cur
        · have htake_full : (blk (n + 2)).take (n + 3) = blk (n + 2) := blk_take_full (n + 2)
          rw [htake_full]
          simp only [List.replicate_zero, List.append_nil]
          have hacc1_eq : acc ++ blk (n + 1) = bl (seqRange 1 (n + 1)) := by
            dsimp [acc]
            have h1n : 1 + n = n + 1 := by omega
            rw [← h1n]
            exact bl_seqRange_snoc 1 n
          have hR_eq : List.replicate (n + 1 - 0) Pr.pX ++ Pr.pU :: (acc.reverse ++ [Pr.pU]) =
              (bl (seqRange 1 (n + 1))).reverse ++ [Pr.pU] := by
            rw [← hacc1_eq, List.reverse_append]
            have hblk_rev : (blk (n + 1)).reverse = List.replicate (n + 1) Pr.pX ++ [Pr.pU] := by
              unfold blk; simp [List.reverse_cons]
            rw [hblk_rev]
            simp [List.append_assoc]
          have hacc1_len : (bl (seqRange 1 (n + 1))).length = acc.length + (n + 1 - 0 + 1) := by
            rw [← hacc1_eq, List.length_append, hblk_l]
            omega
          have hrem_le : rem_cur ≤ B := by omega
          have hblk2_len : (blk (n + 2)).length = n + 3 := by unfold blk; simp
          have ih := ih_B rem_cur (n + 1) hrem_le hrem_pos (by rw [hacc1_len, hblk2_len]; omega)
          rw [hR_eq, hb_cur, ← hacc1_len]
          exact ih
      | succ j ih_j =>
        intro t b_cur rem_cur ht hle hsum hb_cur
        rcases rem_cur with _ | rem'
        · exact hDrainAt (j + 1) t b_cur (by omega) hle (by omega) hb_cur
        · let Pfx' := ((blk (n + 2)).take t).reverse ++ List.replicate j Pr.pX
          let R_cur := List.replicate (n + 1 - (j + 1)) Pr.pX ++ Pr.pU :: (acc.reverse ++ [Pr.pU])
          have hPfx'_xu : AllXU Pfx' :=
            AllXU_append (AllXU_reverse (AllXU_take (AllXU_blk (n + 2)))) (AllXU_replicate_pX j)
          have hPfx'_len : Pfx'.length = n + 2 := by
            dsimp [Pfx']
            have htk : ((blk (n + 2)).take t).length = t := by
              rw [List.length_take]
              have : (blk (n + 2)).length = n + 3 := by unfold blk; simp
              omega
            simp [htk]; omega
          have ih := ih_j (t + 1) (b_cur - 2) rem' (by omega) (by omega) (by omega) (by rw [hb_cur]; omega)
          have hR_next : List.replicate (n + 1 - j) Pr.pX ++ Pr.pU :: (acc.reverse ++ [Pr.pU]) =
              Pr.pX :: R_cur := by
            have hsub : n + 1 - j = (n + 1 - (j + 1)) + 1 := by omega
            rw [hsub, List.replicate_succ]; rfl
          have hPfx_next : ((blk (n + 2)).take (t + 1)).reverse ++ List.replicate j Pr.pX =
              [.pX] ++ Pfx' := by
            rw [blk_take_add1 (n + 2) t (by omega) (by omega), List.reverse_append]
            simp [Pfx']
          rw [hR_next, hPfx_next] at ih
          have hstep := restart_step_X Pfx' R_cur rem' b_cur hPfx'_xu
            (by simpa [List.append_assoc] using ih)
          have hrew_pfx : Pfx' ++ [Pr.pX] = ((blk (n + 2)).take t).reverse ++ List.replicate (j + 1) Pr.pX := by
            dsimp [Pfx']
            rw [replicate_snoc j Pr.pX, List.append_assoc]
          rw [hrew_pfx] at hstep
          have hstep_le : 6 * Pfx'.length + 8 ≤ 6 * r + 16 := by omega
          refine ev_mono ?_ hstep
          have hidx_eq : r - (acc.length + (n + 1 - (j + 1) + 1)) =
              (r - (acc.length + (n + 1 - j + 1))) + 1 := by omega
          rw [hidx_eq, Nat.add_mul, Nat.one_mul]
          omega
    -- Now dispatch on `rem = 1` vs `2 ≤ rem` for the `.pU` at the right end of `(blk (n + 1)).reverse`
    have hblk_rev_eq : (blk (n + 1)).reverse = List.replicate (n + 1) .pX ++ [.pU] := by
      unfold blk; simp [List.reverse_cons]
    have hrep_xu : AllXU (List.replicate (n + 1) .pX) := AllXU_replicate_pX (n + 1)
    rcases rem with _ | _ | rem'
    · omega
    · -- `rem = 1`
      have hdrain1 := hDrainAt (n + 1) 1 (h + 2 * ↑(r + 1 - (acc.length + 1)))
        (by omega) (Nat.le_refl _) (by omega) (by simp)
      have hstep := restart_step_U_one (List.replicate (n + 1) .pX) (acc.reverse ++ [.pU])
        (h + 2 * ↑(r + 1 - acc.length)) hrep_xu (by
          have hb_sub : h + 2 * ↑(r + 1 - acc.length) - 2 =
              h + 2 * ↑(r + 1 - (acc.length + 1)) := by omega
          have htake1 : (blk (n + 2)).take 1 = [.pU] := rfl
          have hsub0 : n + 1 - (n + 1) = 0 := Nat.sub_self _
          rw [htake1, hsub0] at hdrain1
          simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at hdrain1
          rw [hb_sub]
          exact hdrain1)
      rw [← hblk_rev_eq] at hstep
      have hstep_le : 4 * (n + 1) + 16 ≤ 6 * r + 16 := by omega
      refine ev_mono ?_ hstep
      have hidx_eq : r - acc.length = (r - (acc.length + 1)) + 1 := by omega
      rw [hidx_eq, Nat.add_mul, Nat.one_mul]
      simp only [List.length_replicate]
      omega
    · -- `rem = rem' + 2`
      have hloop2 := hXloop (n + 1) 2 (h + 2 * ↑(r + 1 - (acc.length + 1))) rem'
        (by simp) (Nat.le_refl _) (by omega) (by simp)
      have hstep := restart_step_U_ge2 (List.replicate (n + 1) .pX) (acc.reverse ++ [.pU])
        rem' (h + 2 * ↑(r + 1 - acc.length)) hrep_xu (by
          have hb_sub : h + 2 * ↑(r + 1 - acc.length) - 2 =
              h + 2 * ↑(r + 1 - (acc.length + 1)) := by omega
          have htake2 : (blk (n + 2)).take 2 = [.pU, .pX] := rfl
          have hsub0 : n + 1 - (n + 1) = 0 := Nat.sub_self _
          rw [htake2, hsub0] at hloop2
          simp only [List.replicate_zero, List.nil_append, Nat.zero_add] at hloop2
          rw [hb_sub]
          simpa [List.append_assoc] using hloop2)
      rw [← hblk_rev_eq] at hstep
      have hstep_le : 4 * (n + 1) + 16 ≤ 6 * r + 16 := by omega
      refine ev_mono ?_ hstep
      have hidx_eq : r - acc.length = (r - (acc.length + 1)) + 1 := by omega
      rw [hidx_eq, Nat.add_mul, Nat.one_mul]
      simp only [List.length_replicate]
      omega

private theorem restart_loop_aux {N r : Nat} (h : Int) {P : Spec.Config → Prop}
    (hk_done : ∀ M : Nat, r ≤ M →
      EvNoMark26 N (KR 19 h [] (false :: false :: cells (((bl (seqRange 1 M)).take r).reverse ++ [.pU]))) P)
    (rem n : Nat) (hrem : 1 ≤ rem)
    (hlen : (bl (seqRange 1 n)).length + (blk (n + 1)).length + rem = r) :
    EvNoMark26 (N + (r - (bl (seqRange 1 n)).length) * (6 * r + 16) + 1)
      (KL 5 (h + 2 * ↑(r + 1 - (bl (seqRange 1 n)).length))
        (rc (List.replicate rem .pO ++ [.pG] ++ (blk (n + 1)).reverse))
        (cells ((bl (seqRange 1 n)).reverse ++ [.pU]))) P :=
  restart_loop_bound h hk_done rem rem n (Nat.le_refl rem) hrem hlen

private theorem encSeq26_stair (r : Nat) (hr : 1 ≤ r) :
    encSeq26 ([0, 0] ++ Stair26.stair r) =
      cells (((bl (seqRange 1 r)).take r).reverse ++ [.pU]) := by
  unfold encSeq26
  have hrev : ([0, 0] ++ Stair26.stair r).reverse = (Stair26.stair r).reverse ++ [0, 0] := by
    rw [List.reverse_append]; rfl
  rw [hrev, pw_append_blocksG _ [0, 0] (by simp)]
  have hpw00 : pw [0, 0] = [.pU] := rfl
  have hblocks : blocksG (Stair26.stair r).reverse = (bl (Stair26.stair r)).reverse := by
    apply reverse_inj
    rw [rev_blocksG, List.reverse_reverse, List.reverse_reverse]
  have hbl_stair : bl (Stair26.stair r) = (bl (seqRange 1 r)).take r := by
    unfold Stair26.stair
    have hlt : r - 1 < r := by omega
    rw [truncStream_bl_spec (fun idx => idx + 1) 0 (r - 1) r hlt]
    rw [seqRange_map_succ 0 r]
    have hadd : r - 1 + 1 = r := by omega
    rw [hadd]
  rw [hpw00, hblocks, hbl_stair]

private theorem length_le_bl_seqRange : (s m : Nat) → m ≤ (bl (seqRange s m)).length
  | _, 0     => Nat.zero_le _
  | s, m + 1 => by
    simp only [seqRange_succ, bl_cons, List.length_append]
    have hblk : 1 ≤ (blk s).length := by unfold blk; simp
    have ih := length_le_bl_seqRange (s + 1) m
    omega

/-! ## 4. Main All-Zero Restart Theorem (`m26_restart`) -/

theorem m26_restart (ζ : Nat) (h : Int) (hζ : 1 ≤ ζ) :
    ∃ dt : Nat,
      1 ≤ dt ∧
      dt ≤ C_rest26 * (ζ + 5) ^ deg_rest26 ∧
      runFrom M26 dt (D26 (List.replicate ζ 0) h) =
        D26 (Stair26.stair (ζ + 2)) h ∧
      ∃ i : Nat, i < dt ∧
        (runFrom M26 i (D26 (List.replicate ζ 0) h)).state = some qMark26 ∧
        (runFrom M26 i (D26 (List.replicate ζ 0) h)).tape
          (runFrom M26 i (D26 (List.replicate ζ 0) h)).head = symMark26 := by
  let r := ζ + 2
  let target := D26 (Stair26.stair r) h
  -- Phase A: opening (`10`) + collector (`2 * ζ + 2`) to `KR 22 (h + 2 * ↑r)`
  have hPre_ev : EvNoMark26 (2 * ζ + 12) (D26 (List.replicate ζ 0) h)
      (· = KR 22 (h + 2 * ↑r) (rc (List.replicate r .pO)) []) := by
    unfold D26
    rw [DSeq26_eq_KR, encSeq26_allZero ζ]
    have hcells : List.replicate (2 * ζ + 2) true = cells (List.replicate (ζ + 1) .pU) := by
      rw [cells_replicate_pU]
      have h2 : 2 * (ζ + 1) = 2 * ζ + 2 := by omega
      rw [h2]
    rw [hcells]
    have hU : EvNoMark26 (0 + 2 * (ζ + 1))
        (KR 22 (h + 2) (rc (List.replicate 1 .pO) ++ []) (cells (List.replicate (ζ + 1) .pU) ++ []))
        (· = KR 22 (h + 2 * ↑r) (rc (List.replicate r .pO)) []) :=
      uloop (N := 0) (ζ + 1) 1 (h + 2) [] [] (by
        apply ev_done
        have hb : (h + 2) + 2 * ↑(ζ + 1) = h + 2 * ↑r := by dsimp [r]; omega
        have h1z : 1 + (ζ + 1) = r := by dsimp [r]; omega
        rw [hb, h1z, List.append_nil])
    have hOpen := opening h (cells (List.replicate (ζ + 1) .pU)) (by
      have hrc1 : rc (List.replicate 1 .pO) ++ [] = rc [.pO] := by simp
      rw [← hrc1, ← List.append_nil (cells (List.replicate (ζ + 1) .pU))]
      exact hU)
    refine ev_mono (by omega) hOpen
  rcases hPre_ev with ⟨cPre, dt1, hdt1_le, hs1, rfl⟩
  have hdt1_eq : runFrom M26 dt1 (D26 (List.replicate ζ 0) h) =
      KR 22 (h + 2 * ↑r) (rc (List.replicate r .pO)) [] := hs1.1
  -- Phase B: terminal author (`7` raw steps, hitting `(qMark26, symMark26)` at step `1`)
  obtain ⟨hAuth_run, hMark_st, hMark_tp⟩ := terminal_author_raw r h
  rw [← hdt1_eq] at hAuth_run hMark_st hMark_tp
  -- Phase C: initial U-step (`14`) + generational FIFO loop + drain to `target`
  have hPost_ev : EvNoMark26 (r * (6 * r + 16) + 15)
      (KL 8 (h + 2 * ↑(r + 1)) (rc (List.replicate r .pO ++ [.pG])) (cells [.pO]))
      (· = target) := by
    have hLoop := restart_loop_aux (N := 0) (r := r) h (P := (· = target)) (fun M hM => by
      apply ev_done
      dsimp [target, D26]
      have hEncSt : encSeq26 (0 :: 0 :: Stair26.stair r) =
          cells (((bl (seqRange 1 r)).take r).reverse ++ [.pU]) :=
        encSeq26_stair r (by dsimp [r]; omega)
      rw [DSeq26_eq_KR, hEncSt]
      have hseq : seqRange 1 M = seqRange 1 r ++ seqRange (1 + r) (M - r) := by
        have hsum : r + (M - r) = M := by omega
        conv => lhs; rw [← hsum]
        exact seqRange_append 1 r (M - r)
      have hlen_bl : r ≤ (bl (seqRange 1 r)).length := length_le_bl_seqRange 1 r
      rw [hseq, bl_append, List.take_append_of_le_length hlen_bl])
      ζ 0 hζ (by
        have h0 : bl (seqRange 1 0) = [] := rfl
        have h1 : (blk 1).length = 2 := by unfold blk; simp
        rw [h0, List.length_nil, h1]
        dsimp [r]; omega)
    have h0 : bl (seqRange 1 0) = [] := rfl
    rw [h0, List.length_nil, Nat.zero_add, Nat.sub_zero] at hLoop
    simp only [List.reverse_nil, List.nil_append] at hLoop
    have hInit := restart_init_U ζ h (by
      have hr3 : ζ + 3 = r + 1 := rfl
      have hsub1 : r + 1 - 0 = r + 1 := Nat.sub_zero _
      have hblk1_rev : (blk (0 + 1)).reverse = [.pX, .pU] := rfl
      rw [hr3]
      rw [hsub1, hblk1_rev] at hLoop
      exact hLoop)
    have hr3 : ζ + 3 = r + 1 := rfl
    have hr2 : ζ + 2 = r := rfl
    rw [hr3, hr2] at hInit
    exact ev_mono (by omega) hInit
  rcases hPost_ev with ⟨cPost, dt2, hdt2_le, hs2, rfl⟩
  have hdt2_eq : runFrom M26 dt2
      (KL 8 (h + 2 * ↑(r + 1)) (rc (List.replicate r .pO ++ [.pG])) (cells [.pO])) = target := hs2.1
  let dt := dt1 + 7 + dt2
  have hrun_tot : runFrom M26 dt (D26 (List.replicate ζ 0) h) = target := by
    dsimp [dt]
    rw [runFrom_add, runFrom_add, hAuth_run, hdt2_eq]
  have hdt_pos : 1 ≤ dt := by dsimp [dt]; omega
  have hdt_ub : dt ≤ C_rest26 * (ζ + 5) ^ deg_rest26 := by
    dsimp [dt, C_rest26, deg_rest26]
    have hpow : (ζ + 5) ^ 2 = (ζ + 5) * (ζ + 5) := Nat.pow_two _
    rw [hpow]
    have hdist : (ζ + 5) * (6 * (ζ + 5) + 16) = 6 * ((ζ + 5) * (ζ + 5)) + 16 * (ζ + 5) := by
      rw [Nat.mul_add, ← Nat.mul_assoc (ζ + 5) 6 (ζ + 5), Nat.mul_comm (ζ + 5) 6,
          Nat.mul_assoc 6 (ζ + 5) (ζ + 5), Nat.mul_comm (ζ + 5) 16]
    have hr_bound : r * (6 * r + 16) ≤ 6 * ((ζ + 5) * (ζ + 5)) + 16 * (ζ + 5) := by
      rw [← hdist]
      exact Nat.mul_le_mul (by dsimp [r]; omega) (by dsimp [r]; omega)
    have hsq : 6 * (ζ + 5) ≤ (ζ + 5) * (ζ + 5) :=
      Nat.mul_le_mul_right (ζ + 5) (by omega)
    have hlin : 16 * (ζ + 5) ≤ 3 * ((ζ + 5) * (ζ + 5)) := by omega
    have hconst : 2 * ζ + 34 ≤ (ζ + 5) * (ζ + 5) := by omega
    omega
  refine ⟨dt, hdt_pos, hdt_ub, hrun_tot, dt1 + 1, by dsimp [dt]; omega, ?_, ?_⟩
  · rw [runFrom_add]; exact hMark_st
  · rw [runFrom_add]; exact hMark_tp

end BeeperPA.Machine26Stair
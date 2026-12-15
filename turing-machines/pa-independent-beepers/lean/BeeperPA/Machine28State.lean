import BeeperPA.EngineMain
import BeeperPA.SharedBridge
import BeeperPA.Machine28_27.PosCycle

/-!
# Public 28-State Designated-Beep Machine Certificate (`M28`)

Consolidates and exports (in `namespace BeeperPA.Machine28State`):
1. **Exact `.tm` Binding & Totality**:
   - `machine28Tm : String`, `M28 : Spec.Machine`, `qBeep28 : Nat := 27`
   - `parse_machine28 : Spec.parseMachine machine28Tm = some M28`
   - `m28_entry : M28.entry = 13`, `m28_numStates : M28.table.length = 28`
   - `m28_isTotal : SharedBridge.IsTotalMachine M28`
2. **Physical Simulation Theorems**:
   - `m28_bootstrap`: 4-step quiet bootstrap to `D28 [] (-2)`
   - `m28_restart`: 3-beep all-zero restart in `≤ 20 * (ζ + 3)^2` steps
   - `m28_positive`: quiet positive cycle via shared `pos_cycle_general` (`A = [1]`)
   - `m28_ones_lower_bound`: `2 * ζ + 3 ≤ t` physical time lower bound
3. **Padded-Worm Simulation & First-Order PA Independence**:
   - `sim28 : Worm.SimulatesPaddedWorm M28 qBeep28`
   - `m28_beeps_infinitely_often`, `m28_beeps_infinitely_many_times`
   - `m28_pa_not_derives_infinitely_often`, `m28_pa_not_derives_infinitely_many_times`
   - `m28_pa_independent_infinitely_often`, `m28_pa_independent_infinitely_many_times`
   - `m28_shared_not_eventuallySilent`
-/

set_option autoImplicit false

namespace BeeperPA.Machine28State

open BeeperPA
open BeeperPA.Machine28_27

/-! ## 1. Re-exported Literal Binding & Totality -/

abbrev machine28Tm : String := Machine28_27.machine28Tm
abbrev M28 : Spec.Machine := Machine28_27.M28
abbrev qBeep28 : Nat := Machine28_27.qBeep28

theorem parse_machine28 : Spec.parseMachine machine28Tm = some M28 :=
  Machine28_27.parse_machine28

theorem m28_entry : M28.entry = 13 := rfl
theorem m28_numStates : M28.table.length = 28 := rfl

private def checkTotalRow (n : Nat) (row : Spec.Trans × Spec.Trans) : Bool :=
  match row.1.next, row.2.next with
  | some q0, some q1 => decide (q0 < n) && decide (q1 < n)
  | _, _ => false

private theorem all_getElem {α : Type} (p : α → Bool) :
    (L : List α) → L.all p = true → (i : Nat) → (hi : i < L.length) → p (L[i]'hi) = true
  | [], _, _, hi => nomatch hi
  | _ :: _, hall, 0, _ => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact hall.1
  | _ :: xs, hall, i + 1, hi => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact all_getElem p xs hall.2 i (Nat.lt_of_succ_lt_succ hi)

private theorem isTotal_of_check (M : Spec.Machine)
    (hent : M.entry < M.table.length)
    (htbl : M.table.all (checkTotalRow M.table.length) = true) :
    SharedBridge.IsTotalMachine M := by
  refine ⟨hent, fun i => ?_⟩
  have hall := all_getElem (checkTotalRow M.table.length) M.table htbl i.val i.isLt
  unfold checkTotalRow at hall
  cases h0 : (M.table[i.val]'i.isLt).1.next with
  | none => simp [h0] at hall
  | some q0 =>
    cases h1 : (M.table[i.val]'i.isLt).2.next with
    | none => simp [h0, h1] at hall
    | some q1 =>
      simp only [h0, h1, Bool.and_eq_true, decide_eq_true_eq] at hall
      exact ⟨⟨q0, hall.1, rfl⟩, ⟨q1, hall.2, rfl⟩⟩

theorem m28_isTotal : SharedBridge.IsTotalMachine M28 :=
  isTotal_of_check M28 (by decide) (by decide)

/-! ## 2. Theorem A: Blank Bootstrap (`m28_bootstrap`) -/

private theorem KR_nilR (q : Nat) (b : Int) (lr : List Bool) :
    KR q b lr [] = KR q b lr [false] :=
  (KR_padR q b lr []).symm

private theorem KR_nilR2 (q : Nat) (b : Int) (lr : List Bool) :
    KR q b lr [] = KR q b lr [false, false] := by
  rw [KR_nilR, ← KR_padR q b lr [false]]; rfl

private theorem KL_nilL (q : Nat) (b : Int) (r : List Bool) :
    KL q b [] r = KL q b [false] r :=
  (KL_padL q b [] r).symm

private theorem boot_step0 : Spec.run M28 0 = KR 13 0 [] [] :=
  initConfig_eq_KR M28 m28_entry

private theorem boot_step1 : Spec.run M28 1 = KR 7 1 [true] [] := by
  rw [Spec.run.eq_2, boot_step0, KR_nilR]
  exact step_KR_R M28 rfl

private theorem boot_step2 : Spec.run M28 2 = KL 8 1 [true] [true] := by
  rw [Spec.run.eq_2, boot_step1, KR_nilR]
  exact step_KR_L M28 rfl

private theorem boot_step3 : Spec.run M28 3 = KL 5 0 [] [true, true] := by
  rw [Spec.run.eq_2, boot_step2]
  exact step_KL_L M28 rfl

private theorem boot_step4 : Spec.run M28 4 = D28 [] (-2) := by
  rw [Spec.run.eq_2, boot_step3, KL_nilL]
  rw [step_KL_L M28 (q := 5) (q' := 14) (b := 0) (lr := []) (r := [true, true]) (x := false) (w := true) rfl]
  have hb0 : (0 : Int) - 1 = -1 := by omega
  rw [hb0, KL_nilL, ← KL_padR 14 (-1) [false] [true, true, true], KL_cons]
  have hb1 : (-1 : Int) - 1 = -2 := by omega
  rw [hb1]
  unfold D28
  rw [DSeq_eq_KR]
  rfl

theorem m28_bootstrap :
    Spec.run M28 4 = D28 [] (-2) ∧
    ∀ t : Nat, t < 4 → ¬ Spec.BeepAt M28 qBeep28 t := by
  refine ⟨boot_step4, ?_⟩
  intro t ht
  unfold Spec.BeepAt
  match t, ht with
  | 0, _ => rw [boot_step1]; decide
  | 1, _ => rw [boot_step2]; decide
  | 2, _ => rw [boot_step3]; decide
  | 3, _ => rw [boot_step4]; decide

/-! ## 3. Theorem B: All-Zero Restart (`m28_restart`) -/

def C_rest28 : Nat := 20
def deg_rest28 : Nat := 2

private theorem rebase_pO_eq_pX : (z : Nat) →
    (false :: rc (List.replicate z .pO)) ++ [false] =
    rc (List.replicate z .pX) ++ [false, false]
  | 0     => rfl
  | z + 1 => by
    rw [rc_replicate_snoc z .pO, rc_replicate_snoc z .pX]
    dsimp only [fb, sb]
    have ih := rebase_pO_eq_pX z
    change false :: true :: ((false :: rc (List.replicate z .pO)) ++ [false]) =
      false :: true :: rc (List.replicate z .pX) ++ [false, false]
    rw [ih]
    rfl

private theorem runFrom_scanL11_pX : (z : Nat) → (x : Int) → (lr r : List Bool) →
    runFrom M28 (2 * z) (KL 11 x (rc (List.replicate z .pX) ++ lr) r) =
    KL 11 (x - 2 * ↑z) lr (cells (List.replicate z .pX) ++ r)
  | 0, _, _, _ => by simp
  | z + 1, x, lr, r => by
    have h2 : 2 * (z + 1) = 2 + 2 * z := by omega
    have hrc : rc (List.replicate (z + 1) Pr.pX) ++ lr =
        false :: true :: (rc (List.replicate z Pr.pX) ++ lr) := by
      rw [rc_replicate_snoc]; rfl
    rw [h2, runFrom_add, hrc]
    simp only [runFrom_succ, runFrom_zero]
    rw [step_KL_L M28 rfl, step_KL_L M28 rfl]
    rw [runFrom_scanL11_pX z (x - 1 - 1) lr (true :: false :: r)]
    have hx : (x - 1 - 1) - 2 * ↑z = x - 2 * ↑(z + 1) := by omega
    have hr : cells (List.replicate z .pX) ++ (true :: false :: r) =
        cells (List.replicate (z + 1) .pX) ++ r := by
      rw [replicate_snoc z Pr.pX]
      simp [cells_append, fb, sb]
    rw [hx, hr]

private theorem restart_rebase_28 (z : Nat) (h : Int) :
    let start := KR 16 (h + 2 * ↑z + 3) ([true, true, false, false] ++ rc (List.replicate z .pO)) []
    runFrom M28 (2 * z + 17) start =
      KR 7 (h - 2) [true] (cells ([.pU] ++ List.replicate z .pX ++ [.pU, mark .pU, .pX])) ∧
    (runFrom M28 1 start).state = some qBeep28 := by
  intro start
  let x : Int := h + 2 * ↑z
  let cO := rc (List.replicate z .pO)
  have hstart : start = KR 16 (x + 3) ([true, true, false, false] ++ cO) [] := rfl
  have hs1 : Spec.step M28 start = KL 27 (x + 3) ([true, true, false, false] ++ cO) [true] := by
    rw [hstart, KR_nilR]
    exact step_KR_L M28 rfl
  refine ⟨?_, ?_⟩
  · have hsplit1 : 2 * z + 17 = 12 + (2 * z + 5) := by omega
    rw [hsplit1, runFrom_add]
    have h12 : runFrom M28 12 start = KL 11 x (false :: cO) (cells [.pU, mark .pU, .pX]) := by
      change runFrom M28 11 (Spec.step M28 start) = _
      rw [hs1]
      dsimp only [List.cons_append, runFrom]
      rw [step_KL_L M28 rfl]
      rw [step_KL_L M28 rfl]
      rw [step_KL_R M28 rfl]
      rw [step_KR_R M28 rfl]
      rw [step_KR_R M28 rfl]
      rw [step_KR_R M28 rfl]
      have hx4 : ((x + 3 - 1 - 1) + 1 + 1 + 1) = x + 4 := by omega
      rw [hx4, KR_nilR2]
      rw [step_KR_L M28 rfl]
      rw [step_KL_L M28 rfl]
      rw [step_KL_L M28 rfl]
      rw [step_KL_L M28 rfl]
      rw [step_KL_L M28 rfl]
      have hx0 : ((((x + 4) - 1) - 1) - 1) - 1 = x := by omega
      rw [hx0]
      rfl
    rw [h12, runFrom_add]
    rw [← KL_padL 11 x (false :: cO)]
    dsimp only [cO]
    rw [rebase_pO_eq_pX z]
    rw [runFrom_scanL11_pX z x [false, false] (cells [.pU, mark .pU, .pX])]
    have hxh : x - 2 * ↑z = h := by dsimp only [x]; omega
    rw [hxh]
    dsimp only [runFrom]
    rw [step_KL_L M28 rfl]
    rw [step_KL_R M28 rfl]
    rw [step_KR_L M28 rfl]
    rw [step_KL_L M28 rfl]
    rw [KL_nilL]
    rw [step_KL_R M28 rfl]
    have hb_end : (h - 1) - 1 = h - 2 := by omega
    rw [hb_end]
    simp [cells_append, mark, fb, sb]
  · simp [runFrom, hs1, KL, qBeep28, Machine28_27.qBeep28]

private theorem encSeq_restart_in_28 (ζ : Nat) :
    encSeq ([1, 0] ++ List.replicate ζ 0) =
    cells (List.replicate (ζ + 1) .pU) ++ [true, false] := by
  unfold encSeq
  have hrev : ([1, 0] ++ List.replicate ζ 0).reverse = List.replicate (ζ + 1) 0 ++ [1] := by
    rw [List.reverse_append, List.reverse_replicate]
    change List.replicate ζ 0 ++ [0, 1] = List.replicate (ζ + 1) 0 ++ [1]
    rw [replicate_snoc, List.append_assoc]; rfl
  rw [hrev, pw_replicate_zero_append (ζ + 1) (T := [1]) (by simp), pw_singleton, cells_append]
  rfl

private theorem encSeq_restart_out_28 (ζ : Nat) :
    encSeq ([1, 0] ++ ([ζ + 1] ++ List.replicate (ζ + 3) 0)) =
    cells (List.replicate (ζ + 2) .pU ++ ([.pU] ++ List.replicate (ζ + 1) .pX ++ [.pU]) ++
      .pU :: [.pX]) := by
  unfold encSeq
  have hrev : ([1, 0] ++ ([ζ + 1] ++ List.replicate (ζ + 3) 0)).reverse =
      List.replicate (ζ + 3) 0 ++ [ζ + 1, 0, 1] := by
    simp [List.reverse_replicate, List.append_assoc]
  rw [hrev, pw_replicate_zero_append (ζ + 3) (T := [ζ + 1, 0, 1]) (by simp)]
  rw [pw_cons_ne (ζ + 1) (T := [0, 1]) (by simp)]
  rw [pw_cons_ne 0 (T := [1]) (by simp), pw_singleton]
  have hrep : List.replicate (ζ + 3) Pr.pU = List.replicate (ζ + 2) Pr.pU ++ [Pr.pU] :=
    replicate_snoc (ζ + 2) Pr.pU
  rw [hrep]
  simp [List.append_assoc]

theorem m28_restart (ζ : Nat) (h : Int) :
    ∃ dt : Nat, ∃ h' : Int,
      1 ≤ dt ∧
      dt ≤ C_rest28 * (ζ + 3) ^ deg_rest28 ∧
      h' = h - 2 * ↑(ζ + 1) - 5 ∧
      runFrom M28 dt (D28 (List.replicate ζ 0) h) =
        D28 ([ζ + 1] ++ List.replicate (ζ + 3) 0) h' ∧
      (∃ i : Nat, i < dt ∧
        (runFrom M28 (i + 1) (D28 (List.replicate ζ 0) h)).state = some qBeep28) := by
  let z := ζ + 1
  let start16 := KR 16 (h + 2 * ↑z + 3) ([true, true, false, false] ++ rc (List.replicate z .pO)) []
  have hpre : EvPos M28 (6 * z + 3) (D28 (List.replicate ζ 0) h) (· = start16) := by
    unfold D28
    rw [DSeq_eq_KR, encSeq_restart_in_28]
    rw [← KR_padL 14 h []]
    have hlr0 : ([false] : List Bool) = false :: rc (List.replicate 0 .pO) ++ [] := rfl
    rw [hlr0]
    have h1 := head_first posCompatible_m28 (P := (· = start16)) (h + 2 * ↑z)
      (rc (List.replicate z .pO)) [] (ev_done rfl)
    have h2 := uloop posCompatible_m28 z 0 h [] [true, false] (by simpa using h1)
    exact ev_mono (by omega) h2
  rcases hpre with ⟨c1, n1, hn1_le, ⟨hrun1, _, _⟩, rfl⟩
  obtain ⟨hreb_run, hreb_beep⟩ := restart_rebase_28 z h
  let Pfx : List Pr := [.pU] ++ List.replicate z .pX ++ [.pU]
  let h' : Int := h - 2 * ↑z - 5
  have hcx : countX Pfx = z := by dsimp [Pfx]; simp [countX_append]
  have hlenP : Pfx.length = z + 2 := by dsimp [Pfx]; simp
  have hXU_P : AllXU Pfx :=
    AllXU_append (AllXU_append ⟨.inr rfl, trivial⟩ (AllXU_replicate_pX z)) ⟨.inr rfl, trivial⟩
  have hpost : EvPos M28 ((z + (z + 2)) * (4 * (z + 2) + 8) + 3)
      (KR 7 (h - 2) [true] (cells (Pfx ++ mark .pU :: [.pX])))
      (· = D28 ([ζ + 1] ++ List.replicate (ζ + 3) 0) h') := by
    have hdone : EvPos M28 0
        (KR 14 ((h - 2) - 2 * ↑(countX Pfx) - 3) []
          (false :: cells (List.replicate (countX Pfx + 1) .pU ++ Pfx ++ .pU :: [.pX])))
        (· = D28 ([ζ + 1] ++ List.replicate (ζ + 3) 0) h') := by
      apply ev_done
      unfold D28
      rw [DSeq_eq_KR, encSeq_restart_out_28, hcx]
      have hb : (h - 2) - 2 * ↑z - 3 = h' := by dsimp [h']; omega
      rw [hb]
    have hsl := settle_loop posCompatible_m28 (L := z + 2) Pfx .pU [.pX] (h - 2)
      (by rw [hlenP]; exact Nat.le_refl _) hXU_P (.inr rfl) hdone
    rw [hcx, hlenP] at hsl
    exact ev_mono (by omega) hsl
  have hmid_eq : KR 7 (h - 2) [true] (cells ([.pU] ++ List.replicate z .pX ++ [.pU, mark .pU, .pX])) =
      KR 7 (h - 2) [true] (cells (Pfx ++ mark .pU :: [.pX])) := by
    dsimp [Pfx]; simp [List.append_assoc]
  rw [hmid_eq] at hreb_run
  rcases hpost with ⟨c3, n3, hn3_le, ⟨hrun3, _, _⟩, rfl⟩
  let dt := n1 + (2 * z + 17) + n3
  refine ⟨dt, h', by omega, ?_, rfl, ?_, ?_⟩
  · dsimp [dt, C_rest28, deg_rest28, z] at hn1_le hn3_le ⊢
    have hpow : (ζ + 3) ^ 2 = (ζ + 3) * (ζ + 3) := Nat.pow_two (ζ + 3)
    rw [hpow]
    have hle1 : ζ + 1 + (ζ + 1 + 2) ≤ 2 * (ζ + 3) := by omega
    have hle2 : 4 * (ζ + 1 + 2) + 8 ≤ 7 * (ζ + 3) := by omega
    have hprod : (ζ + 1 + (ζ + 1 + 2)) * (4 * (ζ + 1 + 2) + 8) ≤
        (2 * (ζ + 3)) * (7 * (ζ + 3)) := Nat.mul_le_mul hle1 hle2
    have h14 : (2 * (ζ + 3)) * (7 * (ζ + 3)) = 14 * ((ζ + 3) * (ζ + 3)) := by
      calc (2 * (ζ + 3)) * (7 * (ζ + 3))
        _ = 2 * ((ζ + 3) * (7 * (ζ + 3))) := Nat.mul_assoc 2 _ _
        _ = 2 * (7 * ((ζ + 3) * (ζ + 3))) := by rw [← Nat.mul_assoc (ζ + 3) 7, Nat.mul_comm (ζ + 3) 7, Nat.mul_assoc]
        _ = 14 * ((ζ + 3) * (ζ + 3)) := by rw [← Nat.mul_assoc 2 7]
    have hlin : 6 * (ζ + 1) + 3 + (2 * (ζ + 1) + 17) + 3 ≤ 6 * ((ζ + 3) * (ζ + 3)) := by
      have hge3 : 3 ≤ ζ + 3 := by omega
      have hsq : 3 * (ζ + 3) ≤ (ζ + 3) * (ζ + 3) := Nat.mul_le_mul_right (ζ + 3) hge3
      omega
    omega
  · dsimp [dt]
    rw [runFrom_add, runFrom_add, hrun1, hreb_run, hrun3]
    rfl
  · refine ⟨n1, by dsimp [dt]; omega, ?_⟩
    rw [runFrom_add, hrun1]
    exact hreb_beep

/-! ## 4. Theorem C: Positive Stripped-Worm Step (`m28_positive`) -/

theorem m28_positive (Y : Worm.Worm) (z : Nat) (h : Int) (hY : Worm.isStripped Y = true) :
    let r := sumList (Worm.B Y)
    ∃ dt : Nat,
      1 ≤ dt ∧
      dt ≤ 50 * (Worm.wormSize (Y ++ List.replicate z 0) + 2) ^ 3 ∧
      runFrom M28 dt (D28 (Y ++ List.replicate z 0) h) =
        D28 (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0) (h - 4 - 2 * ↑r) ∧
      ∀ i : Nat, i < dt →
        (runFrom M28 (i + 1) (D28 (Y ++ List.replicate z 0) h)).state ≠ some qBeep28 := by
  intro r
  obtain ⟨dt, hdt1, hdt2, hs⟩ := pos_cycle_general M28 posCompatible_m28 [1] (by simp) Y z h hY
  exact ⟨dt, hdt1, hdt2, hs.1, stepsPos_no_state27 hs⟩

/-! ## 5. Settled Dispatch Trajectory & `sim28 : Worm.SimulatesPaddedWorm M28 qBeep28` -/

def C_step28 : Nat := 80
def d_step28 : Nat := 3

private theorem restart_bound_le_step28 (ζ : Nat) :
    C_rest28 * (ζ + 3) ^ deg_rest28 ≤ C_step28 * (ζ + 2) ^ d_step28 := by
  dsimp only [C_rest28, deg_rest28, C_step28, d_step28]
  have hp2 : (ζ + 3) ^ 2 = (ζ + 3) * (ζ + 3) := Nat.pow_two _
  have hp3 : (ζ + 2) ^ 3 = (ζ + 2) * (ζ + 2) * (ζ + 2) := by
    change (ζ + 2) ^ 2 * (ζ + 2) = (ζ + 2) * (ζ + 2) * (ζ + 2)
    rw [Nat.pow_two]
  rw [hp2, hp3]
  have hle2 : ζ + 3 ≤ 2 * (ζ + 2) := by omega
  have hsq : (ζ + 3) * (ζ + 3) ≤ (2 * (ζ + 2)) * (2 * (ζ + 2)) :=
    Nat.mul_le_mul hle2 hle2
  have h4 : (2 * (ζ + 2)) * (2 * (ζ + 2)) = 4 * ((ζ + 2) * (ζ + 2)) := by
    calc (2 * (ζ + 2)) * (2 * (ζ + 2))
      _ = 2 * ((ζ + 2) * (2 * (ζ + 2))) := Nat.mul_assoc 2 _ _
      _ = 2 * (2 * ((ζ + 2) * (ζ + 2))) := by
        rw [← Nat.mul_assoc (ζ + 2) 2, Nat.mul_comm (ζ + 2) 2, Nat.mul_assoc]
      _ = 4 * ((ζ + 2) * (ζ + 2)) := by rw [← Nat.mul_assoc 2 2]
  have h80 : 20 * ((ζ + 3) * (ζ + 3)) ≤ 80 * ((ζ + 2) * (ζ + 2)) := by
    have hmul := Nat.mul_le_mul_left 20 hsq
    rw [h4, ← Nat.mul_assoc 20 4] at hmul
    exact hmul
  calc 20 * ((ζ + 3) * (ζ + 3))
    _ ≤ (80 * ((ζ + 2) * (ζ + 2))) * 1 := by rw [Nat.mul_one]; exact h80
    _ ≤ (80 * ((ζ + 2) * (ζ + 2))) * (ζ + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 80 * ((ζ + 2) * (ζ + 2) * (ζ + 2)) := by
      rw [Nat.mul_assoc 80 ((ζ + 2) * (ζ + 2)) (ζ + 2)]

/-- Computable `(worm, head)` trajectory starting at `j = 0` (`([], -2)` at `t = 4`),
    so `j = 1` is `([1] ++ List.replicate 3 0, -9)`. -/
def whSeq28 : Nat → Worm.Worm × Int
  | 0 => ([], -2)
  | j + 1 =>
    let (W, h) := whSeq28 j
    let (Y, z) := Worm.splitTrailingZeros W
    if Y.isEmpty then
      ([z + 1] ++ List.replicate (z + 3) 0, h - 2 * ↑(z + 1) - 5)
    else
      let r := sumList (Worm.B Y)
      (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0, h - 4 - 2 * ↑r)

def WSeq28 (j : Nat) : Worm.Worm := (whSeq28 j).1
def hSeq28 (j : Nat) : Int := (whSeq28 j).2

private theorem whSeq28_succ (j : Nat) :
    whSeq28 (j + 1) =
      let (Y, z) := Worm.splitTrailingZeros (WSeq28 j)
      if Y.isEmpty then
        ([z + 1] ++ List.replicate (z + 3) 0, hSeq28 j - 2 * ↑(z + 1) - 5)
      else
        let r := sumList (Worm.B Y)
        (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0, hSeq28 j - 4 - 2 * ↑r) := rfl

private def StepSpec28 (j dt : Nat) : Prop :=
  let (Y, _z) := Worm.splitTrailingZeros (WSeq28 j)
  1 ≤ dt ∧
  dt ≤ C_step28 * (Worm.wormSize (WSeq28 j) + 2) ^ d_step28 ∧
  runFrom M28 dt (D28 (WSeq28 j) (hSeq28 j)) = D28 (WSeq28 (j + 1)) (hSeq28 (j + 1)) ∧
  (Y = [] → ∃ i : Nat, i < dt ∧
    (runFrom M28 (i + 1) (D28 (WSeq28 j) (hSeq28 j))).state = some qBeep28) ∧
  (Y ≠ [] → ∀ i : Nat, i < dt →
    (runFrom M28 (i + 1) (D28 (WSeq28 j) (hSeq28 j))).state ≠ some qBeep28)

private theorem exists_stepDt28 (j : Nat) : ∃ dt : Nat, StepSpec28 j dt := by
  have hsp_spec := Worm.splitTrailingZeros_spec (WSeq28 j)
  rcases hsp : Worm.splitTrailingZeros (WSeq28 j) with ⟨Y, z⟩
  rw [hsp] at hsp_spec
  rcases hsp_spec with ⟨hW_eq, ⟨rfl, _, _⟩ | ⟨hstrip, _⟩⟩
  · have hW_rep : WSeq28 j = List.replicate z 0 := by simpa using hW_eq
    have hsz : Worm.wormSize (WSeq28 j) = z := by rw [hW_rep]; simp
    have hnext : whSeq28 (j + 1) = ([z + 1] ++ List.replicate (z + 3) 0, hSeq28 j - 2 * ↑(z + 1) - 5) := by
      rw [whSeq28_succ, hsp]; rfl
    have hW_next : WSeq28 (j + 1) = [z + 1] ++ List.replicate (z + 3) 0 :=
      congrArg Prod.fst hnext
    have hh_next : hSeq28 (j + 1) = hSeq28 j - 2 * ↑(z + 1) - 5 :=
      congrArg Prod.snd hnext
    obtain ⟨dt, h', hdt1, hdt2, rfl, hrun, hbeep⟩ := m28_restart z (hSeq28 j)
    refine ⟨dt, ?_⟩
    unfold StepSpec28
    rw [hsp]
    dsimp only
    refine ⟨hdt1, ?_, ?_, (fun _ => ?_), (fun hne => absurd rfl hne)⟩
    · rw [hsz]
      exact Nat.le_trans hdt2 (restart_bound_le_step28 z)
    · rw [hW_rep, hW_next, hh_next]
      exact hrun
    · rw [hW_rep]
      exact hbeep
  · obtain ⟨hYne, _⟩ := Worm.isStripped_iff.mp hstrip
    have hemp : Y.isEmpty = false := by
      cases Y with | nil => exact absurd rfl hYne | cons _ _ => rfl
    let r := sumList (Worm.B Y)
    have hnext : whSeq28 (j + 1) =
        (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0, hSeq28 j - 4 - 2 * ↑r) := by
      rw [whSeq28_succ, hsp]; dsimp only; rw [hemp]; rfl
    have hW_next : WSeq28 (j + 1) = Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0 :=
      congrArg Prod.fst hnext
    have hh_next : hSeq28 (j + 1) = hSeq28 j - 4 - 2 * ↑r :=
      congrArg Prod.snd hnext
    obtain ⟨dt, hdt1, hdt2, hrun, hquiet⟩ := m28_positive Y z (hSeq28 j) hstrip
    refine ⟨dt, ?_⟩
    unfold StepSpec28
    rw [hsp]
    dsimp only
    refine ⟨hdt1, ?_, ?_, (fun hnil => absurd hnil hYne), (fun _ => ?_)⟩
    · rw [hW_eq]
      exact Nat.le_trans hdt2 (Nat.mul_le_mul_right _ (by decide : 50 ≤ C_step28))
    · rw [hW_eq, hW_next, hh_next]
      exact hrun
    · rw [hW_eq]
      exact hquiet

private noncomputable def stepDt28 (j : Nat) : Nat :=
  Classical.choose (exists_stepDt28 j)

private theorem stepDt28_spec (j : Nat) : StepSpec28 j (stepDt28 j) :=
  Classical.choose_spec (exists_stepDt28 j)

noncomputable def tSeq28 : Nat → Nat
  | 0     => 4
  | j + 1 => tSeq28 j + stepDt28 j

private theorem tSeq28_succ (j : Nat) : tSeq28 (j + 1) = tSeq28 j + stepDt28 j := rfl

private theorem m28_run_tSeq28 : (j : Nat) → Spec.run M28 (tSeq28 j) = D28 (WSeq28 j) (hSeq28 j)
  | 0 => m28_bootstrap.1
  | j + 1 => by
    rw [tSeq28_succ, run_add M28 (tSeq28 j) (stepDt28 j), m28_run_tSeq28 j]
    have hs := stepDt28_spec j
    unfold StepSpec28 at hs
    rcases Worm.splitTrailingZeros (WSeq28 j) with ⟨Y, z⟩
    exact hs.2.2.1

/-- Public `Worm.SimulatesPaddedWorm` certificate for `M28` (`qBeep28 = 27`), starting at
    `j = 0` after the empty restart (`W = [1] ++ List.replicate 3 0`). -/
noncomputable def sim28 : Worm.SimulatesPaddedWorm M28 qBeep28 :=
  Worm.SimulatesPaddedWorm.ofAllZeroBoot
    tSeq28 WSeq28 1 3 (by decide) rfl C_step28 d_step28
    (fun j => by
      have hs := stepDt28_spec (j + 1)
      unfold StepSpec28 at hs
      rcases Worm.splitTrailingZeros (WSeq28 (j + 1)) with ⟨Y, z⟩
      dsimp only at hs
      refine ⟨?_, ?_⟩
      · rw [tSeq28_succ (j + 1)]; omega
      · rw [tSeq28_succ (j + 1), Nat.add_sub_cancel_left]; exact hs.2.1)
    (fun j hall_f => by
      have hrun := m28_run_tSeq28 (j + 1)
      have hs := stepDt28_spec (j + 1)
      unfold StepSpec28 at hs
      have hsp_spec := Worm.splitTrailingZeros_spec (WSeq28 (j + 1))
      rcases hsp : Worm.splitTrailingZeros (WSeq28 (j + 1)) with ⟨Y, z⟩
      simp only [hsp] at hs hsp_spec ⊢
      rcases hsp_spec.2 with ⟨_, hall_t, _⟩ | ⟨hstrip, _⟩
      · rw [hall_f] at hall_t
        nomatch hall_t
      · obtain ⟨hYne, _⟩ := Worm.isStripped_iff.mp hstrip
        have hemp : Y.isEmpty = false := by
          cases Y with | nil => exact absurd rfl hYne | cons _ _ => rfl
        let r := sumList (Worm.B Y)
        have hW_next : WSeq28 (j + 2) = Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0 := by
          have hnext : whSeq28 ((j + 1) + 1) =
              (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0, hSeq28 (j + 1) - 4 - 2 * ↑r) := by
            rw [whSeq28_succ, hsp]; dsimp only; rw [hemp]; rfl
          exact congrArg Prod.fst hnext
        refine ⟨?_, z + 1, r + 1, Nat.le_refl _, hW_next⟩
        intro t ht_lo ht_hi
        unfold Spec.BeepAt
        rw [show j + 2 = (j + 1) + 1 from rfl, tSeq28_succ (j + 1)] at ht_hi
        let d := t - tSeq28 (j + 1)
        have ht1 : t + 1 = tSeq28 (j + 1) + (d + 1) := by dsimp [d]; omega
        have hd_lt : d < stepDt28 (j + 1) := by dsimp [d]; omega
        rw [ht1, run_add M28 (tSeq28 (j + 1)) (d + 1), hrun]
        exact hs.2.2.2.2 hYne d hd_lt)
    (fun j hall_t => by
      have hrun := m28_run_tSeq28 (j + 1)
      have hs := stepDt28_spec (j + 1)
      unfold StepSpec28 at hs
      have hsp_spec := Worm.splitTrailingZeros_spec (WSeq28 (j + 1))
      rcases hsp : Worm.splitTrailingZeros (WSeq28 (j + 1)) with ⟨Y, z⟩
      simp only [hsp] at hs hsp_spec
      rcases hsp_spec with ⟨hW_eq, ⟨rfl, _, hz_len⟩ | ⟨_, hall_f⟩⟩
      · have hW_rep : WSeq28 (j + 1) = List.replicate z 0 := by simpa using hW_eq
        have hW_next : WSeq28 (j + 2) = [z + 1] ++ List.replicate (z + 3) 0 := by
          have hnext : whSeq28 ((j + 1) + 1) =
              ([z + 1] ++ List.replicate (z + 3) 0, hSeq28 (j + 1) - 2 * ↑(z + 1) - 5) := by
            rw [whSeq28_succ, hsp]; rfl
          exact congrArg Prod.fst hnext
        obtain ⟨i, hi_lt, hi_beep⟩ := hs.2.2.2.1 rfl
        have hones : 2 * z + 3 ≤ tSeq28 (j + 1) := by
          have hrun_rep := hW_rep ▸ hrun
          exact m28_ones_lower_bound (tSeq28 (j + 1)) z (hSeq28 (j + 1)) hrun_rep
        refine ⟨⟨tSeq28 (j + 1) + i, by omega, ?_, ?_⟩, ?_, z + 1, z + 3, by rw [← hz_len]; omega, hW_next⟩
        · rw [show j + 2 = (j + 1) + 1 from rfl, tSeq28_succ (j + 1)]; omega
        · unfold Spec.BeepAt
          have ht1 : tSeq28 (j + 1) + i + 1 = tSeq28 (j + 1) + (i + 1) := by omega
          rw [ht1, run_add M28 (tSeq28 (j + 1)) (i + 1), hrun]
          exact hi_beep
        · rw [← hz_len]; omega
      · rw [hall_t] at hall_f
        nomatch hall_f)

/-! ## 6. Snap-Together Master Theorems & Standard Axiom Audit -/

theorem m28_beeps_infinitely_often : Spec.BeepsInfinitelyOften M28 qBeep28 :=
  padded_worm_beeps_infinitely_often sim28

theorem m28_beeps_infinitely_many_times : Spec.BeepsInfinitelyManyTimes M28 qBeep28 :=
  padded_worm_beeps_infinitely_many_times sim28

theorem m28_pa_not_derives_infinitely_often :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M28 qBeep28) :=
  padded_worm_pa_not_derives_infinitely_often sim28

theorem m28_pa_not_derives_infinitely_many_times :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyManyTimesForm M28 qBeep28) :=
  padded_worm_pa_not_derives_infinitely_many_times sim28

theorem m28_pa_independent_infinitely_often :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyOftenForm M28 qBeep28) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyOftenForm M28 qBeep28)) :=
  padded_worm_pa_independent_infinitely_often sim28

theorem m28_pa_independent_infinitely_many_times :
    ¬ Spec.PA.Derives (Spec.beepsInfinitelyManyTimesForm M28 qBeep28) ∧
    ¬ Spec.PA.Derives (.neg (Spec.beepsInfinitelyManyTimesForm M28 qBeep28)) :=
  padded_worm_pa_independent_infinitely_many_times sim28

theorem m28_shared_not_eventuallySilent :
    ¬ (SharedBridge.toSharedMachine M28 m28_isTotal qBeep28).system.EventuallySilent :=
  (SharedBridge.beepsInfinitelyOften_iff_not_eventuallySilent M28 m28_isTotal qBeep28).mp
    m28_beeps_infinitely_often

#print axioms parse_machine28
#print axioms m28_entry
#print axioms m28_numStates
#print axioms m28_isTotal
#print axioms m28_bootstrap
#print axioms m28_restart
#print axioms m28_positive
#print axioms sim28
#print axioms m28_beeps_infinitely_often
#print axioms m28_beeps_infinitely_many_times
#print axioms m28_pa_not_derives_infinitely_often
#print axioms m28_pa_not_derives_infinitely_many_times
#print axioms m28_pa_independent_infinitely_often
#print axioms m28_pa_independent_infinitely_many_times
#print axioms m28_shared_not_eventuallySilent

end BeeperPA.Machine28State

import BeeperPA.Machine26Stair.Restart
import BeeperPA.SharedBridge
import BeeperPA.Worm.Plays

/-!
# Public 26-State Staircase Transition Beeper Certificate (`M26`)

Consolidates and exports (in `namespace BeeperPA.Machine26Stair`):
1. **Literal Table Binding & Totality**:
   - `machine26Tm : String` (byte-identical to `kapila-stair-transition-beeper-26/machine26.tm`)
   - `M26 : Spec.Machine`, `qMark26 : Nat := 11`, `symMark26 : Bool := false`
   - `parse_machine26 : Spec.parseMachine machine26Tm = some M26`
   - `m26_entry : M26.entry = 19`, `m26_numStates : M26.table.length = 26`
   - `m26_isTotal : SharedBridge.IsTotalMachine M26`
2. **Cold Boot (`m26_cold_boot`) & Physical Written-Ones Bound (`m26_ones_lower_bound`)**:
   - `Spec.run M26 40 = D26 [0] 0`
   - `1 ≤ ζ → Spec.run M26 t = D26 (List.replicate ζ 0) h → 2 * ζ + 2 ≤ t`
3. **Smoothness Preservation (`isSmooth_cand`)**:
   - `Stair26.isSmooth (Y ++ List.replicate z 0) = true → Worm.isStripped Y = true → Stair26.isSmooth (Worm.cand Y n) = true`
4. **Physical Simulation Theorems**:
   - `m26_restart`: all-zero restart from `D26 (List.replicate ζ 0) h` (`1 ≤ ζ`) to `D26 (Stair26.stair (ζ + 2)) h`
     in `≤ C_rest26 * (ζ + 5) ^ deg_rest26` steps, visiting `(qMark26, symMark26)`
   - `m26_positive`: quiet smooth positive step from `D26 (Y ++ List.replicate z 0) h` to
     `D26 (Worm.cand Y (z + 1)) (h - 2)` in `≤ C_pos26 * (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3` steps
     without visiting `(qMark26, symMark26)`
5. **Complete Blank-Tape Trajectory (`WSeq26`, `hSeq26`, `tSeq26`, `m26_trajectory`, `m26_marked_infinitely_often`)**:
   - Starting from `WSeq26 0 = [0]`, `hSeq26 0 = 0`, `tSeq26 0 = 40`.
-/

set_option autoImplicit false

namespace BeeperPA.Machine26Stair

open BeeperPA

/-! ## 1. Totality (`m26_isTotal`) -/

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

theorem m26_isTotal : SharedBridge.IsTotalMachine M26 :=
  isTotal_of_check M26 (by decide) (by decide)

/-! ## 2. Complete Blank-Tape Trajectory (`WSeq26`, `hSeq26`, `tSeq26`) -/

def C26 : Nat := 400

def whSeq26 : Nat → Worm.Worm × Int
  | 0     => ([0], 0)
  | j + 1 =>
    let (W, h) := whSeq26 j
    if Worm.isAllZero W then
      (Stair26.stair (W.length + 2), h)
    else
      let (Y, z) := Worm.splitTrailingZeros W
      (Worm.cand Y (z + 1), h - 2)

def WSeq26 (j : Nat) : Worm.Worm := (whSeq26 j).1
def hSeq26 (j : Nat) : Int := (whSeq26 j).2

@[simp] theorem WSeq26_zero : WSeq26 0 = [0] := rfl
@[simp] theorem hSeq26_zero : hSeq26 0 = 0 := rfl

private theorem whSeq26_succ (j : Nat) :
    whSeq26 (j + 1) =
      if Worm.isAllZero (WSeq26 j) then
        (Stair26.stair ((WSeq26 j).length + 2), hSeq26 j)
      else
        let (Y, z) := Worm.splitTrailingZeros (WSeq26 j)
        (Worm.cand Y (z + 1), hSeq26 j - 2) := rfl

theorem WSeq26_ne_nil : (j : Nat) → WSeq26 j ≠ []
  | 0     => by simp
  | j + 1 => by
    unfold WSeq26
    rw [whSeq26_succ]
    by_cases hall : Worm.isAllZero (WSeq26 j) = true
    · rw [if_pos hall]
      exact Stair26.stair_ne_nil _
    · rw [if_neg hall]
      have hsp_spec := Worm.splitTrailingZeros_spec (WSeq26 j)
      rcases hsp : Worm.splitTrailingZeros (WSeq26 j) with ⟨Y, z⟩
      rw [hsp] at hsp_spec
      rcases hsp_spec.2 with ⟨_, hall_t, _⟩ | ⟨hstrip, _⟩
      · exact absurd hall_t hall
      · obtain ⟨hYne, _⟩ := Worm.isStripped_iff.mp hstrip
        dsimp only
        intro hnil
        have hl := congrArg List.length hnil
        simp only [List.length_nil] at hl
        unfold Worm.cand at hl
        rw [List.length_append, Worm.wormPred_length] at hl
        have hYlen : 1 ≤ Y.length := by
          cases Y with | nil => exact absurd rfl hYne | cons _ _ => simp
        omega

theorem WSeq26_isSmooth : (j : Nat) → Stair26.isSmooth (WSeq26 j) = true
  | 0     => rfl
  | j + 1 => by
    have ih := WSeq26_isSmooth j
    unfold WSeq26
    rw [whSeq26_succ]
    by_cases hall : Worm.isAllZero (WSeq26 j) = true
    · rw [if_pos hall]
      exact Stair26.isSmooth_stair _
    · rw [if_neg hall]
      have hsp_spec := Worm.splitTrailingZeros_spec (WSeq26 j)
      rcases hsp : Worm.splitTrailingZeros (WSeq26 j) with ⟨Y, z⟩
      rw [hsp] at hsp_spec
      rcases hsp_spec with ⟨hW_eq, ⟨_, hall_t, _⟩ | ⟨hstrip, _⟩⟩
      · exact absurd hall_t hall
      · rw [hW_eq] at ih
        exact isSmooth_cand z (z + 1) ih hstrip

private theorem restart_bound_le_26 {ζ : Nat} (hζ : 1 ≤ ζ) :
    C_rest26 * (ζ + 5) ^ deg_rest26 ≤ C26 * (ζ + 2) ^ 3 := by
  dsimp only [C_rest26, deg_rest26, C26]
  have hp2 : (ζ + 5) ^ 2 = (ζ + 5) * (ζ + 5) := Nat.pow_two _
  have hp3 : (ζ + 2) ^ 3 = (ζ + 2) * (ζ + 2) * (ζ + 2) := by
    change (ζ + 2) ^ 2 * (ζ + 2) = (ζ + 2) * (ζ + 2) * (ζ + 2)
    rw [Nat.pow_two]
  rw [hp2, hp3]
  have hle : ζ + 5 ≤ 2 * (ζ + 2) := by omega
  have hsq : (ζ + 5) * (ζ + 5) ≤ 4 * ((ζ + 2) * (ζ + 2)) := by
    calc (ζ + 5) * (ζ + 5)
      _ ≤ (2 * (ζ + 2)) * (2 * (ζ + 2)) := Nat.mul_le_mul hle hle
      _ = 4 * ((ζ + 2) * (ζ + 2)) := by
        rw [Nat.mul_assoc 2 (ζ + 2) (2 * (ζ + 2)),
            Nat.mul_comm (ζ + 2) (2 * (ζ + 2)),
            Nat.mul_assoc 2 (ζ + 2) (ζ + 2),
            ← Nat.mul_assoc 2 2 ((ζ + 2) * (ζ + 2))]
  have hcu : (ζ + 2) * (ζ + 2) ≤ (ζ + 2) * (ζ + 2) * (ζ + 2) := by
    conv => lhs; rw [← Nat.mul_one ((ζ + 2) * (ζ + 2))]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

private theorem pos_bound_le_26 {s : Nat} (hs : 1 ≤ s) :
    C_pos26 * (s + 5) ^ 3 ≤ C26 * (s + 2) ^ 3 := by
  dsimp only [C_pos26, C26]
  have hle : s + 5 ≤ 2 * (s + 2) := by omega
  have hpow : (s + 5) ^ 3 ≤ (2 * (s + 2)) ^ 3 := Nat.pow_le_pow_left hle 3
  have h23 : (2 * (s + 2)) ^ 3 = 8 * (s + 2) ^ 3 := by
    rw [Nat.mul_pow]
  rw [h23] at hpow
  omega

private def StepSpec26 (j dt : Nat) : Prop :=
  1 ≤ dt ∧
  dt ≤ C26 * (Worm.wormSize (WSeq26 j) + 2) ^ 3 ∧
  runFrom M26 dt (D26 (WSeq26 j) (hSeq26 j)) = D26 (WSeq26 (j + 1)) (hSeq26 (j + 1)) ∧
  (Worm.isAllZero (WSeq26 j) = true → ∃ i : Nat, i < dt ∧
    (runFrom M26 i (D26 (WSeq26 j) (hSeq26 j))).state = some qMark26 ∧
    (runFrom M26 i (D26 (WSeq26 j) (hSeq26 j))).tape
      (runFrom M26 i (D26 (WSeq26 j) (hSeq26 j))).head = symMark26) ∧
  (Worm.isAllZero (WSeq26 j) = false → ∀ i : Nat, i < dt →
    ¬ ((runFrom M26 i (D26 (WSeq26 j) (hSeq26 j))).state = some qMark26 ∧
       (runFrom M26 i (D26 (WSeq26 j) (hSeq26 j))).tape
         (runFrom M26 i (D26 (WSeq26 j) (hSeq26 j))).head = symMark26))

private theorem exists_stepDt26 (j : Nat) : ∃ dt : Nat, StepSpec26 j dt := by
  have hne : WSeq26 j ≠ [] := WSeq26_ne_nil j
  have hsmooth : Stair26.isSmooth (WSeq26 j) = true := WSeq26_isSmooth j
  have hsp_spec := Worm.splitTrailingZeros_spec (WSeq26 j)
  rcases hsp : Worm.splitTrailingZeros (WSeq26 j) with ⟨Y, z⟩
  rw [hsp] at hsp_spec
  rcases hsp_spec with ⟨hW_eq, ⟨rfl, hall_t, hz_len⟩ | ⟨hstrip, hall_f⟩⟩
  · have hW_rep : WSeq26 j = List.replicate z 0 := by simpa using hW_eq
    have hζ : 1 ≤ z := by
      rw [hz_len]
      cases hW : WSeq26 j with
      | nil => exact absurd hW hne
      | cons _ _ => simp
    have hsz : Worm.wormSize (WSeq26 j) = z := by rw [hW_rep]; simp
    have hnext : whSeq26 (j + 1) = (Stair26.stair ((WSeq26 j).length + 2), hSeq26 j) := by
      rw [whSeq26_succ, if_pos hall_t]
    have hW_next : WSeq26 (j + 1) = Stair26.stair (z + 2) := by
      have hf := congrArg Prod.fst hnext
      rw [← hz_len] at hf
      exact hf
    have hh_next : hSeq26 (j + 1) = hSeq26 j := by unfold hSeq26; rw [hnext]; rfl
    obtain ⟨dt, hdt1, hdt2, hrun, hbeep⟩ := m26_restart z (hSeq26 j) hζ
    refine ⟨dt, ?_⟩
    unfold StepSpec26
    refine ⟨hdt1, ?_, ?_, (fun _ => ?_), (fun hf => by rw [hall_t] at hf; nomatch hf)⟩
    · rw [hsz]
      exact Nat.le_trans hdt2 (restart_bound_le_26 hζ)
    · rw [hW_rep, hW_next, hh_next]
      exact hrun
    · rw [hW_rep]
      exact hbeep
  · have hnext : whSeq26 (j + 1) = (Worm.cand Y (z + 1), hSeq26 j - 2) := by
      rw [whSeq26_succ, if_neg (by rw [hall_f]; decide), hsp]
    have hW_next : WSeq26 (j + 1) = Worm.cand Y (z + 1) := congrArg Prod.fst hnext
    have hh_next : hSeq26 (j + 1) = hSeq26 j - 2 := by unfold hSeq26; rw [hnext]; rfl
    have hsz1 : 1 ≤ Worm.wormSize (WSeq26 j) := by
      have hl := Worm.length_le_wormSize (WSeq26 j)
      have hlen1 : 1 ≤ (WSeq26 j).length := by
        cases hW : WSeq26 j with | nil => exact absurd hW hne | cons _ _ => simp
      omega
    obtain ⟨dt, hdt1, hdt2, hrun, hquiet⟩ :=
      m26_positive Y z (hSeq26 j) hstrip (by rw [← hW_eq]; exact hsmooth)
    refine ⟨dt, ?_⟩
    unfold StepSpec26
    refine ⟨hdt1, ?_, ?_, (fun ht => by rw [hall_f] at ht; nomatch ht), (fun _ => ?_)⟩
    · rw [← hW_eq] at hdt2
      exact Nat.le_trans hdt2 (pos_bound_le_26 hsz1)
    · rw [hW_eq, hW_next, hh_next]
      exact hrun
    · rw [hW_eq]
      exact hquiet

private noncomputable def stepDt26 (j : Nat) : Nat :=
  Classical.choose (exists_stepDt26 j)

private theorem stepDt26_spec (j : Nat) : StepSpec26 j (stepDt26 j) :=
  Classical.choose_spec (exists_stepDt26 j)

noncomputable def tSeq26 : Nat → Nat
  | 0     => 40
  | j + 1 => tSeq26 j + stepDt26 j

@[simp] theorem tSeq26_zero : tSeq26 0 = 40 := rfl

theorem tSeq26_succ (j : Nat) : tSeq26 (j + 1) = tSeq26 j + stepDt26 j := rfl

theorem m26_run_tSeq26 : (j : Nat) → Spec.run M26 (tSeq26 j) = D26 (WSeq26 j) (hSeq26 j)
  | 0     => m26_cold_boot
  | j + 1 => by
    rw [tSeq26_succ, run_add M26 (tSeq26 j) (stepDt26 j), m26_run_tSeq26 j]
    have hs := stepDt26_spec j
    unfold StepSpec26 at hs
    exact hs.2.2.1

/-- Complete physical dispatch trajectory for `M26` starting at `t = 40` (`WSeq26 0 = [0]`, `hSeq26 0 = 0`). -/
theorem m26_trajectory (j : Nat) :
    Spec.run M26 (tSeq26 j) = D26 (WSeq26 j) (hSeq26 j) ∧
    tSeq26 j < tSeq26 (j + 1) ∧
    tSeq26 (j + 1) - tSeq26 j ≤ C26 * (Worm.wormSize (WSeq26 j) + 2) ^ 3 ∧
    (let (Y, z) := Worm.splitTrailingZeros (WSeq26 j)
     (Worm.isAllZero (WSeq26 j) = true →
        WSeq26 (j + 1) = Stair26.stair ((WSeq26 j).length + 2) ∧
        (WSeq26 j).length ≤ tSeq26 j ∧
        (∃ s : Nat, tSeq26 j ≤ s ∧ s < tSeq26 (j + 1) ∧
          (Spec.run M26 s).state = some qMark26 ∧
          (Spec.run M26 s).tape (Spec.run M26 s).head = symMark26)) ∧
     (Worm.isAllZero (WSeq26 j) = false →
        WSeq26 (j + 1) = Worm.cand Y (z + 1) ∧
        (∀ s : Nat, tSeq26 j ≤ s → s < tSeq26 (j + 1) →
          ¬ ((Spec.run M26 s).state = some qMark26 ∧
             (Spec.run M26 s).tape (Spec.run M26 s).head = symMark26)))) := by
  have hrun_j := m26_run_tSeq26 j
  have hs := stepDt26_spec j
  unfold StepSpec26 at hs
  have hsp_spec := Worm.splitTrailingZeros_spec (WSeq26 j)
  rcases hsp : Worm.splitTrailingZeros (WSeq26 j) with ⟨Y, z⟩
  rw [hsp] at hsp_spec
  rcases hs with ⟨hdt_pos, hdt_le, _, hbeep_branch, hquiet_branch⟩
  refine ⟨hrun_j, ?_, ?_, ?_⟩
  · rw [tSeq26_succ]; omega
  · rw [tSeq26_succ, Nat.add_sub_cancel_left]; exact hdt_le
  · dsimp only
    refine ⟨?_, ?_⟩
    · intro hall_t
      rcases hsp_spec with ⟨hW_eq, ⟨rfl, _, hz_len⟩ | ⟨_, hall_f⟩⟩
      · have hW_rep : WSeq26 j = List.replicate z 0 := by simpa using hW_eq
        have hζ : 1 ≤ z := by
          rw [hz_len]
          cases hW : WSeq26 j with
          | nil => exact absurd hW (WSeq26_ne_nil j)
          | cons _ _ => simp
        have hW_next : WSeq26 (j + 1) = Stair26.stair ((WSeq26 j).length + 2) := by
          have hnext : whSeq26 (j + 1) = (Stair26.stair ((WSeq26 j).length + 2), hSeq26 j) := by
            rw [whSeq26_succ, if_pos hall_t]
          exact congrArg Prod.fst hnext
        have hones : 2 * z + 2 ≤ tSeq26 j := by
          rw [hW_rep] at hrun_j
          exact m26_ones_lower_bound (tSeq26 j) z (hSeq26 j) hζ hrun_j
        have hlen_le : (WSeq26 j).length ≤ tSeq26 j := by omega
        obtain ⟨i, hi_lt, hi_st, hi_tp⟩ := hbeep_branch hall_t
        let s := tSeq26 j + i
        have hs_lo : tSeq26 j ≤ s := by dsimp [s]; omega
        have hs_hi : s < tSeq26 (j + 1) := by dsimp [s]; rw [tSeq26_succ]; omega
        refine ⟨hW_next, hlen_le, s, hs_lo, hs_hi, ?_, ?_⟩
        · dsimp [s]; rw [run_add M26 (tSeq26 j) i, hrun_j]; exact hi_st
        · dsimp [s]; rw [run_add M26 (tSeq26 j) i, hrun_j]; exact hi_tp
      · rw [hall_t] at hall_f; nomatch hall_f
    · intro hall_f
      have hW_next : WSeq26 (j + 1) = Worm.cand Y (z + 1) := by
        have hnext : whSeq26 (j + 1) = (Worm.cand Y (z + 1), hSeq26 j - 2) := by
          rw [whSeq26_succ, if_neg (by rw [hall_f]; decide), hsp]
        exact congrArg Prod.fst hnext
      refine ⟨hW_next, ?_⟩
      intro s hs_lo hs_hi
      rw [tSeq26_succ] at hs_hi
      let d := s - tSeq26 j
      have hs_eq : s = tSeq26 j + d := by dsimp [d]; omega
      have hd_lt : d < stepDt26 j := by dsimp [d]; omega
      rw [hs_eq, run_add M26 (tSeq26 j) d, hrun_j]
      exact hquiet_branch hall_f d hd_lt

theorem le_tSeq26 : (j : Nat) → j ≤ tSeq26 j
  | 0     => by simp
  | j + 1 => by
    have ih := le_tSeq26 j
    have hlt := (m26_trajectory j).2.1
    omega

/-- `M26` executes the single marked transition `(qMark26 = 11, symMark26 = false)`
    at arbitrarily large times (`¬ Quasihalts`). -/
theorem m26_marked_infinitely_often (N : Nat) :
    ∃ s : Nat, N ≤ s ∧
      (Spec.run M26 s).state = some qMark26 ∧
      (Spec.run M26 s).tape (Spec.run M26 s).head = symMark26 := by
  have hstep : ∀ i : Nat, Worm.isAllZero (WSeq26 (N + i)) = false →
      let (Y, z) := Worm.splitTrailingZeros (WSeq26 (N + i))
      ∃ m p : Nat, z + 1 ≤ m ∧ WSeq26 (N + i + 1) = Worm.cand Y m ++ List.replicate p 0 := by
    intro i hall_f
    have htr := (m26_trajectory (N + i)).2.2.2
    rcases hsp : Worm.splitTrailingZeros (WSeq26 (N + i)) with ⟨Y, z⟩
    rw [hsp] at htr
    obtain ⟨hW_eq, _⟩ := htr.2 hall_f
    exact ⟨z + 1, 0, Nat.le_refl _, by simpa using hW_eq⟩
  obtain ⟨D, _, hD_zero⟩ := Worm.padded_traj_battle_terminates (fun i => WSeq26 (N + i)) hstep
  have htr := (m26_trajectory (N + D)).2.2.2
  rcases hsp : Worm.splitTrailingZeros (WSeq26 (N + D)) with ⟨Y, z⟩
  rw [hsp] at htr
  obtain ⟨_, _, s, hs_lo, _, hs_st, hs_tp⟩ := htr.1 hD_zero
  have hND_le : N ≤ tSeq26 (N + D) := Nat.le_trans (by omega : N ≤ N + D) (le_tSeq26 (N + D))
  exact ⟨s, Nat.le_trans hND_le hs_lo, hs_st, hs_tp⟩

#print axioms parse_machine26
#print axioms m26_entry
#print axioms m26_numStates
#print axioms m26_isTotal
#print axioms m26_cold_boot
#print axioms m26_ones_lower_bound
#print axioms isSmooth_cand
#print axioms m26_restart
#print axioms m26_positive
#print axioms WSeq26_ne_nil
#print axioms WSeq26_isSmooth
#print axioms m26_trajectory
#print axioms le_tSeq26
#print axioms m26_marked_infinitely_often

end BeeperPA.Machine26Stair

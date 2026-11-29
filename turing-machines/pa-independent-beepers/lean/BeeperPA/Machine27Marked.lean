import BeeperPA.SharedBridge
import BeeperPA.WormEngine
import BeeperPA.Machine28_27.PosCycle

/-!
# Public 27-State Marked-Transition Machine Certificate (`M27`)

Consolidates and exports (in `namespace BeeperPA.Machine27Marked`):
1. **Exact `.tm` & `.tsv` Binding and Totality**:
   - `machine27Tm : String`, `M27 : Spec.Machine`, `events27Tsv : String`
   - `qMark27 : Nat := 16`, `symMark27 : Bool := false`
   - `parse_machine27 : Spec.parseMachine machine27Tm = some M27`
   - `m27_entry : M27.entry = 13`, `m27_numStates : M27.table.length = 27`
   - `m27_isTotal : SharedBridge.IsTotalMachine M27`
2. **Verified 374-Step Mature Seed Run (`m27_run_374`)**:
   - `Spec.run M27 374 = D27 ([4] ++ List.replicate 6 0) (-20)`
3. **Physical Simulation Theorems**:
   - `m27_restart`: single-marked-beep all-zero restart in `≤ 20 * (ζ + 4)^2` steps
   - `m27_positive`: quiet positive cycle via shared `pos_cycle_general` (`A = [1, 0]`)
   - `m27_ones_lower_bound`: `2 * ζ + 5 ≤ t` physical time lower bound
4. **Explicit Trajectory (`WSeq27`, `tSeq27`, `hSeq27`, `m27_trajectory`)**:
   - Starts at `WSeq27 0 = [4] ++ List.replicate 6 0`, `tSeq27 0 = 374`, `hSeq27 0 = -20`
   - Polynomial step bound `C27 * (Worm.wormSize (WSeq27 j) + 5) ^ deg27` (`C27 = 50, deg27 = 3`)
   - All-zero restarts hit `(qMark27, symMark27)` and satisfy `2 * z + 5 ≤ tSeq27 j`
   - Positive dispatches advance to `Worm.cand Y (z + 1) ++ List.replicate pPad 0` (`1 ≤ pPad`)
     with zero executions of `(qMark27, symMark27)`.
-/

set_option autoImplicit false

namespace BeeperPA.Machine27Marked

open BeeperPA
open BeeperPA.Machine28_27

/-! ## 1. Re-exported Literal Binding & Totality -/

abbrev machine27Tm : String := Machine28_27.machine27Tm
abbrev events27Tsv : String := Machine28_27.events27Tsv
abbrev M27 : Spec.Machine := Machine28_27.M27
abbrev qMark27 : Nat := Machine28_27.qMark27
abbrev symMark27 : Bool := Machine28_27.symMark27

theorem parse_machine27 : Spec.parseMachine machine27Tm = some M27 :=
  Machine28_27.parse_machine27

theorem m27_entry : M27.entry = 13 := rfl
theorem m27_numStates : M27.table.length = 27 := rfl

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

theorem m27_isTotal : SharedBridge.IsTotalMachine M27 :=
  isTotal_of_check M27 (by decide) (by decide)

/-! ## 2. Verified 374-Step Run from Blank to Mature Seed `D27 ([4] ++ 0^6) (-20)` -/

private structure ZipCfg where
  isR : Bool
  q   : Nat
  b   : Int
  lr  : List Bool
  r   : List Bool
  deriving DecidableEq

private def ZipCfg.toCfg (z : ZipCfg) : Spec.Config :=
  if z.isR then KR z.q z.b z.lr z.r else KL z.q z.b z.lr z.r

private def stepZipOpt (z : ZipCfg) : Option ZipCfg :=
  if z.isR then
    let x := z.r.headD false
    let rt := z.r.tail
    match delta M27 z.q x with
    | some { write := w, dir := .R, next := some q' } => some ⟨true, q', z.b + 1, w :: z.lr, rt⟩
    | some { write := w, dir := .L, next := some q' } => some ⟨false, q', z.b, z.lr, w :: rt⟩
    | _ => none
  else
    let x := z.lr.headD false
    let lt := z.lr.tail
    match delta M27 z.q x with
    | some { write := w, dir := .R, next := some q' } => some ⟨true, q', z.b, w :: lt, z.r⟩
    | some { write := w, dir := .L, next := some q' } => some ⟨false, q', z.b - 1, lt, w :: z.r⟩
    | _ => none

private theorem stepZipOpt_sound (z z' : ZipCfg) (h : stepZipOpt z = some z') :
    Spec.step M27 z.toCfg = z'.toCfg := by
  rcases z with ⟨isR, q, b, lr, r⟩
  cases isR
  · dsimp only [stepZipOpt, ZipCfg.toCfg] at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases lr with
    | nil =>
      dsimp only [List.headD, List.tail] at h
      cases hd : delta M27 q false with
      | none => simp [hd] at h
      | some tr =>
        rcases tr with ⟨w, dir, nxt⟩
        cases dir <;> cases nxt <;> simp [hd] at h
        · subst h
          rw [← KL_padL q b [] r]
          exact step_KL_L M27 hd
        · subst h
          rw [← KL_padL q b [] r]
          exact step_KL_R M27 hd
    | cons x lt =>
      dsimp only [List.headD, List.tail] at h
      cases hd : delta M27 q x with
      | none => simp [hd] at h
      | some tr =>
        rcases tr with ⟨w, dir, nxt⟩
        cases dir <;> cases nxt <;> simp [hd] at h
        · subst h; exact step_KL_L M27 hd
        · subst h; exact step_KL_R M27 hd
  · dsimp only [stepZipOpt, ZipCfg.toCfg] at h ⊢
    simp only [↓reduceIte] at h ⊢
    cases r with
    | nil =>
      dsimp only [List.headD, List.tail] at h
      cases hd : delta M27 q false with
      | none => simp [hd] at h
      | some tr =>
        rcases tr with ⟨w, dir, nxt⟩
        cases dir <;> cases nxt <;> simp [hd] at h
        · subst h
          rw [← KR_padR q b lr []]
          exact step_KR_L M27 hd
        · subst h
          rw [← KR_padR q b lr []]
          exact step_KR_R M27 hd
    | cons x rt =>
      dsimp only [List.headD, List.tail] at h
      cases hd : delta M27 q x with
      | none => simp [hd] at h
      | some tr =>
        rcases tr with ⟨w, dir, nxt⟩
        cases dir <;> cases nxt <;> simp [hd] at h
        · subst h; exact step_KR_L M27 hd
        · subst h; exact step_KR_R M27 hd

private def runZipOpt : Nat → ZipCfg → Option ZipCfg
  | 0, z => some z
  | n + 1, z =>
    match stepZipOpt z with
    | some z1 => runZipOpt n z1
    | none    => none

private theorem runZipOpt_sound : (n : Nat) → (z z' : ZipCfg) →
    runZipOpt n z = some z' → runFrom M27 n z.toCfg = z'.toCfg
  | 0, z, z', h => by
    injection h with heq
    subst heq; rfl
  | n + 1, z, z', h => by
    dsimp only [runZipOpt] at h
    cases hs : stepZipOpt z with
    | none => simp [hs] at h
    | some z1 =>
      rw [hs] at h
      rw [runFrom_succ, stepZipOpt_sound z z1 hs]
      exact runZipOpt_sound n z1 z' h

private def zip0   : ZipCfg := ⟨true, 13, 0, [], []⟩
private def zip30  : ZipCfg := ⟨false, 12, -3, [], [false, true, true, true, true, false, true, true]⟩
private def zip60  : ZipCfg := ⟨false, 26, -5, [false], [true, true, true, false, true, true, true, true, true, true]⟩
private def zip90  : ZipCfg := ⟨true, 14, -2, [true, false, true, false, true], [false, false, true, true, true, true, true]⟩
private def zip120 : ZipCfg := ⟨false, 11, 3, [true, true, false, true, false, true, false, true, false, true], [true, true, false, true, true]⟩
private def zip150 : ZipCfg := ⟨false, 8, 5, [true, true, true, true, false, true, false, true, false, true, false, true, true, true, true], [true, true, true]⟩
private def zip180 : ZipCfg := ⟨false, 8, 3, [true, true, false, true, false, true, false, true, false, true, true, true, true, false], [true, true, true, true, true]⟩
private def zip210 : ZipCfg := ⟨false, 9, -3, [false, true, false, true, true, true, true, false], [true, false, false, false, true, true, true, true, true, true, true]⟩
private def zip240 : ZipCfg := ⟨false, 9, -11, [true], [true, true, true, true, true, false, true, false, false, false, true, false, true, true, true, true, true, true, true]⟩
private def zip270 : ZipCfg := ⟨true, 6, -12, [true, true, true, true], [true, true, true, true, true, true, false, false, false, true, false, true, false, true, true, true, true, true, true, true]⟩
private def zip300 : ZipCfg := ⟨true, 6, -8, [true, true, true, true, true, true, true, true, true, true], [true, false, false, true, false, true, false, true, false, true, true, true, true, true, true, true]⟩
private def zip330 : ZipCfg := ⟨false, 11, -15, [true, true, true, false], [true, true, true, true, false, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true]⟩
private def zip360 : ZipCfg := ⟨false, 11, -17, [true, false], [true, true, false, true, true, true, true, true, true, true, true, false, true, false, true, false, true, false, true, true, true, true, true, true, true]⟩
private def zip374 : ZipCfg :=
  ⟨false, 14, -19, [],
   [true, true, true, true, true, true, true, true, true, true, true, true, true,
    false, true, false, true, false, true, false, true, true, true, true, true, true, true]⟩

/-- After the initial 4-step boot (`D([1, 0], -2)`), first restart at 73 (`D([1, 0, 0] ++ 0^3, -7)`),
    and second restart at 374, `M27` reaches mature seed `D27 ([4] ++ List.replicate 6 0) (-20)`. -/
theorem m27_run_374 : Spec.run M27 374 = D27 ([4] ++ List.replicate 6 0) (-20) := by
  have h374 : (374 : Nat) = 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 14 := rfl
  rw [run_eq_runFrom M27 374, initConfig_eq_KR M27 m27_entry, h374]
  change runFrom M27 (30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 30 + 14) zip0.toCfg = _
  rw [runFrom_add, runFrom_add, runFrom_add, runFrom_add, runFrom_add, runFrom_add,
      runFrom_add, runFrom_add, runFrom_add, runFrom_add, runFrom_add, runFrom_add]
  rw [runZipOpt_sound 30 zip0   zip30  (by decide)]
  rw [runZipOpt_sound 30 zip30  zip60  (by decide)]
  rw [runZipOpt_sound 30 zip60  zip90  (by decide)]
  rw [runZipOpt_sound 30 zip90  zip120 (by decide)]
  rw [runZipOpt_sound 30 zip120 zip150 (by decide)]
  rw [runZipOpt_sound 30 zip150 zip180 (by decide)]
  rw [runZipOpt_sound 30 zip180 zip210 (by decide)]
  rw [runZipOpt_sound 30 zip210 zip240 (by decide)]
  rw [runZipOpt_sound 30 zip240 zip270 (by decide)]
  rw [runZipOpt_sound 30 zip270 zip300 (by decide)]
  rw [runZipOpt_sound 30 zip300 zip330 (by decide)]
  rw [runZipOpt_sound 30 zip330 zip360 (by decide)]
  rw [runZipOpt_sound 14 zip360 zip374 (by decide)]
  dsimp only [zip374, ZipCfg.toCfg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [← KL_padL 14 (-19) []]
  dsimp only [List.nil_append]
  rw [← KL_padR 14 (-19) [false], KL_cons]
  have hb : (-19 : Int) - 1 = -20 := by omega
  rw [hb]
  unfold D27
  rw [DSeq_eq_KR]
  rfl

/-! ## 3. Theorem B: Single-Marked-Beep All-Zero Restart (`m27_restart`) -/

def C_rest27 : Nat := 20
def deg_rest27 : Nat := 2

private theorem KR_nilR (q : Nat) (b : Int) (lr : List Bool) :
    KR q b lr [] = KR q b lr [false] :=
  (KR_padR q b lr []).symm

private theorem KR_nilR2 (q : Nat) (b : Int) (lr : List Bool) :
    KR q b lr [] = KR q b lr [false, false] := by
  rw [KR_nilR, ← KR_padR q b lr [false]]; rfl

private theorem KL_nilL (q : Nat) (b : Int) (r : List Bool) :
    KL q b [] r = KL q b [false] r :=
  (KL_padL q b [] r).symm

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
    runFrom M27 (2 * z) (KL 11 x (rc (List.replicate z .pX) ++ lr) r) =
    KL 11 (x - 2 * ↑z) lr (cells (List.replicate z .pX) ++ r)
  | 0, _, _, _ => by simp
  | z + 1, x, lr, r => by
    have h2 : 2 * (z + 1) = 2 + 2 * z := by omega
    have hrc : rc (List.replicate (z + 1) Pr.pX) ++ lr =
        false :: true :: (rc (List.replicate z Pr.pX) ++ lr) := by
      rw [rc_replicate_snoc]; rfl
    rw [h2, runFrom_add, hrc]
    simp only [runFrom_succ, runFrom_zero]
    rw [step_KL_L M27 rfl, step_KL_L M27 rfl]
    rw [runFrom_scanL11_pX z (x - 1 - 1) lr (true :: false :: r)]
    have hx : (x - 1 - 1) - 2 * ↑z = x - 2 * ↑(z + 1) := by omega
    have hr : cells (List.replicate z .pX) ++ (true :: false :: r) =
        cells (List.replicate (z + 1) .pX) ++ r := by
      rw [replicate_snoc z Pr.pX]
      simp [cells_append, fb, sb]
    rw [hx, hr]

private theorem restart_rebase_27 (k : Nat) (h : Int) :
    let z := k + 1
    let start := KR 16 (h + 2 * ↑z + 3) ([true, true, false, false] ++ rc (List.replicate z .pO)) []
    runFrom M27 (2 * z + 19) start =
      KR 7 (h - 2) [true] (cells ([.pU] ++ List.replicate k .pX ++ [.pU, .pU, mark .pU, .pX])) ∧
    start.state = some qMark27 ∧
    start.tape start.head = symMark27 := by
  intro z start
  let x : Int := h + 2 * ↑z
  let cOk := rc (List.replicate k .pO)
  have hcO : rc (List.replicate z .pO) = true :: false :: cOk := by
    dsimp [z, cOk]; rw [rc_replicate_snoc]; rfl
  have hstart : start = KR 16 (x + 3) ([true, true, false, false] ++ (true :: false :: cOk)) [] := by
    dsimp [start, x]; rw [hcO]
  refine ⟨?_, rfl, ?_⟩
  · have hsplit1 : 2 * z + 19 = 16 + (2 * k + 5) := by dsimp [z]; omega
    rw [hsplit1, runFrom_add]
    have h16 : runFrom M27 16 start = KL 11 (x - 2) (false :: cOk) (cells [.pU, .pU, mark .pU, .pX]) := by
      rw [hstart, KR_nilR]
      dsimp only [List.cons_append, runFrom]
      rw [step_KR_L M27 rfl]
      rw [step_KL_L M27 rfl]
      rw [step_KL_L M27 rfl]
      rw [step_KL_L M27 rfl]
      rw [step_KL_R M27 rfl]
      rw [step_KR_R M27 rfl]
      rw [step_KR_R M27 rfl]
      rw [step_KR_R M27 rfl]
      rw [step_KR_R M27 rfl]
      have hx4 : ((((x + 3 - 1 - 1 - 1) + 1) + 1) + 1) + 1 = x + 4 := by omega
      rw [hx4, KR_nilR2]
      rw [step_KR_L M27 rfl]
      rw [step_KL_L M27 rfl]
      rw [step_KL_L M27 rfl]
      rw [step_KL_L M27 rfl]
      rw [step_KL_L M27 rfl]
      rw [step_KL_L M27 rfl]
      rw [List.nil_append, step_KL_L M27 rfl]
      have hx2 : ((((((x + 4) - 1) - 1) - 1) - 1) - 1) - 1 = x - 2 := by omega
      rw [hx2]
      rfl
    rw [h16, runFrom_add]
    rw [← KL_padL 11 (x - 2) (false :: cOk)]
    dsimp only [cOk]
    rw [rebase_pO_eq_pX k]
    rw [runFrom_scanL11_pX k (x - 2) [false, false] (cells [.pU, .pU, mark .pU, .pX])]
    have hxh : (x - 2) - 2 * ↑k = h := by dsimp only [x, z]; omega
    rw [hxh]
    dsimp only [runFrom]
    rw [step_KL_L M27 rfl]
    rw [step_KL_R M27 rfl]
    rw [step_KR_L M27 rfl]
    rw [step_KL_L M27 rfl]
    rw [KL_nilL]
    rw [step_KL_R M27 rfl]
    have hb_end : (h - 1) - 1 = h - 2 := by omega
    rw [hb_end]
    simp [cells_append, mark, fb, sb]
  · rw [hstart, KR_nilR]
    dsimp only [KR, symMark27, Machine28_27.symMark27]
    rw [zipperTape_at_head]

private theorem encSeq_restart_in_27 (ζ : Nat) :
    encSeq ([1, 0, 0] ++ List.replicate ζ 0) =
    cells (List.replicate (ζ + 2) .pU) ++ [true, false] := by
  unfold encSeq
  have hrev : ([1, 0, 0] ++ List.replicate ζ 0).reverse = List.replicate (ζ + 2) 0 ++ [1] := by
    rw [List.reverse_append, List.reverse_replicate]
    change List.replicate ζ 0 ++ [0, 0, 1] = List.replicate (ζ + 2) 0 ++ [1]
    rw [replicate_snoc (ζ + 1) 0, replicate_snoc ζ 0, List.append_assoc, List.append_assoc]
    rfl
  rw [hrev, pw_replicate_zero_append (ζ + 2) (T := [1]) (by simp), pw_singleton, cells_append]
  rfl

private theorem encSeq_restart_out_27 (ζ : Nat) :
    encSeq ([1, 0, 0] ++ ([ζ + 1] ++ List.replicate (ζ + 3) 0)) =
    cells (List.replicate (ζ + 2) .pU ++ ([.pU] ++ List.replicate (ζ + 1) .pX ++ [.pU, .pU]) ++
      .pU :: [.pX]) := by
  unfold encSeq
  have hrev : ([1, 0, 0] ++ ([ζ + 1] ++ List.replicate (ζ + 3) 0)).reverse =
      List.replicate (ζ + 3) 0 ++ [ζ + 1, 0, 0, 1] := by
    simp [List.reverse_replicate, List.append_assoc]
  rw [hrev, pw_replicate_zero_append (ζ + 3) (T := [ζ + 1, 0, 0, 1]) (by simp)]
  rw [pw_cons_ne (ζ + 1) (T := [0, 0, 1]) (by simp)]
  rw [pw_cons_ne 0 (T := [0, 1]) (by simp)]
  rw [pw_cons_ne 0 (T := [1]) (by simp), pw_singleton]
  have hrep : List.replicate (ζ + 3) Pr.pU = List.replicate (ζ + 2) Pr.pU ++ [Pr.pU] :=
    replicate_snoc (ζ + 2) Pr.pU
  rw [hrep]
  simp [List.append_assoc]

theorem m27_restart (ζ : Nat) (h : Int) :
    ∃ dt : Nat, ∃ h' : Int,
      1 ≤ dt ∧
      dt ≤ C_rest27 * (ζ + 4) ^ deg_rest27 ∧
      h' = h - 2 * ↑(ζ + 1) - 5 ∧
      runFrom M27 dt (D27 (List.replicate ζ 0) h) =
        D27 ([ζ + 1] ++ List.replicate (ζ + 3) 0) h' ∧
      (∃ i : Nat, i < dt ∧
        (runFrom M27 i (D27 (List.replicate ζ 0) h)).state = some qMark27 ∧
        (runFrom M27 i (D27 (List.replicate ζ 0) h)).tape
          (runFrom M27 i (D27 (List.replicate ζ 0) h)).head = symMark27) := by
  let z := ζ + 2
  let k := ζ + 1
  let start16 := KR 16 (h + 2 * ↑z + 3) ([true, true, false, false] ++ rc (List.replicate z .pO)) []
  have hpre : EvPos M27 (6 * z + 3) (D27 (List.replicate ζ 0) h) (· = start16) := by
    unfold D27
    rw [DSeq_eq_KR, encSeq_restart_in_27]
    rw [← KR_padL 14 h []]
    have hlr0 : ([false] : List Bool) = false :: rc (List.replicate 0 .pO) ++ [] := rfl
    rw [hlr0]
    have h1 := head_first posCompatible_m27 (P := (· = start16)) (h + 2 * ↑z)
      (rc (List.replicate z .pO)) [] (ev_done rfl)
    have h2 := uloop posCompatible_m27 z 0 h [] [true, false] (by simpa using h1)
    exact ev_mono (by omega) h2
  rcases hpre with ⟨c1, n1, hn1_le, ⟨hrun1, _, _⟩, rfl⟩
  obtain ⟨hreb_run, hreb_st, hreb_tp⟩ := restart_rebase_27 k h
  let Pfx : List Pr := [.pU] ++ List.replicate k .pX ++ [.pU, .pU]
  let h' : Int := h - 2 * ↑k - 5
  have hcx : countX Pfx = k := by dsimp [Pfx]; simp [countX_append]
  have hlenP : Pfx.length = k + 3 := by dsimp [Pfx]; simp
  have hXU_P : AllXU Pfx :=
    AllXU_append (AllXU_append ⟨.inr rfl, trivial⟩ (AllXU_replicate_pX k)) ⟨.inr rfl, ⟨.inr rfl, trivial⟩⟩
  have hpost : EvPos M27 ((k + (k + 3)) * (4 * (k + 3) + 8) + 3)
      (KR 7 (h - 2) [true] (cells (Pfx ++ mark .pU :: [.pX])))
      (· = D27 ([ζ + 1] ++ List.replicate (ζ + 3) 0) h') := by
    have hdone : EvPos M27 0
        (KR 14 ((h - 2) - 2 * ↑(countX Pfx) - 3) []
          (false :: cells (List.replicate (countX Pfx + 1) .pU ++ Pfx ++ .pU :: [.pX])))
        (· = D27 ([ζ + 1] ++ List.replicate (ζ + 3) 0) h') := by
      apply ev_done
      unfold D27
      rw [DSeq_eq_KR, encSeq_restart_out_27, hcx]
      have hb : (h - 2) - 2 * ↑k - 3 = h' := by dsimp [h']; omega
      rw [hb]
    have hsl := settle_loop posCompatible_m27 (L := k + 3) Pfx .pU [.pX] (h - 2)
      (by rw [hlenP]; exact Nat.le_refl _) hXU_P (.inr rfl) hdone
    rw [hcx, hlenP] at hsl
    exact ev_mono (by omega) hsl
  have hmid_eq : KR 7 (h - 2) [true] (cells ([.pU] ++ List.replicate k .pX ++ [.pU, .pU, mark .pU, .pX])) =
      KR 7 (h - 2) [true] (cells (Pfx ++ mark .pU :: [.pX])) := by
    dsimp [Pfx]; simp [List.append_assoc]
  rw [hmid_eq] at hreb_run
  rcases hpost with ⟨c3, n3, hn3_le, ⟨hrun3, _, _⟩, rfl⟩
  let dt := n1 + (2 * z + 19) + n3
  refine ⟨dt, h', by omega, ?_, rfl, ?_, ?_⟩
  · dsimp [dt, C_rest27, deg_rest27, z, k] at hn1_le hn3_le ⊢
    have hpow : (ζ + 4) ^ 2 = (ζ + 4) * (ζ + 4) := Nat.pow_two (ζ + 4)
    rw [hpow]
    have hle1 : ζ + 1 + (ζ + 1 + 3) ≤ 2 * (ζ + 4) := by omega
    have hle2 : 4 * (ζ + 1 + 3) + 8 ≤ 7 * (ζ + 4) := by omega
    have hprod : (ζ + 1 + (ζ + 1 + 3)) * (4 * (ζ + 1 + 3) + 8) ≤
        (2 * (ζ + 4)) * (7 * (ζ + 4)) := Nat.mul_le_mul hle1 hle2
    have h14 : (2 * (ζ + 4)) * (7 * (ζ + 4)) = 14 * ((ζ + 4) * (ζ + 4)) := by
      calc (2 * (ζ + 4)) * (7 * (ζ + 4))
        _ = 2 * ((ζ + 4) * (7 * (ζ + 4))) := Nat.mul_assoc 2 _ _
        _ = 2 * (7 * ((ζ + 4) * (ζ + 4))) := by rw [← Nat.mul_assoc (ζ + 4) 7, Nat.mul_comm (ζ + 4) 7, Nat.mul_assoc]
        _ = 14 * ((ζ + 4) * (ζ + 4)) := by rw [← Nat.mul_assoc 2 7]
    have hlin : 6 * (ζ + 2) + 3 + (2 * (ζ + 2) + 19) + 3 ≤ 6 * ((ζ + 4) * (ζ + 4)) := by
      have hge4 : 4 ≤ ζ + 4 := by omega
      have hsq : 4 * (ζ + 4) ≤ (ζ + 4) * (ζ + 4) := Nat.mul_le_mul_right (ζ + 4) hge4
      omega
    omega
  · dsimp [dt]
    rw [runFrom_add, runFrom_add, hrun1, hreb_run, hrun3]
    rfl
  · refine ⟨n1, by dsimp [dt]; omega, ?_, ?_⟩
    · rw [hrun1]; exact hreb_st
    · rw [hrun1]; exact hreb_tp

/-! ## 4. Theorem C: Positive Stripped-Worm Step (`m27_positive`) -/

theorem m27_positive (Y : Worm.Worm) (z : Nat) (h : Int) (hY : Worm.isStripped Y = true) :
    let r := sumList (Worm.B Y)
    ∃ dt : Nat,
      1 ≤ dt ∧
      dt ≤ 50 * (Worm.wormSize (Y ++ List.replicate z 0) + 2) ^ 3 ∧
      runFrom M27 dt (D27 (Y ++ List.replicate z 0) h) =
        D27 (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0) (h - 4 - 2 * ↑r) ∧
      ∀ i : Nat, i < dt →
        ¬ ((runFrom M27 i (D27 (Y ++ List.replicate z 0) h)).state = some qMark27 ∧
           (runFrom M27 i (D27 (Y ++ List.replicate z 0) h)).tape
             (runFrom M27 i (D27 (Y ++ List.replicate z 0) h)).head = symMark27) := by
  intro r
  obtain ⟨dt, hdt1, hdt2, hs⟩ := pos_cycle_general M27 posCompatible_m27 [1, 0] (by simp) Y z h hY
  exact ⟨dt, hdt1, hdt2, hs.1, stepsPos_no_mark16 hs⟩

/-! ## 5. Mature Dispatch Trajectory (`WSeq27`, `tSeq27`, `hSeq27`, `m27_trajectory`) -/

def C27 : Nat := 50
def deg27 : Nat := 3

def whSeq27 : Nat → Worm.Worm × Int
  | 0 => ([4] ++ List.replicate 6 0, -20)
  | j + 1 =>
    let (W, h) := whSeq27 j
    let (Y, z) := Worm.splitTrailingZeros W
    if Y.isEmpty then
      ([z + 1] ++ List.replicate (z + 3) 0, h - 2 * ↑(z + 1) - 5)
    else
      let r := sumList (Worm.B Y)
      (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0, h - 4 - 2 * ↑r)

def WSeq27 (j : Nat) : Worm.Worm := (whSeq27 j).1
def hSeq27 (j : Nat) : Int := (whSeq27 j).2

theorem WSeq27_zero : WSeq27 0 = [4] ++ List.replicate 6 0 := rfl
theorem hSeq27_zero : hSeq27 0 = -20 := rfl

private theorem whSeq27_succ (j : Nat) :
    whSeq27 (j + 1) =
      let (Y, z) := Worm.splitTrailingZeros (WSeq27 j)
      if Y.isEmpty then
        ([z + 1] ++ List.replicate (z + 3) 0, hSeq27 j - 2 * ↑(z + 1) - 5)
      else
        let r := sumList (Worm.B Y)
        (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0, hSeq27 j - 4 - 2 * ↑r) := rfl

private theorem restart_bound_le_27 (z : Nat) :
    C_rest27 * (z + 4) ^ deg_rest27 ≤ C27 * (z + 5) ^ deg27 := by
  dsimp only [C_rest27, deg_rest27, C27, deg27]
  have hp2 : (z + 4) ^ 2 = (z + 4) * (z + 4) := Nat.pow_two _
  have hp3 : (z + 5) ^ 3 = (z + 5) * (z + 5) * (z + 5) := by
    change (z + 5) ^ 2 * (z + 5) = (z + 5) * (z + 5) * (z + 5)
    rw [Nat.pow_two]
  rw [hp2, hp3]
  have hsq : (z + 4) * (z + 4) ≤ (z + 5) * (z + 5) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h20 : 20 * ((z + 4) * (z + 4)) ≤ 50 * ((z + 5) * (z + 5)) :=
    Nat.mul_le_mul (by decide) hsq
  calc 20 * ((z + 4) * (z + 4))
    _ ≤ (50 * ((z + 5) * (z + 5))) * 1 := by rw [Nat.mul_one]; exact h20
    _ ≤ (50 * ((z + 5) * (z + 5))) * (z + 5) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 50 * ((z + 5) * (z + 5) * (z + 5)) := by
      rw [Nat.mul_assoc 50 ((z + 5) * (z + 5)) (z + 5)]

private def StepSpec27 (j dt : Nat) : Prop :=
  let (Y, _z) := Worm.splitTrailingZeros (WSeq27 j)
  1 ≤ dt ∧
  dt ≤ C27 * (Worm.wormSize (WSeq27 j) + 5) ^ deg27 ∧
  runFrom M27 dt (D27 (WSeq27 j) (hSeq27 j)) = D27 (WSeq27 (j + 1)) (hSeq27 (j + 1)) ∧
  (Y = [] → ∃ i : Nat, i < dt ∧
    (runFrom M27 i (D27 (WSeq27 j) (hSeq27 j))).state = some qMark27 ∧
    (runFrom M27 i (D27 (WSeq27 j) (hSeq27 j))).tape
      (runFrom M27 i (D27 (WSeq27 j) (hSeq27 j))).head = symMark27) ∧
  (Y ≠ [] → ∀ i : Nat, i < dt →
    ¬ ((runFrom M27 i (D27 (WSeq27 j) (hSeq27 j))).state = some qMark27 ∧
       (runFrom M27 i (D27 (WSeq27 j) (hSeq27 j))).tape
         (runFrom M27 i (D27 (WSeq27 j) (hSeq27 j))).head = symMark27))

private theorem exists_stepDt27 (j : Nat) : ∃ dt : Nat, StepSpec27 j dt := by
  have hsp_spec := Worm.splitTrailingZeros_spec (WSeq27 j)
  rcases hsp : Worm.splitTrailingZeros (WSeq27 j) with ⟨Y, z⟩
  rw [hsp] at hsp_spec
  rcases hsp_spec with ⟨hW_eq, ⟨rfl, _, _⟩ | ⟨hstrip, _⟩⟩
  · have hW_rep : WSeq27 j = List.replicate z 0 := by simpa using hW_eq
    have hsz : Worm.wormSize (WSeq27 j) = z := by rw [hW_rep]; simp
    have hnext : whSeq27 (j + 1) = ([z + 1] ++ List.replicate (z + 3) 0, hSeq27 j - 2 * ↑(z + 1) - 5) := by
      rw [whSeq27_succ, hsp]; rfl
    have hW_next : WSeq27 (j + 1) = [z + 1] ++ List.replicate (z + 3) 0 :=
      congrArg Prod.fst hnext
    have hh_next : hSeq27 (j + 1) = hSeq27 j - 2 * ↑(z + 1) - 5 :=
      congrArg Prod.snd hnext
    obtain ⟨dt, h', hdt1, hdt2, rfl, hrun, hbeep⟩ := m27_restart z (hSeq27 j)
    refine ⟨dt, ?_⟩
    unfold StepSpec27
    rw [hsp]
    dsimp only
    refine ⟨hdt1, ?_, ?_, (fun _ => ?_), (fun hne => absurd rfl hne)⟩
    · rw [hsz]
      exact Nat.le_trans hdt2 (restart_bound_le_27 z)
    · rw [hW_rep, hW_next, hh_next]
      exact hrun
    · rw [hW_rep]
      exact hbeep
  · obtain ⟨hYne, _⟩ := Worm.isStripped_iff.mp hstrip
    have hemp : Y.isEmpty = false := by
      cases Y with | nil => exact absurd rfl hYne | cons _ _ => rfl
    let r := sumList (Worm.B Y)
    have hnext : whSeq27 (j + 1) =
        (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0, hSeq27 j - 4 - 2 * ↑r) := by
      rw [whSeq27_succ, hsp]; dsimp only; rw [hemp]; rfl
    have hW_next : WSeq27 (j + 1) = Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0 :=
      congrArg Prod.fst hnext
    have hh_next : hSeq27 (j + 1) = hSeq27 j - 4 - 2 * ↑r :=
      congrArg Prod.snd hnext
    obtain ⟨dt, hdt1, hdt2, hrun, hquiet⟩ := m27_positive Y z (hSeq27 j) hstrip
    refine ⟨dt, ?_⟩
    unfold StepSpec27
    rw [hsp]
    dsimp only
    refine ⟨hdt1, ?_, ?_, (fun hnil => absurd hnil hYne), (fun _ => ?_)⟩
    · rw [hW_eq]
      have hpow : (Worm.wormSize (Y ++ List.replicate z 0) + 2) ^ 3 ≤
          (Worm.wormSize (Y ++ List.replicate z 0) + 5) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      exact Nat.le_trans hdt2 (Nat.mul_le_mul_left 50 hpow)
    · rw [hW_eq, hW_next, hh_next]
      exact hrun
    · rw [hW_eq]
      exact hquiet

private noncomputable def stepDt27 (j : Nat) : Nat :=
  Classical.choose (exists_stepDt27 j)

private theorem stepDt27_spec (j : Nat) : StepSpec27 j (stepDt27 j) :=
  Classical.choose_spec (exists_stepDt27 j)

noncomputable def tSeq27 : Nat → Nat
  | 0     => 374
  | j + 1 => tSeq27 j + stepDt27 j

@[simp] theorem tSeq27_zero : tSeq27 0 = 374 := rfl

theorem tSeq27_succ (j : Nat) : tSeq27 (j + 1) = tSeq27 j + stepDt27 j := rfl

theorem m27_run_tSeq27 : (j : Nat) → Spec.run M27 (tSeq27 j) = D27 (WSeq27 j) (hSeq27 j)
  | 0 => m27_run_374
  | j + 1 => by
    rw [tSeq27_succ, run_add M27 (tSeq27 j) (stepDt27 j), m27_run_tSeq27 j]
    have hs := stepDt27_spec j
    unfold StepSpec27 at hs
    rcases Worm.splitTrailingZeros (WSeq27 j) with ⟨Y, z⟩
    exact hs.2.2.1

/-- Complete physical dispatch trajectory for `M27` starting at mature seed `t = 374`
    (`WSeq27 0 = [4] ++ List.replicate 6 0`, `hSeq27 0 = -20`). -/
theorem m27_trajectory (j : Nat) :
    Spec.run M27 (tSeq27 j) = D27 (WSeq27 j) (hSeq27 j) ∧
    tSeq27 j < tSeq27 (j + 1) ∧
    tSeq27 (j + 1) - tSeq27 j ≤ C27 * (Worm.wormSize (WSeq27 j) + 5) ^ deg27 ∧
    (let (Y, z) := Worm.splitTrailingZeros (WSeq27 j)
     (Worm.isAllZero (WSeq27 j) = true →
        WSeq27 (j + 1) = [z + 1] ++ List.replicate (z + 3) 0 ∧
        2 * z + 5 ≤ tSeq27 j ∧
        (∃ s : Nat, tSeq27 j ≤ s ∧ s < tSeq27 (j + 1) ∧
          (Spec.run M27 s).state = some qMark27 ∧
          (Spec.run M27 s).tape (Spec.run M27 s).head = symMark27)) ∧
     (Worm.isAllZero (WSeq27 j) = false →
        (∃ pPad : Nat, 1 ≤ pPad ∧ WSeq27 (j + 1) = Worm.cand Y (z + 1) ++ List.replicate pPad 0) ∧
        (∀ s : Nat, tSeq27 j ≤ s → s < tSeq27 (j + 1) →
          ¬ ((Spec.run M27 s).state = some qMark27 ∧
             (Spec.run M27 s).tape (Spec.run M27 s).head = symMark27)))) := by
  have hrun_j := m27_run_tSeq27 j
  have hs := stepDt27_spec j
  unfold StepSpec27 at hs
  have hsp_spec := Worm.splitTrailingZeros_spec (WSeq27 j)
  rcases hsp : Worm.splitTrailingZeros (WSeq27 j) with ⟨Y, z⟩
  rw [hsp] at hs hsp_spec
  dsimp only at hs
  rcases hs with ⟨hdt_pos, hdt_le, _, hbeep_branch, hquiet_branch⟩
  refine ⟨hrun_j, ?_, ?_, ?_⟩
  · rw [tSeq27_succ]; omega
  · rw [tSeq27_succ, Nat.add_sub_cancel_left]; exact hdt_le
  · dsimp only
    refine ⟨?_, ?_⟩
    · intro hall_t
      rcases hsp_spec with ⟨hW_eq, ⟨rfl, _, hz_len⟩ | ⟨_, hall_f⟩⟩
      · have hW_rep : WSeq27 j = List.replicate z 0 := by simpa using hW_eq
        have hW_next : WSeq27 (j + 1) = [z + 1] ++ List.replicate (z + 3) 0 := by
          have hnext : whSeq27 (j + 1) =
              ([z + 1] ++ List.replicate (z + 3) 0, hSeq27 j - 2 * ↑(z + 1) - 5) := by
            rw [whSeq27_succ, hsp]; rfl
          exact congrArg Prod.fst hnext
        have hones : 2 * z + 5 ≤ tSeq27 j := by
          rw [hW_rep] at hrun_j
          exact m27_ones_lower_bound (tSeq27 j) z (hSeq27 j) hrun_j
        obtain ⟨i, hi_lt, hi_st, hi_tp⟩ := hbeep_branch rfl
        let s := tSeq27 j + i
        have hs_lo : tSeq27 j ≤ s := by dsimp [s]; omega
        have hs_hi : s < tSeq27 (j + 1) := by dsimp [s]; rw [tSeq27_succ]; omega
        refine ⟨hW_next, hones, s, hs_lo, hs_hi, ?_, ?_⟩
        · dsimp [s]; rw [run_add M27 (tSeq27 j) i, hrun_j]; exact hi_st
        · dsimp [s]; rw [run_add M27 (tSeq27 j) i, hrun_j]; exact hi_tp
      · rw [hall_t] at hall_f; nomatch hall_f
    · intro hall_f
      rcases hsp_spec.2 with ⟨_, hall_t, _⟩ | ⟨hstrip, _⟩
      · rw [hall_f] at hall_t; nomatch hall_t
      · obtain ⟨hYne, _⟩ := Worm.isStripped_iff.mp hstrip
        have hemp : Y.isEmpty = false := by
          cases Y with | nil => exact absurd rfl hYne | cons _ _ => rfl
        let r := sumList (Worm.B Y)
        have hW_next : WSeq27 (j + 1) = Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0 := by
          have hnext : whSeq27 (j + 1) =
              (Worm.cand Y (z + 1) ++ List.replicate (r + 1) 0, hSeq27 j - 4 - 2 * ↑r) := by
            rw [whSeq27_succ, hsp]; dsimp only; rw [hemp]; rfl
          exact congrArg Prod.fst hnext
        refine ⟨⟨r + 1, by omega, hW_next⟩, ?_⟩
        intro s hs_lo hs_hi
        rw [tSeq27_succ] at hs_hi
        let d := s - tSeq27 j
        have hs_eq : s = tSeq27 j + d := by dsimp [d]; omega
        have hd_lt : d < stepDt27 j := by dsimp [d]; omega
        rw [hs_eq, run_add M27 (tSeq27 j) d, hrun_j]
        exact hquiet_branch hYne d hd_lt

theorem le_tSeq27 : (j : Nat) → j ≤ tSeq27 j
  | 0     => by simp
  | j + 1 => by
    have ih := le_tSeq27 j
    have hlt := (m27_trajectory j).2.1
    omega

/-- `M27` executes the single marked transition `(qMark27 = 16, symMark27 = false)`
    at arbitrarily large times (`¬ Quasihalts`). -/
theorem m27_marked_infinitely_often (N : Nat) :
    ∃ s : Nat, N ≤ s ∧
      (Spec.run M27 s).state = some qMark27 ∧
      (Spec.run M27 s).tape (Spec.run M27 s).head = symMark27 := by
  have hstep : ∀ i : Nat, Worm.isAllZero (WSeq27 (N + i)) = false →
      let (Y, z) := Worm.splitTrailingZeros (WSeq27 (N + i))
      ∃ m p : Nat, z + 1 ≤ m ∧ WSeq27 (N + i + 1) = Worm.cand Y m ++ List.replicate p 0 := by
    intro i hall_f
    have htr := (m27_trajectory (N + i)).2.2.2
    rcases hsp : Worm.splitTrailingZeros (WSeq27 (N + i)) with ⟨Y, z⟩
    rw [hsp] at htr
    obtain ⟨⟨pPad, _, hW_eq⟩, _⟩ := htr.2 hall_f
    exact ⟨z + 1, pPad, Nat.le_refl _, hW_eq⟩
  obtain ⟨D, _, hD_zero⟩ := Worm.padded_traj_battle_terminates (fun i => WSeq27 (N + i)) hstep
  have htr := (m27_trajectory (N + D)).2.2.2
  rcases hsp : Worm.splitTrailingZeros (WSeq27 (N + D)) with ⟨Y, z⟩
  rw [hsp] at htr
  obtain ⟨_, _, s, hs_lo, _, hs_st, hs_tp⟩ := htr.1 hD_zero
  have hND_le : N ≤ tSeq27 (N + D) := Nat.le_trans (by omega : N ≤ N + D) (le_tSeq27 (N + D))
  exact ⟨s, Nat.le_trans hND_le hs_lo, hs_st, hs_tp⟩

#print axioms parse_machine27
#print axioms m27_entry
#print axioms m27_numStates
#print axioms m27_isTotal
#print axioms m27_run_374
#print axioms m27_restart
#print axioms m27_positive
#print axioms m27_trajectory
#print axioms m27_marked_infinitely_often

end BeeperPA.Machine27Marked

import BuchholzBeeper.Prelude
import BuchholzBeeper.Machine59.Table

/-!
# Three-Capsule Forward Bisimulation (`M60` / `Role` → `M59`)

Formalizes the exact 3-capsule transient detour surgery from `PAIRED-DETOUR59.md` and
`verify-paired-detour59.cjs`:
1. Named-role configurations `RConfig`, licensed role transitions `rStep`, local capsule
   custody `CustodyOk`, and mark-free role trajectories `RStepsNoMark`.
2. Direct projection `rStepsNoMark_to_M60` (`1 : 1` steps, mark-free) onto `M60`.
3. Exact 4-branch local capsule analysis (`4/0` 2-vs-2; `26/1` nonbare 2-vs-2;
   `26/1` bare 3-vs-9 `+6`; `34/0` 3-vs-5 `+2`) and ordinary-arm equivalence, yielding
   `rStepsNoMark_to_M59` (`n ≤ n59` steps, mark-free, identical head and `Int → Bool` tape).
4. Abstract role-level simulation contract `RoleSimulatesBuchholzHydra` with one-shot
   lifts `.toM60 : SimulatesBuchholzHydra M60 3 false` and
   `.toM59 : SimulatesBuchholzHydra M59 3 false`.
-/

set_option autoImplicit false

namespace BuchholzBeeper.Machine59

open PALogic.Spec
open BuchholzOrdinals
open scoped BuchholzOrdinals.StrictCondBare

/-! ## 1. Role Configurations, Custody Invariant, and `RStepsNoMark` -/

structure RConfig where
  role : Role
  head : Int
  tape : Int → Bool

def initRConfig : RConfig :=
  { role := .TailFirstTag, head := 0, tape := fun _ => false }

def setTape (T : Int → Bool) (p : Int) (w : Bool) : Int → Bool :=
  fun x => if x = p then w else T x

@[simp] theorem setTape_same (T : Int → Bool) (p : Int) (w : Bool) :
    setTape T p w p = w := by
  unfold setTape; rw [if_pos rfl]

theorem setTape_ne (T : Int → Bool) {p x : Int} (w : Bool) (hne : x ≠ p) :
    setTape T p w x = T x := by
  unfold setTape; rw [if_neg hne]

theorem setTape_noop (T : Int → Bool) (p : Int) {w : Bool} (h : T p = w) :
    setTape T p w = T := by
  funext x
  unfold setTape
  by_cases hx : x = p
  · subst hx; rw [if_pos rfl, h]
  · rw [if_neg hx]

theorem setTape_overwrite (T : Int → Bool) (p : Int) (w1 w2 : Bool) :
    setTape (setTape T p w1) p w2 = setTape T p w2 := by
  funext x
  unfold setTape
  by_cases hx : x = p
  · subst hx; simp
  · simp [hx]

theorem setTape_comm (T : Int → Bool) {p1 p2 : Int} (w1 w2 : Bool) (hne : p1 ≠ p2) :
    setTape (setTape T p1 w1) p2 w2 = setTape (setTape T p2 w2) p1 w1 := by
  funext x
  unfold setTape
  by_cases hx1 : x = p1
  · subst hx1
    rw [if_neg hne, if_pos rfl, if_pos rfl]
  · by_cases hx2 : x = p2
    · subst hx2
      rw [if_pos rfl, if_neg hx1, if_pos rfl]
    · rw [if_neg hx2, if_neg hx1, if_neg hx1, if_neg hx2]

def rStep (rc : RConfig) : Option RConfig :=
  match namedStep rc.role (rc.tape rc.head) with
  | none => none
  | some (w, d, r') =>
    some { role := r', head := d.stepHead rc.head, tape := setTape rc.tape rc.head w }

/-- Local tape-custody preconditions at the three capsule entry roles (`PAIRED-DETOUR59.md`). -/
def CustodyOk (rc : RConfig) : Prop :=
  (rc.role = .EndCaseV → rc.tape rc.head = false → rc.tape (rc.head - 1) = true) ∧
  (rc.role = .RecoverHFinalV → rc.tape rc.head = true → rc.tape (rc.head - 1) = false →
    rc.tape (rc.head + 1) = true ∧ rc.tape (rc.head + 2) = false) ∧
  (rc.role = .ZeroTail2 → rc.tape rc.head = false →
    rc.tape (rc.head + 1) = false ∧ rc.tape (rc.head + 2) = false)

theorem custodyOk_of_nonEntry {rc : RConfig}
    (h : (rc.role != .EndCaseV && rc.role != .RecoverHFinalV && rc.role != .ZeroTail2) = true) :
    CustodyOk rc := by
  simp only [Bool.and_eq_true, bne_iff_ne] at h
  exact ⟨fun he => absurd he h.1.1, fun hr => absurd hr h.1.2, fun hz => absurd hz h.2⟩

/-- `n`-step licensed, mark-free, custody-respecting `Role` execution. -/
inductive RStepsNoMark : Nat → RConfig → RConfig → Prop where
  | refl (rc : RConfig) : RStepsNoMark 0 rc rc
  | step {n : Nat} {rc rc1 rc2 : RConfig} :
      rStep rc = some rc1 →
      ¬ (rc.role = .RenewTestT ∧ rc.tape rc.head = false) →
      CustodyOk rc →
      RStepsNoMark n rc1 rc2 →
      RStepsNoMark (n + 1) rc rc2

theorem RStepsNoMark.trans {m n : Nat} {rc1 rc2 rc3 : RConfig}
    (h1 : RStepsNoMark m rc1 rc2) (h2 : RStepsNoMark n rc2 rc3) :
    RStepsNoMark (m + n) rc1 rc3 := by
  induction h1 with
  | refl _ => simpa using h2
  | @step k a b _ hs hnm hc _ ih =>
    have hadd : k + 1 + n = (k + n) + 1 := by omega
    rw [hadd]
    exact .step hs hnm hc (ih h2)

/-! ## 2. Coupling to `M60` and `M59` (`shiftState`) -/

def shiftState (q : Nat) : Nat :=
  if q < 8 then q else q - 1

def NotMarkCfg (c : Config) : Prop :=
  ¬ (c.state = some 3 ∧ c.tape c.head = false)

def Coupled60 (rc : RConfig) (c : Config) : Prop :=
  ∃ q : Fin 60,
    c.state = some q.val ∧ c.head = rc.head ∧ c.tape = rc.tape ∧ inBlock q rc.role = true

def Coupled59 (rc : RConfig) (c : Config) : Prop :=
  ∃ q : Fin 60,
    q.val ≠ 8 ∧
    c.state = some (shiftState q.val) ∧
    c.head = rc.head ∧
    c.tape = rc.tape ∧
    inBlock q rc.role = true

theorem initConfig_coupled60 : Coupled60 initRConfig (initConfig M60) :=
  ⟨⟨0, by decide⟩, rfl, rfl, rfl, by decide⟩

theorem initConfig_coupled59 : Coupled59 initRConfig (initConfig M59) :=
  ⟨⟨0, by decide⟩, by decide, rfl, rfl, rfl, by decide⟩

/-! ## 3. Direct Lift `RStepsNoMark` → `M60` -/

theorem rStep_to_M60 {rc rc' : RConfig} {c : Config}
    (hs : rStep rc = some rc')
    (hc : Coupled60 rc c) :
    Coupled60 rc' (step M60 c) ∧
      ((c.state = some 3 ∧ c.tape c.head = false) ↔
       (rc.role = .RenewTestT ∧ rc.tape rc.head = false)) := by
  rcases hc with ⟨q, hst, hhd, htp, hin⟩
  unfold rStep at hs
  cases hns : namedStep rc.role (rc.tape rc.head) with
  | none => rw [hns] at hs; nomatch hs
  | some val =>
    rcases val with ⟨w, d, r'⟩
    rw [hns] at hs
    injection hs with hrc'
    subst hrc'
    obtain ⟨q', hdelta, hin', hmark⟩ := inBlock_namedStep_projects hin hns
    have hcb : c.tape c.head = rc.tape rc.head := by rw [htp, hhd]
    have hstep := step_of_delta (M := M60) hst (by rw [hcb]; exact hdelta)
    refine ⟨⟨q', ?_, ?_, ?_, hin'⟩, ?_⟩
    · rw [hstep]
    · rw [hstep, hhd]
    · rw [hstep, htp, hhd]; rfl
    · rw [hst, hcb]
      constructor
      · rintro ⟨hq3, hb0⟩
        injection hq3 with hqv
        exact hmark.mp ⟨hqv, hb0⟩
      · intro hrm
        rcases hmark.mpr hrm with ⟨hqv, hb0⟩
        exact ⟨congrArg some hqv, hb0⟩

theorem rStepsNoMark_to_M60 {n : Nat} {rc1 rc2 : RConfig} {c1 : Config}
    (h : RStepsNoMark n rc1 rc2)
    (hc1 : Coupled60 rc1 c1) :
    Coupled60 rc2 (runFrom M60 n c1) ∧
      (∀ i : Nat, i < n → NotMarkCfg (runFrom M60 i c1)) := by
  induction h generalizing c1 with
  | refl _ =>
    exact ⟨hc1, fun _ hi => nomatch hi⟩
  | @step k a b _ hs hnm _ _ ih =>
    obtain ⟨hcb, hmark⟩ := rStep_to_M60 hs hc1
    obtain ⟨hcf, hquiet⟩ := ih hcb
    refine ⟨by simpa [runFrom_succ] using hcf, ?_⟩
    intro i hi
    cases i with
    | zero =>
      dsimp only [runFrom_zero, NotMarkCfg]
      exact fun hm => hnm (hmark.mp hm)
    | succ j =>
      simp only [runFrom_succ]
      exact hquiet j (by omega)

/-! ## 4. Finite Check Lemmas on Cover Blocks and `M59` Ordinary Arms -/

def isCapMid1 (r : Role) : Bool :=
  r == .EndPos0 || r == .ZeroTail3 || r == .HoldOpenT

def isCapEndForbidden (r : Role) : Bool :=
  r == .EndPos0 || r == .ZeroTail3 || r == .HoldOpenT || r == .FindDonestep0 || r == .BackToEnd

theorem isCapMid1_of_not_endForbidden {r : Role} (h : isCapEndForbidden r = false) :
    isCapMid1 r = false := by
  unfold isCapEndForbidden isCapMid1 at *
  simp only [Bool.or_eq_false_iff] at h ⊢
  exact ⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩

def isCapsuleTrigger (q : Nat) (b : Bool) : Bool :=
  (q == 4 && !b) || (q == 26 && b) || (q == 34 && !b)

private def checkOrdinaryArm (q : Fin 60) (b : Bool) : Bool :=
  if q.val == 8 || (q.val == 25 && b) || isCapsuleTrigger q.val b then true
  else
    match delta M60 q.val b, delta M59 (shiftState q.val) b with
    | some { write := w60, dir := d60, next := some q60' },
      some { write := w59, dir := d59, next := some q59' } =>
      (q60' != 8) && (w59 == w60) && (d59 == d60) && (q59' == shiftState q60') &&
      (decide (shiftState q.val = 3 ∧ b = false) == decide (q.val = 3 ∧ b = false))
    | _, _ => false

private theorem ordinary_arms_ok :
    allFin60.all (fun q => checkOrdinaryArm q false && checkOrdinaryArm q true) = true := by
  decide

theorem delta_M59_of_ordinary {q q' : Fin 60} {b w : Bool} {d : Dir}
    (hq8 : q.val ≠ 8)
    (h25 : ¬ (q.val = 25 ∧ b = true))
    (htrig : isCapsuleTrigger q.val b = false)
    (hd60 : delta M60 q.val b = some { write := w, dir := d, next := some q'.val }) :
    q'.val ≠ 8 ∧
    delta M59 (shiftState q.val) b =
      some { write := w, dir := d, next := some (shiftState q'.val) } ∧
    ((shiftState q.val = 3 ∧ b = false) ↔ (q.val = 3 ∧ b = false)) := by
  have h1 := List.all_eq_true.mp ordinary_arms_ok q (List.mem_finRange q)
  simp only [Bool.and_eq_true] at h1
  have hb : checkOrdinaryArm q b = true := by
    cases b
    · exact h1.1
    · exact h1.2
  unfold checkOrdinaryArm at hb
  have hcond : (q.val == 8 || (q.val == 25 && b) || isCapsuleTrigger q.val b) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
    refine ⟨⟨hq8, ?_⟩, htrig⟩
    cases b with
    | false => exact Bool.and_false _
    | true =>
      simp only [Bool.and_true, beq_eq_false_iff_ne]
      exact fun hq25 => h25 ⟨hq25, rfl⟩
  rw [hcond, if_neg (by decide), hd60] at hb
  cases hd59 : delta M59 (shiftState q.val) b with
  | none => rw [hd59] at hb; nomatch hb
  | some tr59 =>
    rcases tr59 with ⟨w59, d59, nxt59⟩
    cases nxt59 with
    | none => rw [hd59] at hb; nomatch hb
    | some q59' =>
      rw [hd59] at hb
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_decide] at hb
      rcases hb with ⟨⟨⟨⟨hq'8, hw⟩, hd⟩, hq59⟩, hmark⟩
      subst hw; subst hd; subst hq59
      exact ⟨hq'8, rfl, hmark⟩

private def checkOrdinaryRoleTarget (q : Fin 60) (r : Role) (b : Bool) : Bool :=
  if isCapsuleTrigger q.val b then true
  else
    match namedStep r b with
    | none => true
    | some (_, _, r') => !isCapMid1 r'

private theorem ordinary_role_targets_ok :
    allFin60.all (fun q => (blockRoles q).all (fun r =>
      checkOrdinaryRoleTarget q r false && checkOrdinaryRoleTarget q r true)) = true := by
  decide

theorem not_capMid1_of_ordinary_step {q : Fin 60} {r r' : Role} {b w : Bool} {d : Dir}
    (hin : inBlock q r = true)
    (htrig : isCapsuleTrigger q.val b = false)
    (hns : namedStep r b = some (w, d, r')) :
    isCapMid1 r' = false := by
  have h1 := List.all_eq_true.mp ordinary_role_targets_ok q (List.mem_finRange q)
  have h2 := List.all_eq_true.mp h1 r (List.contains_iff_mem.mp hin)
  simp only [Bool.and_eq_true] at h2
  have hb : checkOrdinaryRoleTarget q r b = true := by
    cases b
    · exact h2.1
    · exact h2.2
  unfold checkOrdinaryRoleTarget at hb
  rw [htrig, if_neg (by decide), hns] at hb
  simpa using hb

theorem not_block25_true_of_not_mid1 {q : Fin 60} {r r' : Role} {b w : Bool} {d : Dir}
    (hin : inBlock q r = true)
    (hmid : isCapMid1 r = false)
    (hns : namedStep r b = some (w, d, r')) :
    ¬ (q.val = 25 ∧ b = true) := by
  rintro ⟨hq25, rfl⟩
  have hq : q = ⟨25, by decide⟩ := Fin.ext hq25
  subst hq
  change ([Role.HoldOpenT, Role.Root5] : List Role).contains r = true at hin
  rcases List.mem_cons.mp (List.contains_iff_mem.mp hin) with rfl | hrest
  · unfold isCapMid1 at hmid; simp at hmid
  · rcases List.mem_cons.mp hrest with rfl | hnil
    · simp [namedStep] at hns
    · nomatch hnil

theorem role_of_block4 {q : Fin 60} {r : Role}
    (hq4 : q.val = 4) (hin : inBlock q r = true) : r = .EndCaseV := by
  have hq : q = ⟨4, by decide⟩ := Fin.ext hq4
  subst hq
  change ([Role.EndCaseV] : List Role).contains r = true at hin
  rw [List.contains_iff_mem] at hin
  simpa using hin

theorem role_of_block26_true {q : Fin 60} {r r' : Role} {w : Bool} {d : Dir}
    (hq26 : q.val = 26) (hin : inBlock q r = true)
    (hns : namedStep r true = some (w, d, r')) : r = .RecoverHFinalV := by
  have hq : q = ⟨26, by decide⟩ := Fin.ext hq26
  subst hq
  change ([Role.BankWestV, Role.RecoverHFinalV] : List Role).contains r = true at hin
  rcases List.mem_cons.mp (List.contains_iff_mem.mp hin) with rfl | hrest
  · simp [namedStep] at hns
  · rcases List.mem_cons.mp hrest with rfl | hnil
    · rfl
    · nomatch hnil

theorem role_of_block34_false {q : Fin 60} {r r' : Role} {w : Bool} {d : Dir}
    (hq34 : q.val = 34) (hin : inBlock q r = true)
    (hns : namedStep r false = some (w, d, r')) : r = .ZeroTail2 := by
  have hq : q = ⟨34, by decide⟩ := Fin.ext hq34
  subst hq
  change ([Role.EnterE, Role.ZeroTail2] : List Role).contains r = true at hin
  rcases List.mem_cons.mp (List.contains_iff_mem.mp hin) with rfl | hrest
  · simp [namedStep] at hns
  · rcases List.mem_cons.mp hrest with rfl | hnil
    · rfl
    · nomatch hnil

/-! ## 5. Mark-Free Multi-Step `M59` Helper & Exact Capsule Executions -/

def Steps59NoMark (k : Nat) (c1 c2 : Config) : Prop :=
  runFrom M59 k c1 = c2 ∧ ∀ i : Nat, i < k → NotMarkCfg (runFrom M59 i c1)

theorem steps59_refl (c : Config) : Steps59NoMark 0 c c :=
  ⟨rfl, fun _ hi => nomatch hi⟩

theorem steps59_trans {m n : Nat} {c1 c2 c3 : Config}
    (h1 : Steps59NoMark m c1 c2) (h2 : Steps59NoMark n c2 c3) :
    Steps59NoMark (m + n) c1 c3 := by
  refine ⟨by rw [runFrom_add, h1.1, h2.1], ?_⟩
  intro i hi
  rcases Nat.lt_or_ge i m with hlt | hge
  · exact h1.2 i hlt
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hge
    rw [runFrom_add, h1.1]
    exact h2.2 j (by omega)

theorem steps59_step {k q q' : Nat} {h : Int} {T : Int → Bool} {b w : Bool} {d : Dir} {cf : Config}
    (hqm : ¬ (q = 3 ∧ b = false))
    (hb : T h = b)
    (hd : delta M59 q b = some { write := w, dir := d, next := some q' })
    (hk : Steps59NoMark k { state := some q', head := d.stepHead h, tape := setTape T h w } cf) :
    Steps59NoMark (k + 1) { state := some q, head := h, tape := T } cf := by
  have hstep : step M59 { state := some q, head := h, tape := T } =
      { state := some q', head := d.stepHead h, tape := setTape T h w } := by
    have hcb : ({ state := some q, head := h, tape := T } : Config).tape h = b := hb
    rw [step_of_delta (M := M59) (q := q) rfl (by rw [hcb]; exact hd)]
    rfl
  refine ⟨by rw [runFrom_succ, hstep, hk.1], ?_⟩
  intro i hi
  cases i with
  | zero =>
    dsimp only [runFrom_zero, NotMarkCfg]
    rintro ⟨hst, htp⟩
    injection hst with hq3
    rw [hb] at htp
    exact hqm ⟨hq3, htp⟩
  | succ j =>
    rw [runFrom_succ, hstep]
    exact hk.2 j (by omega)

/-- Capsule `4/0` in `M59` (2 moves: `4/0 -> 24/1 -> 14`). -/
theorem m59_cap_4_0 {h : Int} {T : Int → Bool}
    (h0 : T h = false) (hm1 : T (h - 1) = true) :
    Steps59NoMark 2
      { state := some 4, head := h, tape := T }
      { state := some 14, head := h - 2, tape := T } := by
  refine steps59_step (by decide) h0 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop T h h0]
  refine steps59_step (by decide) hm1 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop T (h - 1) hm1]
  have hh : h - 1 - 1 = h - 2 := by omega
  rw [hh]
  exact steps59_refl _

/-- Capsule `26/1` nonbare in `M59` (2 moves: `25/1 -> 17/1 -> 29`). -/
theorem m59_cap_26_1_nonbare {h : Int} {T : Int → Bool}
    (h0 : T h = true) (hm1 : T (h - 1) = true) :
    Steps59NoMark 2
      { state := some 25, head := h, tape := T }
      { state := some 29, head := h, tape := setTape T (h - 1) false } := by
  refine steps59_step (by decide) h0 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop T h h0]
  refine steps59_step (by decide) hm1 rfl ?_
  dsimp only [Dir.stepHead]
  have hh : h - 1 + 1 = h := by omega
  rw [hh]
  exact steps59_refl _

/-- Capsule `26/1` bare in `M59` (9 moves: `25/1 -> 17/0 -> 28/1 -> 1/1 -> 4/0 -> 24/1 -> 14/0 -> 24/0 -> 15/1 -> 8`). -/
theorem m59_cap_26_1_bare {h : Int} {T : Int → Bool}
    (h0 : T h = true) (hm1 : T (h - 1) = false)
    (hp1 : T (h + 1) = true) (hp2 : T (h + 2) = false) :
    Steps59NoMark 9
      { state := some 25, head := h, tape := T }
      { state := some 8, head := h + 1, tape := setTape T (h - 1) true } := by
  -- step 0: q=25 at h, read 1 -> w=1, L, q=17
  refine steps59_step (by decide) h0 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop T h h0]
  -- step 1: q=17 at h-1, read 0 -> w=0, R, q=28
  refine steps59_step (by decide) hm1 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop T (h - 1) hm1]
  have hh1 : h - 1 + 1 = h := by omega
  rw [hh1]
  -- step 2: q=28 at h, read 1 -> w=0, R, q=1
  refine steps59_step (by decide) h0 rfl ?_
  dsimp only [Dir.stepHead]
  -- step 3: q=1 at h+1, read 1 -> w=1, R, q=4
  have hr3 : setTape T h false (h + 1) = true := by
    rw [setTape_ne T false (by omega), hp1]
  refine steps59_step (by decide) hr3 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop _ (h + 1) hr3]
  have hh3 : h + 1 + 1 = h + 2 := by omega
  rw [hh3]
  -- step 4: q=4 at h+2, read 0 -> w=0, L, q=24
  have hr4 : setTape T h false (h + 2) = false := by
    rw [setTape_ne T false (by omega), hp2]
  refine steps59_step (by decide) hr4 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop _ (h + 2) hr4]
  have hh4 : h + 2 - 1 = h + 1 := by omega
  rw [hh4]
  -- step 5: q=24 at h+1, read 1 -> w=1, L, q=14
  refine steps59_step (by decide) hr3 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop _ (h + 1) hr3]
  have hh5 : h + 1 - 1 = h := by omega
  rw [hh5]
  -- step 6: q=14 at h, read 0 -> w=1, L, q=24
  refine steps59_step (by decide) (setTape_same T h false) rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_overwrite, setTape_noop T h h0]
  -- step 7: q=24 at h-1, read 0 -> w=1, R, q=15
  refine steps59_step (by decide) hm1 rfl ?_
  dsimp only [Dir.stepHead]
  rw [hh1]
  -- step 8: q=15 at h, read 1 -> w=1, R, q=8
  have hr8 : setTape T (h - 1) true h = true := by
    rw [setTape_ne T true (by omega), h0]
  refine steps59_step (by decide) hr8 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop _ h hr8]
  exact steps59_refl _

/-- Capsule `34/0` in `M59` (5 moves: `33/0 -> 46/0 -> 54/0 -> 41/1 -> 50/0 -> 22`). -/
theorem m59_cap_34_0 {h : Int} {T : Int → Bool}
    (h0 : T h = false) (hp1 : T (h + 1) = false) (hp2 : T (h + 2) = false) :
    Steps59NoMark 5
      { state := some 33, head := h, tape := T }
      { state := some 22, head := h - 1, tape := setTape (setTape T h true) (h + 1) true } := by
  -- step 0: q=33 at h, read 0 -> w=0, R, q=46
  refine steps59_step (by decide) h0 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop T h h0]
  -- step 1: q=46 at h+1, read 0 -> w=1, R, q=54
  refine steps59_step (by decide) hp1 rfl ?_
  dsimp only [Dir.stepHead]
  have hh1 : h + 1 + 1 = h + 2 := by omega
  rw [hh1]
  -- step 2: q=54 at h+2, read 0 -> w=0, L, q=41
  have hr2 : setTape T (h + 1) true (h + 2) = false := by
    rw [setTape_ne T true (by omega), hp2]
  refine steps59_step (by decide) hr2 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_noop _ (h + 2) hr2]
  have hh2 : h + 2 - 1 = h + 1 := by omega
  rw [hh2]
  -- step 3: q=41 at h+1, read 1 -> w=1, L, q=50
  refine steps59_step (by decide) (setTape_same T (h + 1) true) rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_overwrite]
  have hh3 : h + 1 - 1 = h := by omega
  rw [hh3]
  -- step 4: q=50 at h, read 0 -> w=1, L, q=22
  have hr4 : setTape T (h + 1) true h = false := by
    rw [setTape_ne T true (by omega), h0]
  refine steps59_step (by decide) hr4 rfl ?_
  dsimp only [Dir.stepHead]
  rw [setTape_comm T true true (by omega)]
  exact steps59_refl _

/-! ## 6. Main Capsule Forward Bisimulation (`rStepsNoMark_to_M59`) -/

theorem rStepsNoMark_to_M59 :
    ∀ (n : Nat) {rc1 rc2 : RConfig} {c1 : Config},
      RStepsNoMark n rc1 rc2 →
      Coupled59 rc1 c1 →
      isCapMid1 rc1.role = false →
      isCapEndForbidden rc2.role = false →
      ∃ n59 : Nat,
        n ≤ n59 ∧
        Coupled59 rc2 (runFrom M59 n59 c1) ∧
        (∀ i : Nat, i < n59 → NotMarkCfg (runFrom M59 i c1)) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro a rc2 c1 hsteps hc1 hmid hend
    cases hsteps with
    | refl _ =>
      exact ⟨0, Nat.le_refl 0, hc1, fun _ hi => nomatch hi⟩
    | @step k _ rcMid _ hs1 hnm1 hcust1 htail1 =>
      rcases hc1 with ⟨q, hq8, hst, hhd, htp, hin⟩
      have hc1_eq : c1 = { state := some (shiftState q.val), head := a.head, tape := a.tape } := by
        cases c1; dsimp only at hst hhd htp; subst hst; subst hhd; subst htp; rfl
      subst hc1_eq
      unfold rStep at hs1
      cases hns1 : namedStep a.role (a.tape a.head) with
      | none => rw [hns1] at hs1; nomatch hs1
      | some val1 =>
        rcases val1 with ⟨w1, d1, r1⟩
        rw [hns1] at hs1
        injection hs1 with hrcMid
        subst hrcMid
        by_cases htrig : isCapsuleTrigger q.val (a.tape a.head) = true
        · -- One of the three capsule trigger arms `(4, false)`, `(26, true)`, `(34, false)`
          have hcases : (q.val = 4 ∧ a.tape a.head = false) ∨
              (q.val = 26 ∧ a.tape a.head = true) ∨
              (q.val = 34 ∧ a.tape a.head = false) := by
            unfold isCapsuleTrigger at htrig
            cases hb : a.tape a.head
            · rw [hb] at htrig
              simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false,
                Bool.or_eq_true, beq_iff_eq] at htrig
              rcases htrig with h4 | h34
              · exact .inl ⟨h4, rfl⟩
              · exact .inr (.inr ⟨h34, rfl⟩)
            · rw [hb] at htrig
              simp only [Bool.not_true, Bool.and_false, Bool.and_true, Bool.false_or,
                Bool.or_false, beq_iff_eq] at htrig
              exact .inr (.inl ⟨htrig, rfl⟩)
          rcases hcases with ⟨hq4, hb0⟩ | ⟨hq26, hb1⟩ | ⟨hq34, hb0⟩
          · -- Capsule `4/0`
            have harole : a.role = .EndCaseV := role_of_block4 hq4 hin
            rw [harole, hb0] at hns1
            simp only [namedStep, Option.some.injEq, Prod.mk.injEq] at hns1
            rcases hns1 with ⟨rfl, rfl, rfl⟩
            dsimp only [Dir.stepHead] at htail1
            rw [setTape_noop a.tape a.head hb0] at htail1
            cases htail1 with
            | refl _ =>
              unfold isCapEndForbidden at hend; simp at hend
            | @step k2 _ rcAfter2 _ hs2 _ _ htail2 =>
              have hm1 : a.tape (a.head - 1) = true := hcust1.1 harole hb0
              unfold rStep at hs2
              dsimp only at hs2
              rw [hm1] at hs2
              simp only [namedStep, Option.some.injEq] at hs2
              subst hs2
              dsimp only [Dir.stepHead] at htail2
              rw [setTape_noop a.tape (a.head - 1) hm1] at htail2
              have hh2 : a.head - 1 - 1 = a.head - 2 := by omega
              rw [hh2] at htail2
              have hsh4 : shiftState q.val = 4 := by rw [hq4]; rfl
              rw [hsh4]
              have hcap := m59_cap_4_0 hb0 hm1
              have hcAfter : Coupled59
                  { role := .Root4, head := a.head - 2, tape := a.tape }
                  { state := some 14, head := a.head - 2, tape := a.tape } :=
                ⟨⟨15, by decide⟩, by decide, rfl, rfl, rfl, rfl⟩
              obtain ⟨nRest, hleRest, hcFin, hqRest⟩ :=
                ih k2 (by omega) htail2 hcAfter rfl hend
              have htot := steps59_trans hcap ⟨rfl, hqRest⟩
              exact ⟨2 + nRest, by omega, by rwa [← htot.1] at hcFin, htot.2⟩
          · -- Capsule `26/1`
            have harole : a.role = .RecoverHFinalV := role_of_block26_true hq26 hin (by rwa [hb1] at hns1)
            rw [harole, hb1] at hns1
            simp only [namedStep, Option.some.injEq, Prod.mk.injEq] at hns1
            rcases hns1 with ⟨rfl, rfl, rfl⟩
            dsimp only [Dir.stepHead] at htail1
            rw [setTape_noop a.tape a.head hb1] at htail1
            cases htail1 with
            | refl _ =>
              unfold isCapEndForbidden at hend; simp at hend
            | @step k2 _ rcAfter2 _ hs2 _ _ htail2 =>
              have hsh26 : shiftState q.val = 25 := by rw [hq26]; rfl
              rw [hsh26]
              cases hbm1 : a.tape (a.head - 1) with
              | true =>
                -- Nonbare `26/1` (2 moves)
                unfold rStep at hs2
                dsimp only at hs2
                rw [hbm1] at hs2
                simp only [namedStep, Option.some.injEq] at hs2
                subst hs2
                dsimp only [Dir.stepHead] at htail2
                have hh2 : a.head - 1 + 1 = a.head := by omega
                rw [hh2] at htail2
                have hcap := m59_cap_26_1_nonbare hb1 hbm1
                have hcAfter : Coupled59
                    { role := .SrcV, head := a.head, tape := setTape a.tape (a.head - 1) false }
                    { state := some 29, head := a.head, tape := setTape a.tape (a.head - 1) false } :=
                  ⟨⟨30, by decide⟩, by decide, rfl, rfl, rfl, rfl⟩
                obtain ⟨nRest, hleRest, hcFin, hqRest⟩ :=
                  ih k2 (by omega) htail2 hcAfter rfl hend
                have htot := steps59_trans hcap ⟨rfl, hqRest⟩
                exact ⟨2 + nRest, by omega, by rwa [← htot.1] at hcFin, htot.2⟩
              | false =>
                -- Bare `26/1` (3 moves in Role/M60, 9 moves in M59)
                obtain ⟨hp1, hp2⟩ := hcust1.2.1 harole hb1 hbm1
                unfold rStep at hs2
                dsimp only at hs2
                rw [hbm1] at hs2
                simp only [namedStep, Option.some.injEq] at hs2
                subst hs2
                dsimp only [Dir.stepHead] at htail2
                have hh2 : a.head - 1 + 1 = a.head := by omega
                rw [hh2] at htail2
                cases htail2 with
                | refl _ =>
                  unfold isCapEndForbidden at hend; simp at hend
                | @step k3 _ rcAfter3 _ hs3 _ _ htail3 =>
                  unfold rStep at hs3
                  dsimp only at hs3
                  have hr_h : setTape a.tape (a.head - 1) true a.head = true := by
                    rw [setTape_ne a.tape true (by omega), hb1]
                  rw [hr_h] at hs3
                  simp only [namedStep, Option.some.injEq] at hs3
                  subst hs3
                  dsimp only [Dir.stepHead] at htail3
                  rw [setTape_noop (setTape a.tape (a.head - 1) true) a.head hr_h] at htail3
                  have hcap := m59_cap_26_1_bare hb1 hbm1 hp1 hp2
                  have hcAfter : Coupled59
                      { role := .FindDone, head := a.head + 1, tape := setTape a.tape (a.head - 1) true }
                      { state := some 8, head := a.head + 1, tape := setTape a.tape (a.head - 1) true } :=
                    ⟨⟨9, by decide⟩, by decide, rfl, rfl, rfl, rfl⟩
                  obtain ⟨nRest, hleRest, hcFin, hqRest⟩ :=
                    ih k3 (by omega) htail3 hcAfter rfl hend
                  have htot := steps59_trans hcap ⟨rfl, hqRest⟩
                  exact ⟨9 + nRest, by omega, by rwa [← htot.1] at hcFin, htot.2⟩
          · -- Capsule `34/0` (3 moves in Role/M60, 5 moves in M59)
            have harole : a.role = .ZeroTail2 := role_of_block34_false hq34 hin (by rwa [hb0] at hns1)
            obtain ⟨hp1, hp2⟩ := hcust1.2.2 harole hb0
            rw [harole, hb0] at hns1
            simp only [namedStep, Option.some.injEq, Prod.mk.injEq] at hns1
            rcases hns1 with ⟨rfl, rfl, rfl⟩
            dsimp only [Dir.stepHead] at htail1
            cases htail1 with
            | refl _ =>
              unfold isCapEndForbidden at hend; simp at hend
            | @step k2 _ rcAfter2 _ hs2 _ _ htail2 =>
              unfold rStep at hs2
              dsimp only at hs2
              have hr_p1 : setTape a.tape a.head true (a.head + 1) = false := by
                rw [setTape_ne a.tape true (by omega), hp1]
              rw [hr_p1] at hs2
              simp only [namedStep, Option.some.injEq] at hs2
              subst hs2
              dsimp only [Dir.stepHead] at htail2
              have hh2 : a.head + 1 - 1 = a.head := by omega
              rw [hh2] at htail2
              cases htail2 with
              | refl _ =>
                unfold isCapEndForbidden at hend; simp at hend
              | @step k3 _ rcAfter3 _ hs3 _ _ htail3 =>
                unfold rStep at hs3
                dsimp only at hs3
                have hr_h : setTape (setTape a.tape a.head true) (a.head + 1) true a.head = true := by
                  rw [setTape_ne _ true (by omega), setTape_same]
                rw [hr_h] at hs3
                simp only [namedStep, Option.some.injEq] at hs3
                subst hs3
                dsimp only [Dir.stepHead] at htail3
                rw [setTape_noop _ a.head hr_h] at htail3
                have hsh34 : shiftState q.val = 33 := by rw [hq34]; rfl
                rw [hsh34]
                have hcap := m59_cap_34_0 hb0 hp1 hp2
                have hcAfter : Coupled59
                    { role := .ReturnFromNewTile0
                    , head := a.head - 1
                    , tape := setTape (setTape a.tape a.head true) (a.head + 1) true }
                    { state := some 22
                    , head := a.head - 1
                    , tape := setTape (setTape a.tape a.head true) (a.head + 1) true } :=
                  ⟨⟨23, by decide⟩, by decide, rfl, rfl, rfl, rfl⟩
                obtain ⟨nRest, hleRest, hcFin, hqRest⟩ :=
                  ih k3 (by omega) htail3 hcAfter rfl hend
                have htot := steps59_trans hcap ⟨rfl, hqRest⟩
                exact ⟨5 + nRest, by omega, by rwa [← htot.1] at hcFin, htot.2⟩
        · -- Ordinary non-capsule arm (`1` step in Role/M60, `1` step in M59)
          have htrig_f : isCapsuleTrigger q.val (a.tape a.head) = false :=
            Bool.eq_false_iff.mpr htrig
          have h25 := not_block25_true_of_not_mid1 hin hmid hns1
          obtain ⟨q', hd60, hin', hmark60⟩ := inBlock_namedStep_projects hin hns1
          obtain ⟨hq'8, hd59, hmark59⟩ := delta_M59_of_ordinary hq8 h25 htrig_f hd60
          have hmid' := not_capMid1_of_ordinary_step hin htrig_f hns1
          have hnm59 : ¬ (shiftState q.val = 3 ∧ a.tape a.head = false) :=
            fun hm => hnm1 (hmark60.mp (hmark59.mp hm))
          have hcMid : Coupled59
              { role := r1, head := d1.stepHead a.head, tape := setTape a.tape a.head w1 }
              { state := some (shiftState q'.val)
              , head := d1.stepHead a.head
              , tape := setTape a.tape a.head w1 } :=
            ⟨q', hq'8, rfl, rfl, rfl, hin'⟩
          obtain ⟨nRest, hleRest, hcFin, hqRest⟩ :=
            ih k (by omega) htail1 hcMid hmid' hend
          have h1step := steps59_step hnm59 rfl hd59 ⟨rfl, hqRest⟩
          exact ⟨nRest + 1, by omega, by rwa [← h1step.1] at hcFin, h1step.2⟩

/-! ## 7. Single Marked Step (`(RenewTestT, false)`) & Full `SimulatesBuchholzHydra` Lifts -/

theorem markStep_coupled60 {rc : RConfig} {c : Config}
    (hc : Coupled60 rc c)
    (hr : rc.role = .RenewTestT)
    (hb : rc.tape rc.head = false) :
    (c.state = some 3 ∧ c.tape c.head = false) ∧
    Coupled60
      { role := .Root0, head := rc.head - 1, tape := setTape rc.tape rc.head true }
      (step M60 c) := by
  rcases hc with ⟨q, hst, hhd, htp, hin⟩
  rw [hr] at hin
  have hq3 : q = ⟨3, by decide⟩ := (inBlock_RenewTestT_unique q).mp hin
  subst hq3
  have hcb : c.tape c.head = false := by rw [htp, hhd, hb]
  have hstep := step_of_delta (M := M60) hst (by rw [hcb]; decide : delta M60 3 (c.tape c.head) = some (trL1 7))
  refine ⟨⟨hst, hcb⟩, ⟨⟨7, by decide⟩, ?_, ?_, ?_, rfl⟩⟩
  · rw [hstep]
  · rw [hstep, hhd]; rfl
  · rw [hstep, htp, hhd]; rfl

theorem markStep_coupled59 {rc : RConfig} {c : Config}
    (hc : Coupled59 rc c)
    (hr : rc.role = .RenewTestT)
    (hb : rc.tape rc.head = false) :
    (c.state = some 3 ∧ c.tape c.head = false) ∧
    Coupled59
      { role := .Root0, head := rc.head - 1, tape := setTape rc.tape rc.head true }
      (step M59 c) := by
  rcases hc with ⟨q, _, hst, hhd, htp, hin⟩
  rw [hr] at hin
  have hq3 : q = ⟨3, by decide⟩ := (inBlock_RenewTestT_unique q).mp hin
  subst hq3
  dsimp only [shiftState] at hst
  have hcb : c.tape c.head = false := by rw [htp, hhd, hb]
  have hstep := step_of_delta (M := M59) hst (by rw [hcb]; decide : delta M59 3 (c.tape c.head) = some (trL1 7))
  refine ⟨⟨hst, hcb⟩, ⟨⟨7, by decide⟩, by decide, ?_, ?_, ?_, rfl⟩⟩
  · rw [hstep]; rfl
  · rw [hstep, hhd]; rfl
  · rw [hstep, htp, hhd]; rfl

/-- Role-level Hydra simulation contract that lifts simultaneously to `M60` and `M59`. -/
structure RoleSimulatesBuchholzHydra where
  AtRole : RConfig → OT → Nat → Prop
  hRoleSafe : ∀ {rc : RConfig} {a : OT} {p : Nat},
    AtRole rc a p → isCapEndForbidden rc.role = false
  hBoot :
    ∃ (nPre nPost : Nat) (rcMark rcMount : RConfig),
      0 < nPost ∧
      RStepsNoMark nPre initRConfig rcMark ∧
      rcMark.role = .RenewTestT ∧
      rcMark.tape rcMark.head = false ∧
      RStepsNoMark nPost
        { role := .Root0, head := rcMark.head - 1, tape := setTape rcMark.tape rcMark.head true }
        rcMount ∧
      AtRole rcMount (seed 1) 0
  hWork : ∀ {rc : RConfig} {a a' : OT} {p p' : Nat} {isOm : Bool},
    AtRole rc a p → InT0 a → hydraStep a p = some (a', p', isOm) →
    ∃ (n : Nat) (rc' : RConfig),
      0 < n ∧ RStepsNoMark n rc rc' ∧ AtRole rc' a' p'
  hRenew : ∀ {rc : RConfig} {p : Nat},
    AtRole rc [] p →
    ∃ (nPre nPost : Nat) (rcMark rcNext : RConfig),
      0 < nPost ∧
      RStepsNoMark nPre rc rcMark ∧
      rcMark.role = .RenewTestT ∧
      rcMark.tape rcMark.head = false ∧
      RStepsNoMark nPost
        { role := .Root0, head := rcMark.head - 1, tape := setTape rcMark.tape rcMark.head true }
        rcNext ∧
      AtRole rcNext (seed (p + 1)) 0

/-- Lift `RoleSimulatesBuchholzHydra` directly to `SimulatesBuchholzHydra M60 3 false`. -/
noncomputable def RoleSimulatesBuchholzHydra.toM60 (S : RoleSimulatesBuchholzHydra) :
    SimulatesBuchholzHydra M60 3 false :=
  let nPre := S.hBoot.choose
  let hB1 := S.hBoot.choose_spec
  let nPost := hB1.choose
  let hB2 := hB1.choose_spec
  let rcMark := hB2.choose
  let hB3 := hB2.choose_spec
  let rcMount := hB3.choose
  let ⟨hnPost, hPre, hrMark, hbMark, hPost, hAtMount⟩ := hB3.choose_spec
  let ⟨hcMark, hqPre⟩ := rStepsNoMark_to_M60 hPre initConfig_coupled60
  let ⟨hBeepMark, hcRoot⟩ := markStep_coupled60 hcMark hrMark hbMark
  let ⟨hcMount, hqPost⟩ := rStepsNoMark_to_M60 hPost hcRoot
  { AtState := fun t a p => ∃ rc : RConfig, Coupled60 rc (run M60 t) ∧ S.AtRole rc a p
  , tBootMark := nPre
  , tBootMount := nPre + 1 + nPost
  , hBootOrder := by omega
  , hBootBeep := by
      unfold MarkedBeepAt
      rwa [run_eq_runFrom M60 nPre]
  , hBootQuiet := by
      intro t ht hne
      unfold MarkedBeepAt
      rcases Nat.lt_or_ge t nPre with hlt | hge
      · rw [run_eq_runFrom M60 t]
        exact hqPre t hlt
      · have hgt : nPre + 1 ≤ t := by omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hgt
        rw [run_add M60 (nPre + 1) j]
        have hstep1 : run M60 (nPre + 1) = step M60 (runFrom M60 nPre (initConfig M60)) := by
          rw [run, run_eq_runFrom M60 nPre]
        rw [hstep1]
        exact hqPost j (by omega)
  , hBootMount := by
      refine ⟨rcMount, ?_, hAtMount⟩
      have hrun : run M60 (nPre + 1 + nPost) =
          runFrom M60 nPost (step M60 (runFrom M60 nPre (initConfig M60))) := by
        rw [run_add M60 (nPre + 1) nPost, run, run_eq_runFrom M60 nPre]
      rwa [hrun]
  , hWork := by
      intro t a a' p p' isOm ⟨rc, hc, hat⟩ hinT hstep
      obtain ⟨n, rc', hn, hrsteps, hat'⟩ := S.hWork hat hinT hstep
      obtain ⟨hc', hquiet⟩ := rStepsNoMark_to_M60 hrsteps hc
      refine ⟨t + n, by omega, ?_, ⟨rc', ?_, hat'⟩⟩
      · intro s hle hlt
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
        unfold MarkedBeepAt
        rw [run_add M60 t j]
        exact hquiet j (by omega)
      · rwa [run_add M60 t n]
  , hRenew := by
      intro t p ⟨rc, hc, hat⟩
      obtain ⟨rPre, rPost, rMark, rNext, hrPostPos, hsPre, hrRole, hrBit, hsPost, hatNext⟩ :=
        S.hRenew hat
      obtain ⟨hcRMark, hqRPre⟩ := rStepsNoMark_to_M60 hsPre hc
      obtain ⟨hBeepR, hcRRoot⟩ := markStep_coupled60 hcRMark hrRole hrBit
      obtain ⟨hcRNext, hqRPost⟩ := rStepsNoMark_to_M60 hsPost hcRRoot
      refine ⟨t + rPre, t + rPre + 1 + rPost, by omega, by omega, ?_, ?_, ?_⟩
      · unfold MarkedBeepAt
        rwa [run_add M60 t rPre]
      · intro s hle hlt hne
        unfold MarkedBeepAt
        rcases Nat.lt_or_ge s (t + rPre) with hslt | hsge
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [run_add M60 t j]
          exact hqRPre j (by omega)
        · have hsgt : t + rPre + 1 ≤ s := by omega
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hsgt
          have hbase : run M60 (t + rPre + 1 + j) =
              runFrom M60 j (step M60 (runFrom M60 rPre (run M60 t))) := by
            rw [run_add M60 (t + rPre + 1) j, run, run_add M60 t rPre]
          rw [hbase]
          exact hqRPost j (by omega)
      · refine ⟨rNext, ?_, hatNext⟩
        have hbase : run M60 (t + rPre + 1 + rPost) =
            runFrom M60 rPost (step M60 (runFrom M60 rPre (run M60 t))) := by
          rw [run_add M60 (t + rPre + 1) rPost, run, run_add M60 t rPre]
        rwa [hbase] }

/-- Lift `RoleSimulatesBuchholzHydra` directly to `SimulatesBuchholzHydra M59 3 false`
    via the 3-capsule transient detour bisimulation! -/
noncomputable def RoleSimulatesBuchholzHydra.toM59 (S : RoleSimulatesBuchholzHydra) :
    SimulatesBuchholzHydra M59 3 false :=
  let hB1 := S.hBoot.choose_spec
  let nPost := hB1.choose
  let hB2 := hB1.choose_spec
  let rcMark := hB2.choose
  let hB3 := hB2.choose_spec
  let rcMount := hB3.choose
  let ⟨hnPost, hPre, hrMark, hbMark, hPost, hAtMount⟩ := hB3.choose_spec
  let hMarkEndOk : isCapEndForbidden rcMark.role = false := by rw [hrMark]; decide
  let hPre59 := rStepsNoMark_to_M59 S.hBoot.choose hPre initConfig_coupled59 rfl hMarkEndOk
  let nPre59 := hPre59.choose
  let ⟨_, hcMark59, hqPre59⟩ := hPre59.choose_spec
  let ⟨hBeepMark59, hcRoot59⟩ := markStep_coupled59 hcMark59 hrMark hbMark
  let hPost59 := rStepsNoMark_to_M59 nPost hPost hcRoot59 rfl (S.hRoleSafe hAtMount)
  let nPost59 := hPost59.choose
  let ⟨hlePost59, hcMount59, hqPost59⟩ := hPost59.choose_spec
  { AtState := fun t a p => ∃ rc : RConfig, Coupled59 rc (run M59 t) ∧ S.AtRole rc a p
  , tBootMark := nPre59
  , tBootMount := nPre59 + 1 + nPost59
  , hBootOrder := by omega
  , hBootBeep := by
      unfold MarkedBeepAt
      rwa [run_eq_runFrom M59 nPre59]
  , hBootQuiet := by
      intro t ht hne
      unfold MarkedBeepAt
      rcases Nat.lt_or_ge t nPre59 with hlt | hge
      · rw [run_eq_runFrom M59 t]
        exact hqPre59 t hlt
      · have hgt : nPre59 + 1 ≤ t := by omega
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hgt
        rw [run_add M59 (nPre59 + 1) j]
        have hstep1 : run M59 (nPre59 + 1) = step M59 (runFrom M59 nPre59 (initConfig M59)) := by
          rw [run, run_eq_runFrom M59 nPre59]
        rw [hstep1]
        exact hqPost59 j (by omega)
  , hBootMount := by
      refine ⟨rcMount, ?_, hAtMount⟩
      have hrun : run M59 (nPre59 + 1 + nPost59) =
          runFrom M59 nPost59 (step M59 (runFrom M59 nPre59 (initConfig M59))) := by
        rw [run_add M59 (nPre59 + 1) nPost59, run, run_eq_runFrom M59 nPre59]
      rwa [hrun]
  , hWork := by
      intro t a a' p p' isOm ⟨rc, hc, hat⟩ hinT hstep
      obtain ⟨n, rc', hn, hrsteps, hat'⟩ := S.hWork hat hinT hstep
      have hmid0 := isCapMid1_of_not_endForbidden (S.hRoleSafe hat)
      have hend' := S.hRoleSafe hat'
      obtain ⟨n59, hle59, hc', hquiet59⟩ := rStepsNoMark_to_M59 n hrsteps hc hmid0 hend'
      refine ⟨t + n59, by omega, ?_, ⟨rc', ?_, hat'⟩⟩
      · intro s hle hlt
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
        unfold MarkedBeepAt
        rw [run_add M59 t j]
        exact hquiet59 j (by omega)
      · rwa [run_add M59 t n59]
  , hRenew := by
      intro t p ⟨rc, hc, hat⟩
      obtain ⟨rPre, rPost, rMark, rNext, hrPostPos, hsPre, hrRole, hrBit, hsPost, hatNext⟩ :=
        S.hRenew hat
      have hmid0 := isCapMid1_of_not_endForbidden (S.hRoleSafe hat)
      have hRMarkEnd : isCapEndForbidden rMark.role = false := by rw [hrRole]; decide
      obtain ⟨rPre59, _, hcRMark, hqRPre⟩ :=
        rStepsNoMark_to_M59 rPre hsPre hc hmid0 hRMarkEnd
      obtain ⟨hBeepR, hcRRoot⟩ := markStep_coupled59 hcRMark hrRole hrBit
      obtain ⟨rPost59, hleRPost, hcRNext, hqRPost⟩ :=
        rStepsNoMark_to_M59 rPost hsPost hcRRoot rfl (S.hRoleSafe hatNext)
      refine ⟨t + rPre59, t + rPre59 + 1 + rPost59, by omega, by omega, ?_, ?_, ?_⟩
      · unfold MarkedBeepAt
        rwa [run_add M59 t rPre59]
      · intro s hle hlt hne
        unfold MarkedBeepAt
        rcases Nat.lt_or_ge s (t + rPre59) with hslt | hsge
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hle
          rw [run_add M59 t j]
          exact hqRPre j (by omega)
        · have hsgt : t + rPre59 + 1 ≤ s := by omega
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hsgt
          have hbase : run M59 (t + rPre59 + 1 + j) =
              runFrom M59 j (step M59 (runFrom M59 rPre59 (run M59 t))) := by
            rw [run_add M59 (t + rPre59 + 1) j, run, run_add M59 t rPre59]
          rw [hbase]
          exact hqRPost j (by omega)
      · refine ⟨rNext, ?_, hatNext⟩
        have hbase : run M59 (t + rPre59 + 1 + rPost59) =
            runFrom M59 rPost59 (step M59 (runFrom M59 rPre59 (run M59 t))) := by
          rw [run_add M59 (t + rPre59 + 1) rPost59, run, run_add M59 t rPre59]
        rwa [hbase] }

end BuchholzBeeper.Machine59

import BeeperPA.Spec

/-!
# Uniform Semantic Faithfulness of First-Order PA Beeping Encodings

Proves for an arbitrary `M : Spec.Machine` and `qBeep : Nat`:
1. Equivalence of infinite beeping (`BeepsInfinitelyOften`) and unbounded beep
   accumulation (`BeepsInfinitelyManyTimes`).
2. Self-contained Euclidean Bézout and Chinese Remainder Theorem (`finiteBeta`)
   for Gödel's `β`-predicate (`import Init` only).
3. Exact two-half-tape numeric simulation of `Spec.run` and `Spec.beepCount`.
4. Uniform semantic faithfulness of `beepAtForm`, `beepAtNumeralForm`,
   `beepsInfinitelyOftenForm`, `seenByForm`, and `beepsInfinitelyManyTimesForm`.
-/
set_option autoImplicit false

namespace BeeperPA

namespace PATrace
open Spec Spec.PA Spec.TraceEncoding

/-! ## 1. Beep Counter Lemmas -/

theorem optState_beq_some_iff (s : Option Nat) (q : Nat) :
    (s == some q) = true ↔ s = some q := by
  cases s with
  | none =>
    constructor <;> intro h <;> cases h
  | some q' =>
    change (q' == q) = true ↔ some q' = some q
    rw [beq_iff_eq]
    exact ⟨congrArg some, Option.some.inj⟩

theorem beepCount_succ_of_beep {M : Machine} {qBeep t : Nat}
    (h : BeepAt M qBeep t) :
    beepCount M qBeep (t + 1) = beepCount M qBeep t + 1 := by
  have hb : ((run M (t + 1)).state == some qBeep) = true :=
    (optState_beq_some_iff _ _).mpr h
  simp only [beepCount, hb, ite_true]

theorem beepCount_succ_of_not_beep {M : Machine} {qBeep t : Nat}
    (h : ¬ BeepAt M qBeep t) :
    beepCount M qBeep (t + 1) = beepCount M qBeep t := by
  have hb : ((run M (t + 1)).state == some qBeep) = false :=
    Bool.eq_false_iff.mpr fun ht => h ((optState_beq_some_iff _ _).mp ht)
  simp [beepCount, hb]

theorem beepCount_mono (M : Machine) (qBeep : Nat) {t₁ t₂ : Nat} (h : t₁ ≤ t₂) :
    beepCount M qBeep t₁ ≤ beepCount M qBeep t₂ := by
  induction t₂ with
  | zero =>
    have h0 : t₁ = 0 := by omega
    subst h0
    exact Nat.le_refl _
  | succ t₂ ih =>
    by_cases heq : t₁ = t₂ + 1
    · subst heq; exact Nat.le_refl _
    · have hle : t₁ ≤ t₂ := by omega
      simp only [beepCount]
      exact Nat.le_trans (ih hle) (Nat.le_add_right _ _)

theorem beepCount_lt_imp_exists_beep {M : Machine} {qBeep N T : Nat}
    (h : beepCount M qBeep N < beepCount M qBeep T) :
    ∃ t : Nat, N ≤ t ∧ t < T ∧ BeepAt M qBeep t := by
  induction T with
  | zero =>
    simp [beepCount] at h
  | succ t ih =>
    by_cases hb : BeepAt M qBeep t
    · by_cases hN : N ≤ t
      · exact ⟨t, hN, Nat.lt_succ_self t, hb⟩
      · have hle : t + 1 ≤ N := by omega
        have hm := beepCount_mono M qBeep hle
        omega
    · rw [beepCount_succ_of_not_beep hb] at h
      obtain ⟨t', hN, ht', hb'⟩ := ih h
      exact ⟨t', hN, by omega, hb'⟩

/-! ## 2. PA Formula & Term Evaluation Helpers -/

theorem eval_num (env : Env) (n : Nat) : (Term.num n).eval env = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [Term.num, Term.eval, ih]

theorem vars_num (n : Nat) : (Term.num n).vars = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Term.num, Term.vars] using ih

theorem eval_update_of_not_mem (env : Env) (t : Term) (x v : Nat)
    (hx : x ∉ t.vars) : t.eval (env.update x v) = t.eval env := by
  induction t with
  | var i =>
    have hne : i ≠ x := by
      intro h; apply hx; subst h; simp [Term.vars]
    simp [Term.eval, Env.update, hne]
  | zero => rfl
  | succ t ih =>
    simp only [Term.vars] at hx
    simp [Term.eval, ih hx]
  | add t u iht ihu =>
    simp only [Term.vars, List.mem_append, not_or] at hx
    simp [Term.eval, iht hx.1, ihu hx.2]
  | mul t u iht ihu =>
    simp only [Term.vars, List.mem_append, not_or] at hx
    simp [Term.eval, iht hx.1, ihu hx.2]

theorem eval_update_of_vars_lt (env : Env) (t : Term) (bound x v : Nat)
    (ht : ∀ w ∈ t.vars, w < bound) (hx : bound ≤ x) :
    t.eval (env.update x v) = t.eval env := by
  apply eval_update_of_not_mem
  intro hmem
  have hlt := ht x hmem
  omega

theorem top_holds (env : Env) : Form.top.holds env ↔ True := by
  simp [Form.top, Form.holds, Term.eval]

theorem bot_holds (env : Env) : Form.bot.holds env ↔ False := by
  simp [Form.bot, Form.holds, Term.eval]

theorem or_holds (env : Env) (p q : Form) :
    (Form.or p q).holds env ↔ (p.holds env ∨ q.holds env) := by
  change (¬ p.holds env → q.holds env) ↔ (p.holds env ∨ q.holds env)
  constructor
  · intro h
    by_cases hp : p.holds env
    · exact .inl hp
    · exact .inr (h hp)
  · intro h hnp
    rcases h with hp | hq
    · exact False.elim (hnp hp)
    · exact hq

theorem and_holds (env : Env) (p q : Form) :
    (Form.and p q).holds env ↔ (p.holds env ∧ q.holds env) := by
  change ¬ (p.holds env → ¬ q.holds env) ↔ (p.holds env ∧ q.holds env)
  constructor
  · intro h
    by_cases hp : p.holds env
    · by_cases hq : q.holds env
      · exact ⟨hp, hq⟩
      · exact False.elim (h (fun _ => hq))
    · exact False.elim (h (fun hp' => False.elim (hp hp')))
  · rintro ⟨hp, hq⟩ himp
    exact himp hp hq

theorem iff_holds (env : Env) (p q : Form) :
    (Form.iff p q).holds env ↔ (p.holds env ↔ q.holds env) := by
  unfold Form.iff
  rw [and_holds]
  change (p.holds env → q.holds env) ∧ (q.holds env → p.holds env) ↔ _
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

theorem ex_holds (env : Env) (x : Nat) (p : Form) :
    (Form.ex x p).holds env ↔ ∃ v : Nat, p.holds (env.update x v) := by
  change ¬ (∀ v : Nat, ¬ p.holds (env.update x v)) ↔ ∃ v : Nat, p.holds (env.update x v)
  constructor
  · intro h
    exact Classical.byContradiction fun hnex =>
      h (fun v hp => hnex ⟨v, hp⟩)
  · rintro ⟨v, hp⟩ hall
    exact hall v hp

theorem le_holds (env : Env) (t u : Term) :
    (Form.le t u).holds env ↔ t.eval env ≤ u.eval env := by
  change t.eval env < u.eval env + 1 ↔ t.eval env ≤ u.eval env
  omega

theorem bAll_holds (env : Env) (x : Nat) (bound : Term) (p : Form)
    (hx : x ∉ bound.vars) :
    (Form.bAll x bound p).holds env ↔ ∀ v : Nat, v < bound.eval env → p.holds (env.update x v) := by
  change (∀ v : Nat, (Term.var x).eval (env.update x v) < bound.eval (env.update x v) →
      p.holds (env.update x v)) ↔ _
  constructor
  · intro h v hv
    apply h v
    rw [eval_update_of_not_mem env bound x v hx]
    simpa [Term.eval, Env.update] using hv
  · intro h v hv
    rw [eval_update_of_not_mem env bound x v hx] at hv
    simp only [Term.eval, Env.update, ite_true] at hv
    exact h v hv

theorem bEx_holds (env : Env) (x : Nat) (bound : Term) (p : Form)
    (hx : x ∉ bound.vars) :
    (Form.bEx x bound p).holds env ↔ ∃ v : Nat, v < bound.eval env ∧ p.holds (env.update x v) := by
  unfold Form.bEx
  rw [ex_holds]
  constructor
  · rintro ⟨v, hv⟩
    rw [and_holds] at hv
    obtain ⟨hlt, hp⟩ := hv
    change (Term.var x).eval (env.update x v) < bound.eval (env.update x v) at hlt
    rw [eval_update_of_not_mem env bound x v hx] at hlt
    simp only [Term.eval, Env.update, ite_true] at hlt
    exact ⟨v, hlt, hp⟩
  · rintro ⟨v, hlt, hp⟩
    refine ⟨v, (and_holds _ _ _).mpr ⟨?_, hp⟩⟩
    change (Term.var x).eval (env.update x v) < bound.eval (env.update x v)
    rw [eval_update_of_not_mem env bound x v hx]
    simpa [Term.eval, Env.update] using hlt

theorem conjList_holds (env : Env) (fs : List Form) :
    (conjList fs).holds env ↔ ∀ f ∈ fs, f.holds env := by
  induction fs with
  | nil =>
    simp [conjList, top_holds]
  | cons f fs ih =>
    cases fs with
    | nil =>
      simp [conjList]
    | cons g gs =>
      change (Form.and f (conjList (g :: gs))).holds env ↔ _
      rw [and_holds, ih]
      constructor
      · rintro ⟨hf, hrest⟩ x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hf
        · exact hrest x hmem
      · intro h
        exact ⟨h f (.head _), fun x hx => h x (.tail _ hx)⟩

theorem conjList3_holds (env : Env) (a b c : Form) :
    (conjList [a, b, c]).holds env ↔ a.holds env ∧ b.holds env ∧ c.holds env := by
  change (Form.and a (Form.and b c)).holds env ↔ _
  rw [and_holds, and_holds]

theorem conjList4_holds (env : Env) (a b c d : Form) :
    (conjList [a, b, c, d]).holds env ↔ a.holds env ∧ b.holds env ∧ c.holds env ∧ d.holds env := by
  change (Form.and a (Form.and b (Form.and c d))).holds env ↔ _
  rw [and_holds, and_holds, and_holds]

theorem disjList_holds (env : Env) (fs : List Form) :
    (disjList fs).holds env ↔ ∃ f ∈ fs, f.holds env := by
  induction fs with
  | nil =>
    simp [disjList, bot_holds]
  | cons f fs ih =>
    cases fs with
    | nil =>
      simp [disjList]
    | cons g gs =>
      change (Form.or f (disjList (g :: gs))).holds env ↔ _
      rw [or_holds, ih]
      constructor
      · rintro (hf | ⟨x, hx, hxh⟩)
        · exact ⟨f, .head _, hf⟩
        · exact ⟨x, .tail _ hx, hxh⟩
      · rintro ⟨x, hx, hxh⟩
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact .inl hxh
        · exact .inr ⟨x, hmem, hxh⟩

/-! ## 3. Euclidean Bézout, CRT, and Gödel's `β`-Predicate -/

def betaSlot (b c i x : Nat) : Prop :=
  x < 1 + (i + 1) * c ∧ ∃ q ≤ b, b = q * (1 + (i + 1) * c) + x

theorem betaSlot_exact (b c i x : Nat) :
    betaSlot b c i x ↔ x = b % (1 + (i + 1) * c) := by
  constructor
  · rintro ⟨hx, q, _, heq⟩
    rw [heq, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
  · intro h
    refine ⟨?_, b / (1 + (i + 1) * c), Nat.div_le_self _ _, ?_⟩
    · rw [h]
      exact Nat.mod_lt _ (by omega)
    · rw [h, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

theorem intBezout (m n : Nat) :
    ∃ x y : Int, x * (m : Int) + y * (n : Int) = (m.gcd n : Nat) := by
  by_cases H : m = 0
  · subst m
    exact ⟨0, 1, by simp⟩
  · obtain ⟨x, y, ih⟩ := intBezout (n % m) m
    refine ⟨y - x * ((n / m : Nat) : Int), x, ?_⟩
    rw [Nat.gcd_rec m n, ← ih]
    have divm : ((n % m : Nat) : Int) = (n : Int) - (m : Int) * ((n / m : Nat) : Int) := by
      have E := congrArg (fun j : Nat => (j : Int)) (Nat.mod_add_div n m)
      change ((n % m + m * (n / m) : Nat) : Int) = (n : Int) at E
      simp only [Int.natCast_add, Int.natCast_mul] at E
      omega
    rw [divm]
    simp only [Int.sub_mul, Int.mul_sub, Int.mul_assoc]
    rw [Int.mul_comm (((n / m : Nat) : Int)) (m : Int)]
    omega
termination_by m
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero H)

def modProd (M : Nat → Nat) : Nat → Nat
  | 0     => 1
  | k + 1 => modProd M k * M k

theorem modProd_dvd (M : Nat → Nat) (i k : Nat) (h : i < k) :
    M i ∣ modProd M k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [modProd]
    by_cases eq : i = k
    · subst k
      exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

theorem modProd_pos (M : Nat → Nat) (k : Nat) (P : ∀ i, 0 < M i) :
    0 < modProd M k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [modProd]
    exact Nat.mul_pos ih (P k)

theorem modProd_coprime (M : Nat → Nat) (k j : Nat) (h : k ≤ j)
    (P : ∀ i < j, Nat.Coprime (M i) (M j)) :
    Nat.Coprime (modProd M k) (M j) := by
  induction k with
  | zero => exact Nat.coprime_one_left _
  | succ k ih =>
    rw [modProd]
    exact (ih (by omega)).mul_left (P k (by omega))

theorem crtInt (M : Nat → Nat) (f : Nat → Nat) (k : Nat)
    (P : ∀ i j, i < j → j < k → Nat.Coprime (M i) (M j)) :
    ∃ x : Int, ∀ i < k, ∃ z : Int, x = (f i : Int) + z * (M i : Int) := by
  induction k with
  | zero => exact ⟨0, fun _ h => by omega⟩
  | succ k ih =>
    obtain ⟨x, old⟩ := ih (fun i j ij jk => P i j ij (by omega))
    let W := modProd M k
    obtain ⟨u, v, H⟩ := intBezout W (M k)
    have C : Nat.gcd W (M k) = 1 :=
      modProd_coprime M k k (Nat.le_refl _) (fun i ik => P i k ik (by omega))
    rw [C] at H
    let d := (f k : Int) - x
    let x' := x + (d * u) * (W : Int)
    refine ⟨x', ?_⟩
    intro i hi
    by_cases eq : i = k
    · subst i
      refine ⟨-(d * v), ?_⟩
      have A := congrArg (fun z : Int => d * z) H
      change d * (u * (W : Int) + v * (M k : Int)) = d * 1 at A
      simp only [Int.mul_add, ← Int.mul_assoc, Int.mul_one] at A
      change x + (d * u) * (W : Int) = (f k : Int) + -(d * v) * (M k : Int)
      rw [Int.neg_mul]
      dsimp [d] at A ⊢
      omega
    · have ik : i < k := by omega
      obtain ⟨z, ha⟩ := old i ik
      obtain ⟨p, hp⟩ := modProd_dvd M i k ik
      change W = M i * p at hp
      refine ⟨z + (d * u) * (p : Int), ?_⟩
      change x + (d * u) * (W : Int) = (f i : Int) + (z + (d * u) * (p : Int)) * (M i : Int)
      rw [ha, hp, Int.natCast_mul, Int.add_mul]
      have A : (d * u) * ((M i : Int) * (p : Int)) = ((d * u) * (p : Int)) * (M i : Int) := by
        rw [Int.mul_comm (M i : Int) (p : Int), ← Int.mul_assoc]
      rw [A]
      omega

def boundPrefix (f : Nat → Nat) : Nat → Nat
  | 0     => f 0
  | k + 1 => max (f (k + 1)) (boundPrefix f k)

theorem boundPrefix_spec (f : Nat → Nat) (i k : Nat) (h : i ≤ k) :
    f i ≤ boundPrefix f k := by
  induction k with
  | zero =>
    have E : i = 0 := by omega
    subst i
    exact Nat.le_refl _
  | succ k ih =>
    rw [boundPrefix]
    by_cases eq : i = k + 1
    · subst i; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)

def betaMod (c i : Nat) : Nat := 1 + (i + 1) * c

theorem betaMod_pos (c i : Nat) : 0 < betaMod c i := by
  unfold betaMod; omega

theorem betaMods_coprime (c i j : Nat) (ij : i < j) (div : j - i ∣ c) :
    Nat.Coprime (betaMod c i) (betaMod c j) := by
  let d := Nat.gcd (betaMod c i) (betaMod c j)
  have d₁ : d ∣ 1 + (i + 1) * c := Nat.gcd_dvd_left _ _
  have d₂ : d ∣ 1 + (j + 1) * c := Nat.gcd_dvd_right _ _
  have E : 1 + (j + 1) * c = (1 + (i + 1) * c) + (j - i) * c := by
    have eq : j + 1 = (i + 1) + (j - i) := by omega
    conv => lhs; rw [eq, Nat.add_mul]
    omega
  rw [E] at d₂
  have diff : d ∣ (j - i) * c := (Nat.dvd_add_iff_right d₁).mpr d₂
  have co : Nat.Coprime d c := by
    apply Nat.eq_one_of_dvd_one
    have g₁ := Nat.dvd_trans (Nat.gcd_dvd_left d c) d₁
    have g₂ := Nat.dvd_trans (Nat.gcd_dvd_right d c) (Nat.dvd_mul_left c (i + 1))
    exact (Nat.dvd_add_iff_left g₂).mpr g₁
  have dc := Nat.dvd_trans (co.dvd_of_dvd_mul_right diff) div
  apply Nat.eq_one_of_dvd_one
  have D := Nat.dvd_trans dc (Nat.dvd_mul_left c (i + 1))
  exact (Nat.dvd_add_iff_left D).mpr d₁

theorem finiteBeta (f : Nat → Nat) (t : Nat) :
    ∃ b c : Nat, ∀ i ≤ t, betaSlot b c i (f i) := by
  let F := modProd (fun i => i + 1) t
  let c := (1 + boundPrefix f t) * F
  let M := betaMod c
  have Fp : 0 < F := modProd_pos _ _ (by intro i; omega)
  have small : ∀ i ≤ t, f i < M i := by
    intro i hi
    have a := boundPrefix_spec f i t hi
    have cc : 1 + boundPrefix f t ≤ c := Nat.le_mul_of_pos_right _ Fp
    have I : c ≤ (i + 1) * c := Nat.le_mul_of_pos_left _ (by omega)
    unfold M betaMod
    omega
  have pair : ∀ i j, i < j → j < t + 1 → Nat.Coprime (M i) (M j) := by
    intro i j ij jt
    apply betaMods_coprime _ _ _ ij
    have Dj := modProd_dvd (fun i => i + 1) (j - i - 1) t (by omega)
    have E : j - i - 1 + 1 = j - i := by omega
    change j - i - 1 + 1 ∣ F at Dj
    rw [E] at Dj
    exact Nat.dvd_trans Dj (Nat.dvd_mul_left _ _)
  obtain ⟨z, H⟩ := crtInt M f (t + 1) pair
  let W := modProd M (t + 1)
  have Wp : 0 < W := modProd_pos _ _ (betaMod_pos c)
  let x := z % (W : Int)
  have xp : 0 ≤ x := Int.emod_nonneg _ (by omega)
  refine ⟨x.toNat, c, ?_⟩
  intro i hi
  have Fdiv := modProd_dvd M i (t + 1) (by omega)
  have Idiv : (M i : Int) ∣ (W : Int) := by
    obtain ⟨d, h⟩ := Fdiv
    exact ⟨(d : Int), by simpa only [Int.natCast_mul] using congrArg (fun n : Nat => (n : Int)) h⟩
  obtain ⟨q, h⟩ := H i (by omega)
  apply (betaSlot_exact _ _ _ _).mpr
  change f i = x.toNat % M i
  have nx : ((x.toNat : Nat) : Int) = x := by omega
  have A : ((f i : Nat) : Int) < (M i : Int) := by have p := small i hi; omega
  have eq : ((x.toNat % M i : Nat) : Int) = (f i : Int) := by
    rw [Int.natCast_emod, nx]
    change (z % (W : Int)) % (M i : Int) = (f i : Int)
    rw [Int.emod_emod_of_dvd _ Idiv, h, Int.add_mul_emod_self_right,
        Int.emod_eq_of_lt (by omega) A]
  omega

theorem betaForm_exact (env : Env) (b c idx val : Term)
    (hb : 11 ∉ b.vars) (hc : 11 ∉ c.vars) (hi : 11 ∉ idx.vars) (hv : 11 ∉ val.vars) :
    (betaForm b c idx val).holds env ↔
      betaSlot (b.eval env) (c.eval env) (idx.eval env) (val.eval env) := by
  unfold betaForm
  rw [and_holds, bEx_holds _ 11 (.succ b) _ hb]
  simp only [Form.holds, Term.eval, eval_num]
  constructor
  · rintro ⟨hlt, q, hqlt, heq⟩
    rw [eval_update_of_not_mem env b 11 q hb,
        eval_update_of_not_mem env idx 11 q hi,
        eval_update_of_not_mem env c 11 q hc,
        eval_update_of_not_mem env val 11 q hv] at heq
    simp only [Env.update, ite_true] at heq
    exact ⟨hlt, q, by omega, heq⟩
  · rintro ⟨hlt, q, hqle, heq⟩
    refine ⟨hlt, q, by omega, ?_⟩
    rw [eval_update_of_not_mem env b 11 q hb,
        eval_update_of_not_mem env idx 11 q hi,
        eval_update_of_not_mem env c 11 q hc,
        eval_update_of_not_mem env val 11 q hv]
    simpa [Env.update] using heq

/-! ## 4. Two-Half-Tape Numeric Simulation of `Spec.Machine` -/

structure NumConfig where
  s : Nat
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def pushBit (b : Bool) (rest : Nat) : Nat :=
  2 * rest + bitNat b

@[simp] theorem div_pushBit (b : Bool) (r : Nat) : pushBit b r / 2 = r := by
  cases b <;> simp [pushBit, bitNat] <;> omega

@[simp] theorem head_pushBit (b : Bool) (r : Nat) : (pushBit b r).testBit 0 = b := by
  cases b <;> simp [pushBit, bitNat, Nat.testBit_zero]

@[simp] theorem tail_pushBit (b : Bool) (r j : Nat) :
    (pushBit b r).testBit (j + 1) = r.testBit j := by
  rw [Nat.testBit_succ, div_pushBit]

def initNumConfig (M : Machine) : NumConfig :=
  ⟨M.entry + 1, 0, 0⟩

def numStep (M : Machine) (nc : NumConfig) : NumConfig :=
  match nc.s with
  | 0 => ⟨0, nc.l, nc.r⟩
  | q + 1 =>
    match lookupRow M.table q with
    | none => ⟨0, nc.l, nc.r⟩
    | some (tr0, tr1) =>
      let tr := if nc.r.testBit 0 then tr1 else tr0
      match tr.dir with
      | .R => ⟨optStateNat tr.next, pushBit tr.write nc.l, nc.r / 2⟩
      | .L => ⟨optStateNat tr.next, nc.l / 2,
               pushBit (nc.l.testBit 0) (pushBit tr.write (nc.r / 2))⟩

def numRun (M : Machine) : Nat → NumConfig
  | 0     => initNumConfig M
  | t + 1 => numStep M (numRun M t)

def Represents (nc : NumConfig) (c : Config) : Prop :=
  nc.s = optStateNat c.state ∧
  (∀ j : Nat, nc.l.testBit j = c.tape (c.head - 1 - (j : Int))) ∧
  (∀ j : Nat, nc.r.testBit j = c.tape (c.head + (j : Int)))

theorem init_represents (M : Machine) : Represents (initNumConfig M) (initConfig M) := by
  refine ⟨rfl, ?_, ?_⟩ <;> intro j <;> simp [initNumConfig, initConfig]

theorem numStep_represents (M : Machine) {nc : NumConfig} {c : Config}
    (h : Represents nc c) : Represents (numStep M nc) (step M c) := by
  obtain ⟨hs, hl, hr⟩ := h
  cases hst : c.state with
  | none =>
    rw [hst] at hs
    simp only [optStateNat] at hs
    simp [numStep, step, hst, hs, Represents, optStateNat, hl, hr]
  | some q =>
    rw [hst] at hs
    simp only [optStateNat] at hs
    cases hrow : lookupRow M.table q with
    | none =>
      simp [numStep, step, hst, hs, hrow, Represents, optStateNat, hl, hr]
    | some pair =>
      obtain ⟨tr0, tr1⟩ := pair
      have hread : nc.r.testBit 0 = c.tape c.head := by
        simpa using hr 0
      simp only [numStep, step, hst, hs, hrow, hread]
      let tr := if c.tape c.head then tr1 else tr0
      change Represents
        (match tr.dir with
         | .R => ⟨optStateNat tr.next, pushBit tr.write nc.l, nc.r / 2⟩
         | .L => ⟨optStateNat tr.next, nc.l / 2,
                  pushBit (nc.l.testBit 0) (pushBit tr.write (nc.r / 2))⟩)
        { state := tr.next
        , head  := tr.dir.stepHead c.head
        , tape  := fun p => if p = c.head then tr.write else c.tape p }
      cases hdir : tr.dir with
      | L =>
        simp only [Dir.stepHead]
        refine ⟨rfl, ?_, ?_⟩
        · intro j
          dsimp only
          rw [← Nat.testBit_succ, hl]
          have hne : c.head - 1 - 1 - (j : Int) ≠ c.head := by omega
          have heq : c.head - 1 - ((j + 1 : Nat) : Int) = c.head - 1 - 1 - (j : Int) := by omega
          rw [heq, if_neg hne]
        · intro j
          dsimp only
          cases j with
          | zero =>
            rw [head_pushBit, hl]
            have hne : c.head - 1 + ((0 : Nat) : Int) ≠ c.head := by omega
            have heq : c.head - 1 - ((0 : Nat) : Int) = c.head - 1 + ((0 : Nat) : Int) := by omega
            rw [heq, if_neg hne]
          | succ j =>
            rw [tail_pushBit]
            cases j with
            | zero =>
              rw [head_pushBit]
              have heq : c.head - 1 + ((0 + 1 : Nat) : Int) = c.head := by omega
              rw [if_pos heq]
            | succ j =>
              rw [tail_pushBit, ← Nat.testBit_succ, hr]
              have hne : c.head - 1 + ((j + 1 + 1 : Nat) : Int) ≠ c.head := by omega
              have heq : c.head + ((j + 1 : Nat) : Int) = c.head - 1 + ((j + 1 + 1 : Nat) : Int) := by omega
              rw [heq, if_neg hne]
      | R =>
        simp only [Dir.stepHead]
        refine ⟨rfl, ?_, ?_⟩
        · intro j
          dsimp only
          cases j with
          | zero =>
            rw [head_pushBit]
            have heq : c.head + 1 - 1 - ((0 : Nat) : Int) = c.head := by omega
            rw [if_pos heq]
          | succ j =>
            rw [tail_pushBit, hl]
            have hne : c.head + 1 - 1 - ((j + 1 : Nat) : Int) ≠ c.head := by omega
            have heq : c.head - 1 - (j : Int) = c.head + 1 - 1 - ((j + 1 : Nat) : Int) := by omega
            rw [heq, if_neg hne]
        · intro j
          dsimp only
          rw [← Nat.testBit_succ, hr]
          have hne : c.head + 1 + (j : Int) ≠ c.head := by omega
          have heq : c.head + ((j + 1 : Nat) : Int) = c.head + 1 + (j : Int) := by omega
          rw [heq, if_neg hne]

theorem numRun_represents (M : Machine) (t : Nat) :
    Represents (numRun M t) (run M t) := by
  induction t with
  | zero => exact init_represents M
  | succ t ih => exact numStep_represents M ih

theorem optStateNat_eq_succ_iff (s : Option Nat) (q : Nat) :
    optStateNat s = q + 1 ↔ s = some q := by
  cases s with
  | none => simp [optStateNat]
  | some q' =>
    simp only [optStateNat]
    exact ⟨fun h => congrArg some (by omega), fun h => by cases h; rfl⟩

theorem beepAt_iff_numRun (M : Machine) (qBeep t : Nat) :
    BeepAt M qBeep t ↔ (numRun M (t + 1)).s = qBeep + 1 := by
  unfold BeepAt
  rw [← optStateNat_eq_succ_iff, (numRun_represents M (t + 1)).1]

abbrev NumRow4 := NumConfig × Nat

def numStep4 (M : Machine) (qBeep : Nat) (row : NumRow4) : NumRow4 :=
  let nc' := numStep M row.1
  (nc', row.2 + if nc'.s = qBeep + 1 then 1 else 0)

def numRun4 (M : Machine) (qBeep : Nat) : Nat → NumRow4
  | 0     => (initNumConfig M, 0)
  | t + 1 => numStep4 M qBeep (numRun4 M qBeep t)

theorem numRun4_exact (M : Machine) (qBeep t : Nat) :
    (numRun4 M qBeep t).1 = numRun M t ∧
    (numRun4 M qBeep t).2 = beepCount M qBeep t := by
  induction t with
  | zero => exact ⟨rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by simp [numRun4, numStep4, numRun, h1], ?_⟩
    simp only [numRun4, numStep4, h1, h2]
    change beepCount M qBeep t + (if (numRun M (t + 1)).s = qBeep + 1 then 1 else 0) =
      beepCount M qBeep (t + 1)
    by_cases hb : BeepAt M qBeep t
    · have hs : (numRun M (t + 1)).s = qBeep + 1 := (beepAt_iff_numRun M qBeep t).mp hb
      rw [if_pos hs, beepCount_succ_of_beep hb]
    · have hs : (numRun M (t + 1)).s ≠ qBeep + 1 := fun h => hb ((beepAt_iff_numRun M qBeep t).mpr h)
      rw [if_neg hs, beepCount_succ_of_not_beep hb, Nat.add_zero]

/-! ## 5. Faithfulness of `stepForm3` and `countStepForm` -/

theorem lookupRow_none_iff (T : Table) (q : Nat) :
    lookupRow T q = none ↔ T.length ≤ q := by
  induction T generalizing q with
  | nil =>
    cases q <;> simp [lookupRow]
  | cons r rs ih =>
    cases q with
    | zero => simp [lookupRow]
    | succ q =>
      simp only [lookupRow, List.length_cons, ih q]
      omega

theorem tableArms_holds (env : Env) (baseQ : Nat) (T : Table) :
    (∃ f ∈ tableArms baseQ T, f.holds env) ↔
      ∃ d : Nat, ∃ tr0 tr1 : Trans,
        lookupRow T d = some (tr0, tr1) ∧
        ((transArmForm (baseQ + d) false tr0).holds env ∨
         (transArmForm (baseQ + d) true tr1).holds env) := by
  induction T generalizing baseQ with
  | nil =>
    constructor
    · rintro ⟨f, hmem, _⟩; cases hmem
    · rintro ⟨d, _, _, hlk, _⟩
      rw [(lookupRow_none_iff [] d).mpr (Nat.zero_le d)] at hlk
      cases hlk
  | cons row rest ih =>
    obtain ⟨tr0, tr1⟩ := row
    simp only [tableArms, List.mem_cons]
    constructor
    · rintro ⟨f, rfl | rfl | hmem, hf⟩
      · exact ⟨0, tr0, tr1, rfl, .inl (by simpa using hf)⟩
      · exact ⟨0, tr0, tr1, rfl, .inr (by simpa using hf)⟩
      · obtain ⟨d, a0, a1, hlk, harm⟩ := (ih (baseQ + 1)).mp ⟨f, hmem, hf⟩
        have hadd : baseQ + 1 + d = baseQ + (d + 1) := by omega
        rw [hadd] at harm
        exact ⟨d + 1, a0, a1, hlk, harm⟩
    · rintro ⟨d, a0, a1, hlk, harm⟩
      cases d with
      | zero =>
        simp only [lookupRow, Option.some.injEq, Prod.mk.injEq] at hlk
        obtain ⟨rfl, rfl⟩ := hlk
        simp only [Nat.add_zero] at harm
        rcases harm with h0 | h1
        · exact ⟨_, .inl rfl, h0⟩
        · exact ⟨_, .inr (.inl rfl), h1⟩
      | succ d =>
        simp only [lookupRow] at hlk
        have hadd : baseQ + (d + 1) = baseQ + 1 + d := by omega
        rw [hadd] at harm
        obtain ⟨f, hmem, hf⟩ := (ih (baseQ + 1)).mpr ⟨d, a0, a1, hlk, harm⟩
        exact ⟨f, .inr (.inr hmem), hf⟩

theorem parity_divmod2 (x u b : Nat) (hx : x = 2 * u + b) (hb : b < 2) :
    x / 2 = u ∧ x.testBit 0 = decide (b = 1) := by
  refine ⟨by omega, ?_⟩
  rw [Nat.testBit_zero]
  have hm : x % 2 = b := by omega
  rw [hm]

theorem transArmForm_holds (env : Env) (q : Nat) (readBit : Bool) (tr : Trans) :
    (transArmForm q readBit tr).holds env ↔
      env 12 = q + 1 ∧
      env 23 = bitNat readBit ∧
      env 16 = optStateNat tr.next ∧
      (match tr.dir with
       | .R => env 17 = 2 * env 13 + bitNat tr.write ∧ env 18 = env 21
       | .L => env 17 = env 20 ∧ env 18 = 2 * (2 * env 21 + bitNat tr.write) + env 22) := by
  unfold transArmForm
  rw [conjList4_holds]
  cases tr.dir <;> simp [and_holds, Form.holds, Term.eval, eval_num]

theorem stepForm3_exact (M : Machine) (env : Env) (nc nc' : NumConfig)
    (hs : env 12 = nc.s) (hl : env 13 = nc.l) (hr : env 14 = nc.r)
    (hs' : env 16 = nc'.s) (hl' : env 17 = nc'.l) (hr' : env 18 = nc'.r) :
    (stepForm3 M).holds env ↔ nc' = numStep M nc := by
  unfold stepForm3
  rw [bEx_holds _ 20 _ _ (by simp [Term.vars])]
  constructor
  · rintro ⟨u, hu, hrest⟩
    rw [bEx_holds _ 21 _ _ (by simp [Term.vars])] at hrest
    obtain ⟨v, hv, hrest⟩ := hrest
    rw [bEx_holds _ 22 _ _ (by simp [vars_num])] at hrest
    obtain ⟨bitL, hbitL, hrest⟩ := hrest
    rw [bEx_holds _ 23 _ _ (by simp [vars_num])] at hrest
    obtain ⟨bitR, hbitR, hrest⟩ := hrest
    simp only [Term.eval, eval_num, Env.update] at hu hv hbitL hbitR
    let e := (((env.update 20 u).update 21 v).update 22 bitL).update 23 bitR
    change (conjList _).holds e at hrest
    rw [conjList3_holds] at hrest
    obtain ⟨heqL, heqR, hdisj⟩ := hrest
    have he12 : e 12 = nc.s := by simp [e, Env.update, hs]
    have he13 : e 13 = nc.l := by simp [e, Env.update, hl]
    have he14 : e 14 = nc.r := by simp [e, Env.update, hr]
    have he16 : e 16 = nc'.s := by simp [e, Env.update, hs']
    have he17 : e 17 = nc'.l := by simp [e, Env.update, hl']
    have he18 : e 18 = nc'.r := by simp [e, Env.update, hr']
    have he20 : e 20 = u := by simp [e, Env.update]
    have he21 : e 21 = v := by simp [e, Env.update]
    have he22 : e 22 = bitL := by simp [e, Env.update]
    have he23 : e 23 = bitR := by simp [e, Env.update]
    simp only [Form.holds, Term.eval, eval_num, he13, he14, he20, he21, he22, he23] at heqL heqR
    obtain ⟨hdivL, htbL⟩ := parity_divmod2 nc.l u bitL heqL hbitL
    obtain ⟨hdivR, htbR⟩ := parity_divmod2 nc.r v bitR heqR hbitR
    have hbitNatL : bitNat (nc.l.testBit 0) = bitL := by
      rw [htbL]
      by_cases hb1 : bitL = 1 <;> simp [bitNat, hb1] <;> omega
    rw [disjList_holds] at hdisj
    obtain ⟨f, hmem, hf⟩ := hdisj
    simp only [List.mem_cons] at hmem
    rcases hmem with rfl | rfl | hmem
    · rw [conjList4_holds] at hf
      simp only [Form.holds, Term.eval, he12, he13, he14, he16, he17, he18] at hf
      obtain ⟨hs0, hs'0, hl'eq, hr'eq⟩ := hf
      cases nc; cases nc'
      dsimp at hs0 hs'0 hl'eq hr'eq ⊢
      subst hs0 hs'0 hl'eq hr'eq
      rfl
    · rw [conjList4_holds] at hf
      rw [le_holds] at hf
      simp only [Form.holds, Term.eval, eval_num, he12, he13, he14, he16, he17, he18] at hf
      obtain ⟨hoob, hs'0, hl'eq, hr'eq⟩ := hf
      cases hs_nc : nc.s with
      | zero => rw [hs_nc] at hoob; omega
      | succ q =>
        rw [hs_nc] at hoob
        have hnone : lookupRow M.table q = none := (lookupRow_none_iff M.table q).mpr (by omega)
        cases nc; cases nc'
        dsimp at hs_nc hs'0 hl'eq hr'eq ⊢
        subst hs_nc hs'0 hl'eq hr'eq
        simp [numStep, hnone]
    · obtain ⟨q, tr0, tr1, hlk, harm⟩ := (tableArms_holds e 0 M.table).mp ⟨f, hmem, hf⟩
      simp only [Nat.zero_add] at harm
      have checkArm (b : Bool) (tr : Trans) (htr : tr = if nc.r.testBit 0 then tr1 else tr0)
          (ha : (transArmForm q b tr).holds e) : nc' = numStep M nc := by
        rw [transArmForm_holds] at ha
        obtain ⟨hsq, _, hs'next, htape⟩ := ha
        rw [he12] at hsq
        rw [he16] at hs'next
        simp only [numStep, hsq, hlk, ← htr]
        cases hdir : tr.dir with
        | R =>
          rw [hdir] at htape
          rw [he17, he13, he18, he21] at htape
          cases nc'
          dsimp at hs'next htape ⊢
          rw [hs'next, htape.1, htape.2, hdivR]
          rfl
        | L =>
          rw [hdir] at htape
          rw [he17, he20, he18, he21, he22] at htape
          cases nc'
          dsimp at hs'next htape ⊢
          unfold pushBit
          rw [hs'next, htape.1, htape.2, hdivL, hdivR, hbitNatL]
      rcases harm with ha0 | ha1
      · apply checkArm false tr0 _ ha0
        rw [transArmForm_holds] at ha0
        have hb0 : bitR = 0 := by simpa [he23, bitNat] using ha0.2.1
        rw [htbR, hb0]; rfl
      · apply checkArm true tr1 _ ha1
        rw [transArmForm_holds] at ha1
        have hb1 : bitR = 1 := by simpa [he23, bitNat] using ha1.2.1
        rw [htbR, hb1]; rfl
  · rintro rfl
    let u := nc.l / 2
    let v := nc.r / 2
    let bitL := nc.l % 2
    let bitR := nc.r % 2
    refine ⟨u, by simp [Term.eval, hl]; omega, ?_⟩
    rw [bEx_holds _ 21 _ _ (by simp [Term.vars])]
    refine ⟨v, by simp [Term.eval, Env.update, hr]; omega, ?_⟩
    rw [bEx_holds _ 22 _ _ (by simp [vars_num])]
    refine ⟨bitL, by simp [eval_num]; omega, ?_⟩
    rw [bEx_holds _ 23 _ _ (by simp [vars_num])]
    refine ⟨bitR, by simp [eval_num]; omega, ?_⟩
    let e := (((env.update 20 u).update 21 v).update 22 bitL).update 23 bitR
    have he12 : e 12 = nc.s := by simp [e, Env.update, hs]
    have he13 : e 13 = nc.l := by simp [e, Env.update, hl]
    have he14 : e 14 = nc.r := by simp [e, Env.update, hr]
    have he16 : e 16 = (numStep M nc).s := by simp [e, Env.update, hs']
    have he17 : e 17 = (numStep M nc).l := by simp [e, Env.update, hl']
    have he18 : e 18 = (numStep M nc).r := by simp [e, Env.update, hr']
    have he20 : e 20 = u := by simp [e, Env.update]
    have he21 : e 21 = v := by simp [e, Env.update]
    have he22 : e 22 = bitL := by simp [e, Env.update]
    have he23 : e 23 = bitR := by simp [e, Env.update]
    change (conjList _).holds e
    rw [conjList3_holds]
    refine ⟨?_, ?_, ?_⟩
    · simp only [Form.holds, Term.eval, eval_num, he13, he20, he22]; dsimp [u, bitL]; omega
    · simp only [Form.holds, Term.eval, eval_num, he14, he21, he23]; dsimp [v, bitR]; omega
    · rw [disjList_holds]
      cases hs_nc : nc.s with
      | zero =>
        refine ⟨_, .head _, ?_⟩
        rw [conjList4_holds]
        simp [Form.holds, Term.eval, he12, he13, he14, he16, he17, he18, hs_nc, numStep]
      | succ q =>
        cases hlk : lookupRow M.table q with
        | none =>
          have hge := (lookupRow_none_iff M.table q).mp hlk
          refine ⟨_, .tail _ (.head _), ?_⟩
          rw [conjList4_holds, le_holds]
          simp [Form.holds, Term.eval, eval_num, he12, he13, he14, he16, he17, he18,
                hs_nc, numStep, hlk]
          omega
        | some pair =>
          obtain ⟨tr0, tr1⟩ := pair
          have hbitNatL : bitNat (decide (nc.l % 2 = 1)) = bitL := by
            by_cases hb1 : nc.l % 2 = 1 <;> simp [bitNat, hb1, bitL] <;> omega
          have htbR : nc.r.testBit 0 = decide (bitR = 1) := Nat.testBit_zero nc.r
          by_cases hrb : nc.r.testBit 0 = true
          · have hbitR1 : bitR = 1 := by rw [htbR] at hrb; exact of_decide_eq_true hrb
            have hmem : ∃ f ∈ tableArms 0 M.table, f.holds e := by
              rw [tableArms_holds]
              refine ⟨q, tr0, tr1, hlk, .inr ?_⟩
              simp only [Nat.zero_add]
              rw [transArmForm_holds]
              refine ⟨by rw [he12, hs_nc], by rw [he23, hbitR1]; rfl, ?_, ?_⟩
              · rw [he16]; simp only [numStep, hs_nc, hlk, if_pos hrb]
                cases tr1.dir <;> rfl
              · rw [he17, he18, he13, he20, he21, he22]
                simp only [numStep, hs_nc, hlk, if_pos hrb]
                cases tr1.dir <;> simp [pushBit, Nat.testBit_zero, u, v, hbitNatL]
            obtain ⟨f, hfm, hfh⟩ := hmem
            exact ⟨f, .tail _ (.tail _ hfm), hfh⟩
          · have hrbF : nc.r.testBit 0 = false := by
              cases h : nc.r.testBit 0
              · rfl
              · exact False.elim (hrb h)
            have hbitR0 : bitR = 0 := by
              rw [htbR] at hrbF
              have : bitR ≠ 1 := of_decide_eq_false hrbF
              dsimp [bitR] at *; omega
            have hmem : ∃ f ∈ tableArms 0 M.table, f.holds e := by
              rw [tableArms_holds]
              refine ⟨q, tr0, tr1, hlk, .inl ?_⟩
              simp only [Nat.zero_add]
              rw [transArmForm_holds]
              refine ⟨by rw [he12, hs_nc], by rw [he23, hbitR0]; rfl, ?_, ?_⟩
              · rw [he16]; simp only [numStep, hs_nc, hlk, if_neg hrb]
                cases tr0.dir <;> rfl
              · rw [he17, he18, he13, he20, he21, he22]
                simp only [numStep, hs_nc, hlk, if_neg hrb]
                cases tr0.dir <;> simp [pushBit, Nat.testBit_zero, u, v, hbitNatL]
            obtain ⟨f, hfm, hfh⟩ := hmem
            exact ⟨f, .tail _ (.tail _ hfm), hfh⟩

theorem countStepForm_exact (qBeep : Nat) (env : Env) (s' k k' : Nat)
    (hs' : env 16 = s') (hk : env 15 = k) (hk' : env 19 = k') :
    (countStepForm qBeep).holds env ↔ k' = k + (if s' = qBeep + 1 then 1 else 0) := by
  unfold countStepForm
  change (Form.or (.and (.eq (.var 16) (.num (qBeep + 1))) (.eq (.var 19) (.succ (.var 15))))
    (Form.or (.and (.lt (.var 16) (.num (qBeep + 1))) (.eq (.var 19) (.var 15)))
             (.and (.lt (.num (qBeep + 1)) (.var 16)) (.eq (.var 19) (.var 15))))).holds env ↔ _
  rw [or_holds, or_holds, and_holds, and_holds, and_holds]
  simp only [Form.holds, Term.eval, eval_num, hs', hk, hk']
  by_cases h : s' = qBeep + 1 <;> simp [h] <;> omega

/-! ## 6. Uniform Faithfulness of `beepAtForm` and `seenByForm` -/

theorem beepAtForm_term_exact (M : Machine) (qBeep : Nat) (tTerm : Term)
    (ht : ∀ v ∈ tTerm.vars, v < 2) (env : Env) :
    (beepAtForm M qBeep tTerm).holds env ↔ BeepAt M qBeep (tTerm.eval env) := by
  let t := tTerm.eval env
  have ht_upd (e : Env) (x val : Nat) (hx : 2 ≤ x) :
      tTerm.eval (e.update x val) = tTerm.eval e :=
    eval_update_of_vars_lt e tTerm 2 x val ht hx
  have ht_not10 : 10 ∉ (Term.succ tTerm).vars := by
    intro hm; have := ht 10 hm; omega
  have ht_not11 : 11 ∉ (Term.succ tTerm).vars := by
    intro hm; have := ht 11 hm; omega
  let rowBndTerm := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ (.succ tTerm))
      (.add (.num 1) (.add (.var 3) (.add (.var 5) (.var 7))))))
  have hrowBnd_not (k : Nat) (hk : 10 ≤ k) : k ∉ rowBndTerm.vars := by
    simp only [rowBndTerm, Term.vars, vars_num, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    intro hm
    rcases hm with hm | rfl | rfl | rfl
    · have := ht k hm; omega
    · omega
    · omega
    · omega
  unfold beepAtForm
  rw [ex_holds]; simp only [ex_holds]
  constructor
  · rintro ⟨bs, cs, bl, cl, br, cr, hbody⟩
    let e0 := (((((env.update 2 bs).update 3 cs).update 4 bl).update 5 cl).update 6 br).update 7 cr
    have he0 : e0 2 = bs ∧ e0 3 = cs ∧ e0 4 = bl ∧ e0 5 = cl ∧ e0 6 = br ∧ e0 7 = cr := by
      simp [e0, Env.update]
    rcases he0 with ⟨he2, he3, he4, he5, he6, he7⟩
    have ht_e0 : tTerm.eval e0 = t := by
      dsimp [e0, t]
      rw [ht_upd _ 7 _ (by decide), ht_upd _ 6 _ (by decide), ht_upd _ 5 _ (by decide),
          ht_upd _ 4 _ (by decide), ht_upd _ 3 _ (by decide), ht_upd _ 2 _ (by decide)]
    change (conjList _).holds e0 at hbody
    rw [conjList3_holds] at hbody
    obtain ⟨hinit, hsteps, hfinal⟩ := hbody
    rw [conjList3_holds] at hinit
    rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [vars_num]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars])] at hinit
    simp only [Term.eval, eval_num, he2, he3, he4, he5, he6, he7, betaSlot_exact] at hinit
    rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          ht_not11 (by simp [vars_num])] at hfinal
    simp only [Term.eval, eval_num, ht_e0, he2, he3, betaSlot_exact] at hfinal
    let dec3 (i : Nat) : NumConfig :=
      ⟨bs % (1 + (i + 1) * cs), bl % (1 + (i + 1) * cl), br % (1 + (i + 1) * cr)⟩
    have hdec0 : dec3 0 = numRun M 0 := by
      obtain ⟨hs0, hl0, hr0⟩ := hinit
      dsimp [dec3, numRun, initNumConfig]
      rw [← hs0, ← hl0, ← hr0]
    rw [bAll_holds e0 10 _ _ ht_not10] at hsteps
    simp only [Term.eval, ht_e0] at hsteps
    have hdec_step : ∀ i < t + 1, dec3 (i + 1) = numStep M (dec3 i) := by
      intro i hi
      have hsi := hsteps i hi
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))] at hsi; obtain ⟨s0, _, hsi⟩ := hsi
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))] at hsi; obtain ⟨l0, _, hsi⟩ := hsi
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))] at hsi; obtain ⟨r0, _, hsi⟩ := hsi
      rw [bEx_holds _ 16 _ _ (hrowBnd_not 16 (by decide))] at hsi; obtain ⟨s1, _, hsi⟩ := hsi
      rw [bEx_holds _ 17 _ _ (hrowBnd_not 17 (by decide))] at hsi; obtain ⟨l1, _, hsi⟩ := hsi
      rw [bEx_holds _ 18 _ _ (hrowBnd_not 18 (by decide))] at hsi; obtain ⟨r1, _, hsi⟩ := hsi
      let ei := ((((((e0.update 10 i).update 12 s0).update 13 l0).update 14 r0).update 16 s1).update 17 l1).update 18 r1
      change (conjList _).holds ei at hsi
      rw [conjList3_holds] at hsi
      obtain ⟨hdec_i, hdec_i1, hstep⟩ := hsi
      rw [conjList3_holds] at hdec_i hdec_i1
      rw [betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars])] at hdec_i
      rw [betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars])] at hdec_i1
      have hei_vals : ei 2 = bs ∧ ei 3 = cs ∧ ei 4 = bl ∧ ei 5 = cl ∧ ei 6 = br ∧ ei 7 = cr ∧
          ei 10 = i ∧ ei 12 = s0 ∧ ei 13 = l0 ∧ ei 14 = r0 ∧ ei 16 = s1 ∧ ei 17 = l1 ∧ ei 18 = r1 := by
        simp [ei, e0, Env.update]
      rcases hei_vals with ⟨h2, h3, h4, h5, h6, h7, h10, h12, h13, h14, h16, h17, h18⟩
      simp only [Term.eval, h2, h3, h4, h5, h6, h7, h10, h12, h13, h14, h16, h17, h18,
                 betaSlot_exact] at hdec_i hdec_i1
      have hnc0 : (⟨s0, l0, r0⟩ : NumConfig) = dec3 i := by
        simp [dec3, hdec_i.1, hdec_i.2.1, hdec_i.2.2]
      have hnc1 : (⟨s1, l1, r1⟩ : NumConfig) = dec3 (i + 1) := by
        simp [dec3, hdec_i1.1, hdec_i1.2.1, hdec_i1.2.2]
      have hst := (stepForm3_exact M ei ⟨s0, l0, r0⟩ ⟨s1, l1, r1⟩ h12 h13 h14 h16 h17 h18).mp hstep
      rw [hnc0, hnc1] at hst
      exact hst
    have hdec_all : ∀ i ≤ t + 1, dec3 i = numRun M i := by
      intro i hi
      induction i with
      | zero => exact hdec0
      | succ i ih =>
        rw [hdec_step i (by omega), ih (by omega), numRun]
    have hlast := hdec_all (t + 1) (Nat.le_refl _)
    rw [beepAt_iff_numRun, ← hlast]
    exact hfinal.symm
  · intro hbeep
    have hs_final : (numRun M (t + 1)).s = qBeep + 1 :=
      (beepAt_iff_numRun M qBeep t).mp hbeep
    obtain ⟨bs, cs, hbs⟩ := finiteBeta (fun i => (numRun M i).s) (t + 1)
    obtain ⟨bl, cl, hbl⟩ := finiteBeta (fun i => (numRun M i).l) (t + 1)
    obtain ⟨br, cr, hbr⟩ := finiteBeta (fun i => (numRun M i).r) (t + 1)
    refine ⟨bs, cs, bl, cl, br, cr, ?_⟩
    let e0 := (((((env.update 2 bs).update 3 cs).update 4 bl).update 5 cl).update 6 br).update 7 cr
    have he0 : e0 2 = bs ∧ e0 3 = cs ∧ e0 4 = bl ∧ e0 5 = cl ∧ e0 6 = br ∧ e0 7 = cr := by
      simp [e0, Env.update]
    rcases he0 with ⟨he2, he3, he4, he5, he6, he7⟩
    have ht_e0 : tTerm.eval e0 = t := by
      dsimp [e0, t]
      rw [ht_upd _ 7 _ (by decide), ht_upd _ 6 _ (by decide), ht_upd _ 5 _ (by decide),
          ht_upd _ 4 _ (by decide), ht_upd _ 3 _ (by decide), ht_upd _ 2 _ (by decide)]
    let B := (M.table.length + 2) + (1 + (t + 2) * (1 + (cs + (cl + cr))))
    have hbnd_row (j : Nat) (hj : j ≤ t + 1) :
        (numRun M j).s < B ∧ (numRun M j).l < B ∧ (numRun M j).r < B := by
      have hsj := (hbs j hj).1
      have hlj := (hbl j hj).1
      have hrj := (hbr j hj).1
      have hmul (c : Nat) (hc : c ≤ 1 + (cs + (cl + cr))) :
          (j + 1) * c ≤ (t + 2) * (1 + (cs + (cl + cr))) :=
        Nat.mul_le_mul (by omega) hc
      have h1 := hmul cs (by omega)
      have h2 := hmul cl (by omega)
      have h3 := hmul cr (by omega)
      dsimp [B]
      exact ⟨by omega, by omega, by omega⟩
    have hrowBnd_e0 : rowBndTerm.eval e0 = B := by
      simp [rowBndTerm, B, Term.eval, eval_num, he3, he5, he7, ht_e0]
    change (conjList _).holds e0
    rw [conjList3_holds]
    refine ⟨?_, ?_, ?_⟩
    · rw [conjList3_holds]
      rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [vars_num]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars])]
      simp only [Term.eval, eval_num, he2, he3, he4, he5, he6, he7]
      exact ⟨hbs 0 (by omega), hbl 0 (by omega), hbr 0 (by omega)⟩
    · rw [bAll_holds e0 10 _ _ ht_not10]
      simp only [Term.eval, ht_e0]
      intro i hi
      obtain ⟨hs0, hl0, hr0⟩ := hbnd_row i (by omega)
      obtain ⟨hs1, hl1, hr1⟩ := hbnd_row (i + 1) (by omega)
      have hbnd_upd : ∀ {e : Env}, rowBndTerm.eval e = B →
          ∀ {x v : Nat}, 10 ≤ x → rowBndTerm.eval (e.update x v) = B := by
        intro e he x v hx
        rw [eval_update_of_not_mem e rowBndTerm x v (hrowBnd_not x hx), he]
      have hb10 := hbnd_upd hrowBnd_e0 (x := 10) (v := i) (by decide)
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))]
      refine ⟨(numRun M i).s, by rw [hb10]; exact hs0, ?_⟩
      have hb12 := hbnd_upd hb10 (x := 12) (v := (numRun M i).s) (by decide)
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))]
      refine ⟨(numRun M i).l, by rw [hb12]; exact hl0, ?_⟩
      have hb13 := hbnd_upd hb12 (x := 13) (v := (numRun M i).l) (by decide)
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))]
      refine ⟨(numRun M i).r, by rw [hb13]; exact hr0, ?_⟩
      have hb14 := hbnd_upd hb13 (x := 14) (v := (numRun M i).r) (by decide)
      rw [bEx_holds _ 16 _ _ (hrowBnd_not 16 (by decide))]
      refine ⟨(numRun M (i + 1)).s, by rw [hb14]; exact hs1, ?_⟩
      have hb16 := hbnd_upd hb14 (x := 16) (v := (numRun M (i + 1)).s) (by decide)
      rw [bEx_holds _ 17 _ _ (hrowBnd_not 17 (by decide))]
      refine ⟨(numRun M (i + 1)).l, by rw [hb16]; exact hl1, ?_⟩
      have hb17 := hbnd_upd hb16 (x := 17) (v := (numRun M (i + 1)).l) (by decide)
      rw [bEx_holds _ 18 _ _ (hrowBnd_not 18 (by decide))]
      refine ⟨(numRun M (i + 1)).r, by rw [hb17]; exact hr1, ?_⟩
      let ei := ((((((e0.update 10 i).update 12 (numRun M i).s).update 13 (numRun M i).l).update 14 (numRun M i).r).update 16 (numRun M (i + 1)).s).update 17 (numRun M (i + 1)).l).update 18 (numRun M (i + 1)).r
      change (conjList _).holds ei
      rw [conjList3_holds]
      have hei_vals : ei 2 = bs ∧ ei 3 = cs ∧ ei 4 = bl ∧ ei 5 = cl ∧ ei 6 = br ∧ ei 7 = cr ∧
          ei 10 = i ∧ ei 12 = (numRun M i).s ∧ ei 13 = (numRun M i).l ∧ ei 14 = (numRun M i).r ∧
          ei 16 = (numRun M (i + 1)).s ∧ ei 17 = (numRun M (i + 1)).l ∧ ei 18 = (numRun M (i + 1)).r := by
        simp [ei, e0, Env.update]
      rcases hei_vals with ⟨h2, h3, h4, h5, h6, h7, h10, h12, h13, h14, h16, h17, h18⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [conjList3_holds,
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
              (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
              (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
              (by simp [Term.vars]) (by simp [Term.vars])]
        simp only [Term.eval, h2, h3, h4, h5, h6, h7, h10, h12, h13, h14]
        exact ⟨hbs i (by omega), hbl i (by omega), hbr i (by omega)⟩
      · rw [conjList3_holds,
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
              (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
              (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
              (by simp [Term.vars]) (by simp [Term.vars])]
        simp only [Term.eval, h2, h3, h4, h5, h6, h7, h10, h16, h17, h18]
        exact ⟨hbs (i + 1) (by omega), hbl (i + 1) (by omega), hbr (i + 1) (by omega)⟩
      · exact (stepForm3_exact M ei (numRun M i) (numRun M (i + 1))
          h12 h13 h14 h16 h17 h18).mpr rfl
    · rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            ht_not11 (by simp [vars_num])]
      simp only [Term.eval, eval_num, ht_e0, he2, he3]
      rw [← hs_final]
      exact hbs (t + 1) (Nat.le_refl _)

theorem seenByForm_term_exact (M : Machine) (qBeep : Nat) (nTerm tTerm : Term)
    (hn : ∀ v ∈ nTerm.vars, v < 2) (ht : ∀ v ∈ tTerm.vars, v < 2) (env : Env) :
    (seenByForm M qBeep nTerm tTerm).holds env ↔
      nTerm.eval env < beepCount M qBeep (tTerm.eval env) := by
  let n := nTerm.eval env
  let t := tTerm.eval env
  have hn_upd (e : Env) (x val : Nat) (hx : 2 ≤ x) :
      nTerm.eval (e.update x val) = nTerm.eval e :=
    eval_update_of_vars_lt e nTerm 2 x val hn hx
  have ht_upd (e : Env) (x val : Nat) (hx : 2 ≤ x) :
      tTerm.eval (e.update x val) = tTerm.eval e :=
    eval_update_of_vars_lt e tTerm 2 x val ht hx
  have ht_not10 : 10 ∉ tTerm.vars := by intro hm; have := ht 10 hm; omega
  have ht_not11 : 11 ∉ tTerm.vars := by intro hm; have := ht 11 hm; omega
  let rowBndTerm := Term.add (.num (M.table.length + 2))
    (.add (.num 1) (.mul (.succ tTerm)
      (.add (.num 1) (.add (.var 3) (.add (.var 5) (.add (.var 7) (.var 9)))))))
  have hrowBnd_not (k : Nat) (hk : 10 ≤ k) : k ∉ rowBndTerm.vars := by
    simp only [rowBndTerm, Term.vars, vars_num, List.nil_append,
               List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    intro hm
    rcases hm with hm | rfl | rfl | rfl | rfl
    · have := ht k hm; omega
    · omega
    · omega
    · omega
    · omega
  unfold seenByForm
  rw [ex_holds]; simp only [ex_holds]
  constructor
  · rintro ⟨bs, cs, bl, cl, br, cr, bk, ck, hbody⟩
    let e0 := (((((((env.update 2 bs).update 3 cs).update 4 bl).update 5 cl).update 6 br).update 7 cr).update 8 bk).update 9 ck
    have he0 : e0 2 = bs ∧ e0 3 = cs ∧ e0 4 = bl ∧ e0 5 = cl ∧ e0 6 = br ∧ e0 7 = cr ∧ e0 8 = bk ∧ e0 9 = ck := by
      simp [e0, Env.update]
    rcases he0 with ⟨he2, he3, he4, he5, he6, he7, he8, he9⟩
    have ht_e0 : tTerm.eval e0 = t := by
      dsimp [e0, t]
      rw [ht_upd _ 9 _ (by decide), ht_upd _ 8 _ (by decide), ht_upd _ 7 _ (by decide),
          ht_upd _ 6 _ (by decide), ht_upd _ 5 _ (by decide), ht_upd _ 4 _ (by decide),
          ht_upd _ 3 _ (by decide), ht_upd _ 2 _ (by decide)]
    have hn_e0 : nTerm.eval e0 = n := by
      dsimp [e0, n]
      rw [hn_upd _ 9 _ (by decide), hn_upd _ 8 _ (by decide), hn_upd _ 7 _ (by decide),
          hn_upd _ 6 _ (by decide), hn_upd _ 5 _ (by decide), hn_upd _ 4 _ (by decide),
          hn_upd _ 3 _ (by decide), hn_upd _ 2 _ (by decide)]
    change (conjList _).holds e0 at hbody
    rw [conjList3_holds] at hbody
    obtain ⟨hinit, hsteps, hfinal⟩ := hbody
    rw [conjList4_holds] at hinit
    rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [vars_num]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars]),
        betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
          (by simp [Term.vars]) (by simp [Term.vars])] at hinit
    simp only [Term.eval, eval_num, he2, he3, he4, he5, he6, he7, he8, he9, betaSlot_exact] at hinit
    let dec4 (i : Nat) : NumRow4 :=
      (⟨bs % (1 + (i + 1) * cs), bl % (1 + (i + 1) * cl), br % (1 + (i + 1) * cr)⟩,
       bk % (1 + (i + 1) * ck))
    have hdec0 : dec4 0 = numRun4 M qBeep 0 := by
      obtain ⟨hs0, hl0, hr0, hk0⟩ := hinit
      dsimp [dec4, numRun4, initNumConfig]
      rw [← hs0, ← hl0, ← hr0, ← hk0]
    rw [bAll_holds e0 10 _ _ ht_not10] at hsteps
    simp only [ht_e0] at hsteps
    have hdec_step : ∀ i < t, dec4 (i + 1) = numStep4 M qBeep (dec4 i) := by
      intro i hi
      have hsi := hsteps i hi
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))] at hsi; obtain ⟨s0, _, hsi⟩ := hsi
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))] at hsi; obtain ⟨l0, _, hsi⟩ := hsi
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))] at hsi; obtain ⟨r0, _, hsi⟩ := hsi
      rw [bEx_holds _ 15 _ _ (hrowBnd_not 15 (by decide))] at hsi; obtain ⟨k0, _, hsi⟩ := hsi
      rw [bEx_holds _ 16 _ _ (hrowBnd_not 16 (by decide))] at hsi; obtain ⟨s1, _, hsi⟩ := hsi
      rw [bEx_holds _ 17 _ _ (hrowBnd_not 17 (by decide))] at hsi; obtain ⟨l1, _, hsi⟩ := hsi
      rw [bEx_holds _ 18 _ _ (hrowBnd_not 18 (by decide))] at hsi; obtain ⟨r1, _, hsi⟩ := hsi
      rw [bEx_holds _ 19 _ _ (hrowBnd_not 19 (by decide))] at hsi; obtain ⟨k1, _, hsi⟩ := hsi
      let ei := ((((((((e0.update 10 i).update 12 s0).update 13 l0).update 14 r0).update 15 k0).update 16 s1).update 17 l1).update 18 r1).update 19 k1
      change (conjList _).holds ei at hsi
      rw [conjList4_holds] at hsi
      obtain ⟨hdec_i, hdec_i1, hstep, hcnt⟩ := hsi
      rw [conjList4_holds] at hdec_i hdec_i1
      rw [betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])] at hdec_i
      rw [betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])] at hdec_i1
      have hei_vals : ei 2 = bs ∧ ei 3 = cs ∧ ei 4 = bl ∧ ei 5 = cl ∧ ei 6 = br ∧ ei 7 = cr ∧
          ei 8 = bk ∧ ei 9 = ck ∧ ei 10 = i ∧ ei 12 = s0 ∧ ei 13 = l0 ∧ ei 14 = r0 ∧ ei 15 = k0 ∧
          ei 16 = s1 ∧ ei 17 = l1 ∧ ei 18 = r1 ∧ ei 19 = k1 := by
        simp [ei, e0, Env.update]
      rcases hei_vals with ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19⟩
      simp only [Term.eval, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19,
                 betaSlot_exact] at hdec_i hdec_i1
      have hnc : (⟨s1, l1, r1⟩ : NumConfig) = numStep M ⟨s0, l0, r0⟩ :=
        (stepForm3_exact M ei ⟨s0, l0, r0⟩ ⟨s1, l1, r1⟩ h12 h13 h14 h16 h17 h18).mp hstep
      have hkc : k1 = k0 + (if s1 = qBeep + 1 then 1 else 0) :=
        (countStepForm_exact qBeep ei s1 k0 k1 h16 h15 h19).mp hcnt
      have hrow0 : ((⟨s0, l0, r0⟩, k0) : NumRow4) = dec4 i := by
        simp [dec4, hdec_i.1, hdec_i.2.1, hdec_i.2.2.1, hdec_i.2.2.2]
      have hrow1 : ((⟨s1, l1, r1⟩, k1) : NumRow4) = dec4 (i + 1) := by
        simp [dec4, hdec_i1.1, hdec_i1.2.1, hdec_i1.2.2.1, hdec_i1.2.2.2]
      rw [← hrow1, ← hrow0]
      unfold numStep4
      dsimp only
      rw [← hnc, hkc]
    have hdec_all : ∀ i ≤ t, dec4 i = numRun4 M qBeep i := by
      intro i hi
      induction i with
      | zero => exact hdec0
      | succ i ih => rw [hdec_step i (by omega), ih (by omega), numRun4]
    rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))] at hfinal; obtain ⟨sf, _, hfinal⟩ := hfinal
    rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))] at hfinal; obtain ⟨lf, _, hfinal⟩ := hfinal
    rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))] at hfinal; obtain ⟨rf, _, hfinal⟩ := hfinal
    rw [bEx_holds _ 15 _ _ (hrowBnd_not 15 (by decide))] at hfinal; obtain ⟨kf, _, hfinal⟩ := hfinal
    let ef := (((e0.update 12 sf).update 13 lf).update 14 rf).update 15 kf
    change (Form.and _ _).holds ef at hfinal
    rw [and_holds, conjList4_holds] at hfinal
    obtain ⟨hdec_t, hnlt⟩ := hfinal
    have ht_ef : tTerm.eval ef = t := by
      dsimp [ef]
      rw [ht_upd _ 15 _ (by decide), ht_upd _ 14 _ (by decide),
          ht_upd _ 13 _ (by decide), ht_upd _ 12 _ (by decide), ht_e0]
    have hn_ef : nTerm.eval ef = n := by
      dsimp [ef]
      rw [hn_upd _ 15 _ (by decide), hn_upd _ 14 _ (by decide),
          hn_upd _ 13 _ (by decide), hn_upd _ 12 _ (by decide), hn_e0]
    rw [betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
        betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
        betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
        betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars])] at hdec_t
    have hef8 : ef 8 = bk := by simp [ef, e0, Env.update]
    have hef9 : ef 9 = ck := by simp [ef, e0, Env.update]
    have hef15 : ef 15 = kf := by simp [ef, e0, Env.update]
    have hkf : kf = (dec4 t).2 := by
      have hkt := hdec_t.2.2.2
      simp only [Term.eval, hef8, hef9, ht_ef, hef15, betaSlot_exact] at hkt
      exact hkt
    simp only [Form.holds, Term.eval, hn_ef, hef15] at hnlt
    rw [hkf, hdec_all t (Nat.le_refl _), (numRun4_exact M qBeep t).2] at hnlt
    exact hnlt
  · intro hnlt
    obtain ⟨bs, cs, hbs⟩ := finiteBeta (fun i => (numRun4 M qBeep i).1.s) t
    obtain ⟨bl, cl, hbl⟩ := finiteBeta (fun i => (numRun4 M qBeep i).1.l) t
    obtain ⟨br, cr, hbr⟩ := finiteBeta (fun i => (numRun4 M qBeep i).1.r) t
    obtain ⟨bk, ck, hbk⟩ := finiteBeta (fun i => (numRun4 M qBeep i).2) t
    refine ⟨bs, cs, bl, cl, br, cr, bk, ck, ?_⟩
    let e0 := (((((((env.update 2 bs).update 3 cs).update 4 bl).update 5 cl).update 6 br).update 7 cr).update 8 bk).update 9 ck
    have he0 : e0 2 = bs ∧ e0 3 = cs ∧ e0 4 = bl ∧ e0 5 = cl ∧ e0 6 = br ∧ e0 7 = cr ∧ e0 8 = bk ∧ e0 9 = ck := by
      simp [e0, Env.update]
    rcases he0 with ⟨he2, he3, he4, he5, he6, he7, he8, he9⟩
    have ht_e0 : tTerm.eval e0 = t := by
      dsimp [e0, t]
      rw [ht_upd _ 9 _ (by decide), ht_upd _ 8 _ (by decide), ht_upd _ 7 _ (by decide),
          ht_upd _ 6 _ (by decide), ht_upd _ 5 _ (by decide), ht_upd _ 4 _ (by decide),
          ht_upd _ 3 _ (by decide), ht_upd _ 2 _ (by decide)]
    have hn_e0 : nTerm.eval e0 = n := by
      dsimp [e0, n]
      rw [hn_upd _ 9 _ (by decide), hn_upd _ 8 _ (by decide), hn_upd _ 7 _ (by decide),
          hn_upd _ 6 _ (by decide), hn_upd _ 5 _ (by decide), hn_upd _ 4 _ (by decide),
          hn_upd _ 3 _ (by decide), hn_upd _ 2 _ (by decide)]
    let B := (M.table.length + 2) + (1 + (t + 1) * (1 + (cs + (cl + (cr + ck)))))
    have hbnd_row (j : Nat) (hj : j ≤ t) :
        (numRun4 M qBeep j).1.s < B ∧ (numRun4 M qBeep j).1.l < B ∧
        (numRun4 M qBeep j).1.r < B ∧ (numRun4 M qBeep j).2 < B := by
      have hsj := (hbs j hj).1
      have hlj := (hbl j hj).1
      have hrj := (hbr j hj).1
      have hkj := (hbk j hj).1
      have hmul (c : Nat) (hc : c ≤ 1 + (cs + (cl + (cr + ck)))) :
          (j + 1) * c ≤ (t + 1) * (1 + (cs + (cl + (cr + ck)))) :=
        Nat.mul_le_mul (by omega) hc
      have h1 := hmul cs (by omega)
      have h2 := hmul cl (by omega)
      have h3 := hmul cr (by omega)
      have h4 := hmul ck (by omega)
      dsimp [B]
      exact ⟨by omega, by omega, by omega, by omega⟩
    have hrowBnd_e0 : rowBndTerm.eval e0 = B := by
      simp [rowBndTerm, B, Term.eval, eval_num, ht_e0, he3, he5, he7, he9]
    change (conjList _).holds e0
    rw [conjList3_holds]
    refine ⟨?_, ?_, ?_⟩
    · rw [conjList4_holds]
      rw [betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [vars_num]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars]),
          betaForm_exact e0 _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars])
            (by simp [Term.vars]) (by simp [Term.vars])]
      simp only [Term.eval, eval_num, he2, he3, he4, he5, he6, he7, he8, he9]
      exact ⟨hbs 0 (by omega), hbl 0 (by omega), hbr 0 (by omega), hbk 0 (by omega)⟩
    · rw [bAll_holds e0 10 _ _ ht_not10]
      simp only [ht_e0]
      intro i hi
      obtain ⟨hs0, hl0, hr0, hk0⟩ := hbnd_row i (by omega)
      obtain ⟨hs1, hl1, hr1, hk1⟩ := hbnd_row (i + 1) (by omega)
      have hbnd_upd : ∀ {e : Env}, rowBndTerm.eval e = B →
          ∀ {x v : Nat}, 10 ≤ x → rowBndTerm.eval (e.update x v) = B := by
        intro e he x v hx
        rw [eval_update_of_not_mem e rowBndTerm x v (hrowBnd_not x hx), he]
      have hb10 := hbnd_upd hrowBnd_e0 (x := 10) (v := i) (by decide)
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))]
      refine ⟨(numRun4 M qBeep i).1.s, by rw [hb10]; exact hs0, ?_⟩
      have hb12 := hbnd_upd hb10 (x := 12) (v := (numRun4 M qBeep i).1.s) (by decide)
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))]
      refine ⟨(numRun4 M qBeep i).1.l, by rw [hb12]; exact hl0, ?_⟩
      have hb13 := hbnd_upd hb12 (x := 13) (v := (numRun4 M qBeep i).1.l) (by decide)
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))]
      refine ⟨(numRun4 M qBeep i).1.r, by rw [hb13]; exact hr0, ?_⟩
      have hb14 := hbnd_upd hb13 (x := 14) (v := (numRun4 M qBeep i).1.r) (by decide)
      rw [bEx_holds _ 15 _ _ (hrowBnd_not 15 (by decide))]
      refine ⟨(numRun4 M qBeep i).2, by rw [hb14]; exact hk0, ?_⟩
      have hb15 := hbnd_upd hb14 (x := 15) (v := (numRun4 M qBeep i).2) (by decide)
      rw [bEx_holds _ 16 _ _ (hrowBnd_not 16 (by decide))]
      refine ⟨(numRun4 M qBeep (i + 1)).1.s, by rw [hb15]; exact hs1, ?_⟩
      have hb16 := hbnd_upd hb15 (x := 16) (v := (numRun4 M qBeep (i + 1)).1.s) (by decide)
      rw [bEx_holds _ 17 _ _ (hrowBnd_not 17 (by decide))]
      refine ⟨(numRun4 M qBeep (i + 1)).1.l, by rw [hb16]; exact hl1, ?_⟩
      have hb17 := hbnd_upd hb16 (x := 17) (v := (numRun4 M qBeep (i + 1)).1.l) (by decide)
      rw [bEx_holds _ 18 _ _ (hrowBnd_not 18 (by decide))]
      refine ⟨(numRun4 M qBeep (i + 1)).1.r, by rw [hb17]; exact hr1, ?_⟩
      have hb18 := hbnd_upd hb17 (x := 18) (v := (numRun4 M qBeep (i + 1)).1.r) (by decide)
      rw [bEx_holds _ 19 _ _ (hrowBnd_not 19 (by decide))]
      refine ⟨(numRun4 M qBeep (i + 1)).2, by rw [hb18]; exact hk1, ?_⟩
      let ei := ((((((((e0.update 10 i).update 12 (numRun4 M qBeep i).1.s).update 13 (numRun4 M qBeep i).1.l).update 14 (numRun4 M qBeep i).1.r).update 15 (numRun4 M qBeep i).2).update 16 (numRun4 M qBeep (i + 1)).1.s).update 17 (numRun4 M qBeep (i + 1)).1.l).update 18 (numRun4 M qBeep (i + 1)).1.r).update 19 (numRun4 M qBeep (i + 1)).2
      change (conjList _).holds ei
      rw [conjList4_holds]
      have hei_vals : ei 2 = bs ∧ ei 3 = cs ∧ ei 4 = bl ∧ ei 5 = cl ∧ ei 6 = br ∧ ei 7 = cr ∧
          ei 8 = bk ∧ ei 9 = ck ∧ ei 10 = i ∧
          ei 12 = (numRun4 M qBeep i).1.s ∧ ei 13 = (numRun4 M qBeep i).1.l ∧
          ei 14 = (numRun4 M qBeep i).1.r ∧ ei 15 = (numRun4 M qBeep i).2 ∧
          ei 16 = (numRun4 M qBeep (i + 1)).1.s ∧ ei 17 = (numRun4 M qBeep (i + 1)).1.l ∧
          ei 18 = (numRun4 M qBeep (i + 1)).1.r ∧ ei 19 = (numRun4 M qBeep (i + 1)).2 := by
        simp [ei, e0, Env.update]
      rcases hei_vals with ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [conjList4_holds,
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])]
        simp only [Term.eval, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15]
        exact ⟨hbs i (by omega), hbl i (by omega), hbr i (by omega), hbk i (by omega)⟩
      · rw [conjList4_holds,
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]),
            betaForm_exact ei _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars]) (by simp [Term.vars])]
        simp only [Term.eval, h2, h3, h4, h5, h6, h7, h8, h9, h10, h16, h17, h18, h19]
        exact ⟨hbs (i + 1) (by omega), hbl (i + 1) (by omega), hbr (i + 1) (by omega), hbk (i + 1) (by omega)⟩
      · exact (stepForm3_exact M ei (numRun4 M qBeep i).1 (numRun4 M qBeep (i + 1)).1
          h12 h13 h14 h16 h17 h18).mpr rfl
      · exact (countStepForm_exact qBeep ei (numRun4 M qBeep (i + 1)).1.s
          (numRun4 M qBeep i).2 (numRun4 M qBeep (i + 1)).2 h16 h15 h19).mpr rfl
    · obtain ⟨hsf, hlf, hrf, hkf⟩ := hbnd_row t (Nat.le_refl _)
      have hbnd_upd : ∀ {e : Env}, rowBndTerm.eval e = B →
          ∀ {x v : Nat}, 10 ≤ x → rowBndTerm.eval (e.update x v) = B := by
        intro e he x v hx
        rw [eval_update_of_not_mem e rowBndTerm x v (hrowBnd_not x hx), he]
      rw [bEx_holds _ 12 _ _ (hrowBnd_not 12 (by decide))]
      refine ⟨(numRun4 M qBeep t).1.s, by rw [hrowBnd_e0]; exact hsf, ?_⟩
      have hb12 := hbnd_upd hrowBnd_e0 (x := 12) (v := (numRun4 M qBeep t).1.s) (by decide)
      rw [bEx_holds _ 13 _ _ (hrowBnd_not 13 (by decide))]
      refine ⟨(numRun4 M qBeep t).1.l, by rw [hb12]; exact hlf, ?_⟩
      have hb13 := hbnd_upd hb12 (x := 13) (v := (numRun4 M qBeep t).1.l) (by decide)
      rw [bEx_holds _ 14 _ _ (hrowBnd_not 14 (by decide))]
      refine ⟨(numRun4 M qBeep t).1.r, by rw [hb13]; exact hrf, ?_⟩
      have hb14 := hbnd_upd hb13 (x := 14) (v := (numRun4 M qBeep t).1.r) (by decide)
      rw [bEx_holds _ 15 _ _ (hrowBnd_not 15 (by decide))]
      refine ⟨(numRun4 M qBeep t).2, by rw [hb14]; exact hkf, ?_⟩
      let ef := (((e0.update 12 (numRun4 M qBeep t).1.s).update 13 (numRun4 M qBeep t).1.l).update 14 (numRun4 M qBeep t).1.r).update 15 (numRun4 M qBeep t).2
      change (Form.and _ _).holds ef
      rw [and_holds, conjList4_holds]
      have ht_ef : tTerm.eval ef = t := by
        dsimp [ef]
        rw [ht_upd _ 15 _ (by decide), ht_upd _ 14 _ (by decide),
            ht_upd _ 13 _ (by decide), ht_upd _ 12 _ (by decide), ht_e0]
      have hn_ef : nTerm.eval ef = n := by
        dsimp [ef]
        rw [hn_upd _ 15 _ (by decide), hn_upd _ 14 _ (by decide),
            hn_upd _ 13 _ (by decide), hn_upd _ 12 _ (by decide), hn_e0]
      have hef : ef 2 = bs ∧ ef 3 = cs ∧ ef 4 = bl ∧ ef 5 = cl ∧ ef 6 = br ∧ ef 7 = cr ∧
          ef 8 = bk ∧ ef 9 = ck ∧ ef 12 = (numRun4 M qBeep t).1.s ∧
          ef 13 = (numRun4 M qBeep t).1.l ∧ ef 14 = (numRun4 M qBeep t).1.r ∧
          ef 15 = (numRun4 M qBeep t).2 := by
        simp [ef, e0, Env.update]
      rcases hef with ⟨hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf12, hf13, hf14, hf15⟩
      refine ⟨?_, ?_⟩
      · rw [betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars]),
            betaForm_exact ef _ _ _ _ (by simp [Term.vars]) (by simp [Term.vars]) ht_not11 (by simp [Term.vars])]
        simp only [Term.eval, ht_ef, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf12, hf13, hf14, hf15]
        exact ⟨hbs t (Nat.le_refl _), hbl t (Nat.le_refl _),
               hbr t (Nat.le_refl _), hbk t (Nat.le_refl _)⟩
      · simp only [Form.holds, Term.eval, hn_ef, hf15]
        rwa [(numRun4_exact M qBeep t).2]

end PATrace

/-! ## Exported Theorems -/

theorem beepsInfinitelyOften_iff_manyTimes (M : Spec.Machine) (qBeep : Nat) :
    Spec.BeepsInfinitelyOften M qBeep ↔ Spec.BeepsInfinitelyManyTimes M qBeep := by
  constructor
  · intro h n
    induction n with
    | zero =>
      obtain ⟨t, _, hb⟩ := h 0
      refine ⟨t + 1, ?_⟩
      rw [PATrace.beepCount_succ_of_beep hb]
      omega
    | succ n ih =>
      obtain ⟨t₀, ht₀⟩ := ih
      obtain ⟨t, ht_ge, hb⟩ := h t₀
      refine ⟨t + 1, ?_⟩
      have hm := PATrace.beepCount_mono M qBeep ht_ge
      rw [PATrace.beepCount_succ_of_beep hb]
      omega
  · intro h N
    obtain ⟨T, hT⟩ := h (Spec.beepCount M qBeep N)
    obtain ⟨t, hN, _, hb⟩ := PATrace.beepCount_lt_imp_exists_beep hT
    exact ⟨t, hN, hb⟩

theorem beepAtForm_exact (M : Spec.Machine) (qBeep t : Nat) (env : Spec.PA.Env)
    (ht : env 1 = t) :
    (Spec.beepAtForm M qBeep (.var 1)).holds env ↔ Spec.BeepAt M qBeep t := by
  have h := PATrace.beepAtForm_term_exact M qBeep (.var 1) (by simp [Spec.PA.Term.vars]) env
  simpa [Spec.PA.Term.eval, ht] using h

theorem beepAtNumeralForm_exact (M : Spec.Machine) (qBeep t : Nat) :
    Spec.PA.SentenceTrue (Spec.beepAtNumeralForm M qBeep t) ↔ Spec.BeepAt M qBeep t := by
  unfold Spec.PA.SentenceTrue Spec.beepAtNumeralForm
  have h (env : Spec.PA.Env) :
      (Spec.beepAtForm M qBeep (.num t)).holds env ↔ Spec.BeepAt M qBeep t := by
    simpa [PATrace.eval_num] using
      PATrace.beepAtForm_term_exact M qBeep (.num t) (by simp [PATrace.vars_num]) env
  exact ⟨fun hall => (h (fun _ => 0)).mp (hall (fun _ => 0)),
         fun hb env => (h env).mpr hb⟩

theorem beepsInfinitelyOftenForm_exact (M : Spec.Machine) (qBeep : Nat) :
    Spec.PA.SentenceTrue (Spec.beepsInfinitelyOftenForm M qBeep) ↔
      Spec.BeepsInfinitelyOften M qBeep := by
  unfold Spec.PA.SentenceTrue Spec.beepsInfinitelyOftenForm Spec.BeepsInfinitelyOften
  constructor
  · intro hall N
    have hN := hall (fun _ => 0) N
    rw [PATrace.ex_holds] at hN
    obtain ⟨t, ht⟩ := hN
    rw [PATrace.and_holds, PATrace.le_holds] at ht
    obtain ⟨hle, hbeep⟩ := ht
    have hle' : N ≤ t := by simpa [Spec.PA.Term.eval, Spec.PA.Env.update] using hle
    exact ⟨t, hle', (beepAtForm_exact M qBeep t _ rfl).mp hbeep⟩
  · intro hinf env N
    obtain ⟨t, hle, hbeep⟩ := hinf N
    rw [PATrace.ex_holds]
    refine ⟨t, (PATrace.and_holds _ _ _).mpr ⟨?_, ?_⟩⟩
    · rw [PATrace.le_holds]
      simpa [Spec.PA.Term.eval, Spec.PA.Env.update] using hle
    · exact (beepAtForm_exact M qBeep t _ rfl).mpr hbeep

theorem seenByForm_exact (M : Spec.Machine) (qBeep n t : Nat) (env : Spec.PA.Env)
    (hn : env 0 = n) (ht : env 1 = t) :
    (Spec.seenByForm M qBeep (.var 0) (.var 1)).holds env ↔
      n < Spec.beepCount M qBeep t := by
  have h := PATrace.seenByForm_term_exact M qBeep (.var 0) (.var 1)
    (by simp [Spec.PA.Term.vars]) (by simp [Spec.PA.Term.vars]) env
  simpa [Spec.PA.Term.eval, hn, ht] using h

theorem beepsInfinitelyManyTimesForm_exact (M : Spec.Machine) (qBeep : Nat) :
    Spec.PA.SentenceTrue (Spec.beepsInfinitelyManyTimesForm M qBeep) ↔
      Spec.BeepsInfinitelyManyTimes M qBeep := by
  unfold Spec.PA.SentenceTrue Spec.beepsInfinitelyManyTimesForm Spec.BeepsInfinitelyManyTimes
  constructor
  · intro hall n
    have hn := hall (fun _ => 0) n
    rw [PATrace.ex_holds] at hn
    obtain ⟨t, ht⟩ := hn
    exact ⟨t, (seenByForm_exact M qBeep n t _ (by simp [Spec.PA.Env.update]) rfl).mp ht⟩
  · intro hmany env n
    obtain ⟨t, ht⟩ := hmany n
    rw [PATrace.ex_holds]
    exact ⟨t, (seenByForm_exact M qBeep n t _ (by simp [Spec.PA.Env.update]) rfl).mpr ht⟩

#print axioms beepsInfinitelyOften_iff_manyTimes
#print axioms beepAtForm_exact
#print axioms beepAtNumeralForm_exact
#print axioms beepsInfinitelyOftenForm_exact
#print axioms seenByForm_exact
#print axioms beepsInfinitelyManyTimesForm_exact

end BeeperPA

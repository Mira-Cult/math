import BeeperPA.Machine28_27.Tables
import BeeperPA.Worm.Process

/-!
# Shared Zipper Configurations, `DSeq`, `EvPos` Combinators, and Ones-Count Bounds

Provides:
- Pair alphabet `Pr` (`pX = 10`, `pU = 11`, `pO = 01`, `pG = 00`), `encSeq`, and generalized
  settled dispatch `DSeq S h` (specializing to `D28 W h := DSeq ([1, 0] ++ W) h` and
  `D27 W h := DSeq ([1, 0, 0] ++ W) h`).
- Exact zipper `KR q b lr r` and `KL q b lr r` with generic single-step transitions for any `M`.
- Shared positive-step execution `StepsPos M n c c'` and `EvPos M N c P` proving **both**
  `state < 27` (never entering `27` in `M28`) and `¬ (state = 16 ∧ tape head = false)`
  (never executing the marked arm `(16, false)` in `M27`).
- Ones-count physical time lower bounds: `2 * ζ + 3 ≤ t` (`M28`) and `2 * ζ + 5 ≤ t` (`M27`).
-/

set_option autoImplicit false

namespace BeeperPA.Machine28_27

open BeeperPA

/-! ## 1. Pair Alphabet `Pr`, `encSeq`, and `DSeq` / `D28` / `D27` -/

inductive Pr where
  | pX | pU | pO | pG
  deriving DecidableEq, Repr

def fb : Pr → Bool
  | .pX | .pU => true
  | .pO | .pG => false

def sb : Pr → Bool
  | .pU | .pO => true
  | .pX | .pG => false

def cells : List Pr → List Bool
  | []      => []
  | p :: ps => fb p :: sb p :: cells ps

def rc (W : List Pr) : List Bool :=
  (cells W).reverse

def mark : Pr → Pr
  | .pX => .pG
  | .pU => .pO
  | p   => p

def XU (p : Pr) : Prop := p = .pX ∨ p = .pU

def AllXU : List Pr → Prop
  | []      => True
  | p :: ps => XU p ∧ AllXU ps

def countX : List Pr → Nat
  | []        => 0
  | .pX :: ps => 1 + countX ps
  | _ :: ps   => countX ps

@[simp] theorem cells_nil : cells [] = [] := rfl
@[simp] theorem cells_cons (p : Pr) (ps : List Pr) :
    cells (p :: ps) = fb p :: sb p :: cells ps := rfl

theorem cells_append : (W1 W2 : List Pr) →
    cells (W1 ++ W2) = cells W1 ++ cells W2
  | [], _      => rfl
  | p :: ps, W2 => by simp [cells_append ps W2]

@[simp] theorem cells_length : (W : List Pr) → (cells W).length = 2 * W.length
  | []      => rfl
  | _ :: ps => by simp [cells_length ps]; omega

@[simp] theorem rc_nil : rc [] = [] := rfl

theorem rc_singleton (p : Pr) : rc [p] = [sb p, fb p] := rfl

theorem rc_append (W1 W2 : List Pr) : rc (W1 ++ W2) = rc W2 ++ rc W1 := by
  unfold rc
  rw [cells_append, List.reverse_append]

theorem rc_cons (p : Pr) (W : List Pr) : rc (p :: W) = rc W ++ [sb p, fb p] := by
  change rc ([p] ++ W) = rc W ++ [sb p, fb p]
  rw [rc_append, rc_singleton]

theorem rc_snoc (W : List Pr) (p : Pr) : rc (W ++ [p]) = sb p :: fb p :: rc W := by
  rw [rc_append, rc_singleton]
  rfl

theorem replicate_snoc {α : Type} (n : Nat) (x : α) :
    List.replicate (n + 1) x = List.replicate n x ++ [x] := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (x :: ·) ih

theorem rc_replicate_snoc (n : Nat) (p : Pr) :
    rc (List.replicate (n + 1) p) = sb p :: fb p :: rc (List.replicate n p) := by
  rw [replicate_snoc, rc_snoc]

theorem cells_replicate_pG : (n : Nat) →
    cells (List.replicate n .pG) = List.replicate (2 * n) false
  | 0     => rfl
  | n + 1 => by
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [List.replicate_succ, cells_cons, cells_replicate_pG n, h2]
    rfl

theorem rc_replicate_pG (n : Nat) :
    rc (List.replicate n .pG) = List.replicate (2 * n) false := by
  unfold rc
  rw [cells_replicate_pG, List.reverse_replicate]

theorem cells_replicate_pU : (n : Nat) →
    cells (List.replicate n .pU) = List.replicate (2 * n) true
  | 0     => rfl
  | n + 1 => by
    have h2 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [List.replicate_succ, cells_cons, cells_replicate_pU n, h2]
    rfl

theorem AllXU_append : {W1 W2 : List Pr} → AllXU W1 → AllXU W2 → AllXU (W1 ++ W2)
  | [], _, _, h2          => h2
  | _ :: _, _, ⟨hp, h1⟩, h2 => ⟨hp, AllXU_append h1 h2⟩

theorem AllXU_split : {W1 W2 : List Pr} → AllXU (W1 ++ W2) → AllXU W1 ∧ AllXU W2
  | [], _, h          => ⟨trivial, h⟩
  | _ :: _, _, ⟨hp, h⟩ =>
    let ⟨h1, h2⟩ := AllXU_split h
    ⟨⟨hp, h1⟩, h2⟩

theorem AllXU_replicate_pX : (n : Nat) → AllXU (List.replicate n .pX)
  | 0     => trivial
  | n + 1 => ⟨.inl rfl, AllXU_replicate_pX n⟩

theorem AllXU_replicate_pU : (n : Nat) → AllXU (List.replicate n .pU)
  | 0     => trivial
  | n + 1 => ⟨.inr rfl, AllXU_replicate_pU n⟩

@[simp] theorem countX_nil : countX [] = 0 := rfl
@[simp] theorem countX_cons_pX (ps : List Pr) : countX (.pX :: ps) = 1 + countX ps := rfl
@[simp] theorem countX_cons_pU (ps : List Pr) : countX (.pU :: ps) = countX ps := rfl

theorem countX_append : (W1 W2 : List Pr) →
    countX (W1 ++ W2) = countX W1 + countX W2
  | [], _          => by simp
  | .pX :: ps, W2  => by simp [countX_append ps W2]; omega
  | .pU :: ps, W2  => by simp [countX_append ps W2]
  | .pO :: ps, W2  => by simp [countX, countX_append ps W2]
  | .pG :: ps, W2  => by simp [countX, countX_append ps W2]

@[simp] theorem countX_replicate_pX : (n : Nat) → countX (List.replicate n .pX) = n
  | 0     => rfl
  | n + 1 => by simp [List.replicate_succ, countX_replicate_pX n]; omega

@[simp] theorem countX_replicate_pU : (n : Nat) → countX (List.replicate n .pU) = 0
  | 0     => rfl
  | n + 1 => by simp [List.replicate_succ, countX_replicate_pU n]

theorem countX_le_length : (W : List Pr) → countX W ≤ W.length
  | []        => Nat.le_refl 0
  | .pX :: ps => by have := countX_le_length ps; simp; omega
  | .pU :: ps => by have := countX_le_length ps; simp; omega
  | .pO :: ps => by have := countX_le_length ps; simp [countX]; omega
  | .pG :: ps => by have := countX_le_length ps; simp [countX]; omega

/-- Pair-word of a reversed natural-number list: `a ↦ X^a`, entries separated by `U`. -/
def pw : List Nat → List Pr
  | []          => []
  | [a]         => List.replicate a .pX
  | a :: b :: t => List.replicate a .pX ++ .pU :: pw (b :: t)

@[simp] theorem pw_nil : pw [] = [] := rfl
@[simp] theorem pw_singleton (a : Nat) : pw [a] = List.replicate a .pX := rfl

theorem pw_cons_ne (a : Nat) {T : List Nat} (hne : T ≠ []) :
    pw (a :: T) = List.replicate a .pX ++ .pU :: pw T := by
  cases T with
  | nil       => exact absurd rfl hne
  | cons _ _  => rfl

theorem pw_replicate_zero_append (z : Nat) {T : List Nat} (hne : T ≠ []) :
    pw (List.replicate z 0 ++ T) = List.replicate z .pU ++ pw T := by
  induction z with
  | zero => rfl
  | succ z ih =>
    have hne' : List.replicate z 0 ++ T ≠ [] := fun h => hne (List.append_eq_nil_iff.mp h).2
    rw [List.replicate_succ, List.cons_append, pw_cons_ne 0 hne', ih]
    rfl

theorem AllXU_pw : (T : List Nat) → AllXU (pw T)
  | []          => trivial
  | [a]         => AllXU_replicate_pX a
  | a :: b :: t => AllXU_append (AllXU_replicate_pX a) ⟨.inr rfl, AllXU_pw (b :: t)⟩

/-- Bit-level reverse encoding of a sequence `S`. -/
def encSeq (S : List Nat) : List Bool :=
  cells (pw S.reverse)

/-- Generalized settled dispatch configuration `D(S, h)` in state `14`. -/
def DSeq (S : List Nat) (h : Int) : Spec.Config :=
  { state := some 14
  , head  := h
  , tape  := fun p =>
      if p ≤ h then false
      else (encSeq S).getD (p - (h + 1)).toNat false }

/-- Settled dispatch for `M28` (`S = [1, 0] ++ W`). -/
abbrev D28 (W : Worm.Worm) (h : Int) : Spec.Config :=
  DSeq ([1, 0] ++ W) h

/-- Mature settled dispatch for `M27` (`S = [1, 0, 0] ++ W`). -/
abbrev D27 (W : Worm.Worm) (h : Int) : Spec.Config :=
  DSeq ([1, 0, 0] ++ W) h

/-! ## 2. Exact Zipper Configurations `KR` and `KL` on `Spec.Config` -/

def zipperTape (b : Int) (lr r : List Bool) (p : Int) : Bool :=
  if b ≤ p then r.getD (p - b).toNat false
  else lr.getD (b - 1 - p).toNat false

def KR (q : Nat) (b : Int) (lr r : List Bool) : Spec.Config :=
  { state := some q, head := b, tape := zipperTape b lr r }

def KL (q : Nat) (b : Int) (lr r : List Bool) : Spec.Config :=
  { state := some q, head := b - 1, tape := zipperTape b lr r }

theorem getD_append_false : (L : List Bool) → (i : Nat) →
    (L ++ [false]).getD i false = L.getD i false
  | [], 0          => rfl
  | [], _ + 1      => rfl
  | _ :: _, 0      => rfl
  | _ :: xs, i + 1 => getD_append_false xs i

theorem zipperTape_padL (b : Int) (lr r : List Bool) :
    zipperTape b (lr ++ [false]) r = zipperTape b lr r := by
  funext p
  unfold zipperTape
  split
  · rfl
  · exact getD_append_false lr (b - 1 - p).toNat

theorem zipperTape_padR (b : Int) (lr r : List Bool) :
    zipperTape b lr (r ++ [false]) = zipperTape b lr r := by
  funext p
  unfold zipperTape
  split
  · exact getD_append_false r (p - b).toNat
  · rfl

theorem KR_padL (q : Nat) (b : Int) (lr r : List Bool) :
    KR q b (lr ++ [false]) r = KR q b lr r := by
  simp [KR, zipperTape_padL]

theorem KR_padR (q : Nat) (b : Int) (lr r : List Bool) :
    KR q b lr (r ++ [false]) = KR q b lr r := by
  simp [KR, zipperTape_padR]

theorem KL_padL (q : Nat) (b : Int) (lr r : List Bool) :
    KL q b (lr ++ [false]) r = KL q b lr r := by
  simp [KL, zipperTape_padL]

theorem KL_padR (q : Nat) (b : Int) (lr r : List Bool) :
    KL q b lr (r ++ [false]) = KL q b lr r := by
  simp [KL, zipperTape_padR]

theorem zipperTape_shift (b : Int) (x : Bool) (lr r : List Bool) :
    zipperTape (b + 1) (x :: lr) r = zipperTape b lr (x :: r) := by
  funext p
  unfold zipperTape
  by_cases hp1 : b + 1 ≤ p
  · have hp0 : b ≤ p := by omega
    have hidx : (p - b).toNat = (p - (b + 1)).toNat + 1 := by omega
    rw [if_pos hp1, if_pos hp0, hidx]
    rfl
  · by_cases hp0 : b ≤ p
    · have heq : p = b := by omega
      subst heq
      rw [if_neg hp1, if_pos (Int.le_refl p)]
      have hz1 : (p + 1 - 1 - p).toNat = 0 := by omega
      have hz2 : (p - p).toNat = 0 := by omega
      rw [hz1, hz2]
      rfl
    · rw [if_neg hp1, if_neg hp0]
      have hidx : (b + 1 - 1 - p).toNat = (b - 1 - p).toNat + 1 := by omega
      rw [hidx]
      rfl

theorem KL_cons (q : Nat) (b : Int) (x : Bool) (lr r : List Bool) :
    KL q b (x :: lr) r = KR q (b - 1) lr (x :: r) := by
  unfold KL KR
  congr 1
  have hb : b = (b - 1) + 1 := by omega
  conv => lhs; rw [hb]
  exact zipperTape_shift (b - 1) x lr r

theorem zipperTape_at_head (b : Int) (lr : List Bool) (x : Bool) (r : List Bool) :
    zipperTape b lr (x :: r) b = x := by
  unfold zipperTape
  rw [if_pos (Int.le_refl b)]
  have hz : (b - b).toNat = 0 := by omega
  rw [hz]
  rfl

theorem zipperTape_write_head (b : Int) (lr : List Bool) (x w : Bool) (r : List Bool) :
    (fun p => if p = b then w else zipperTape b lr (x :: r) p) = zipperTape b lr (w :: r) := by
  funext p
  by_cases hpb : p = b
  · subst hpb
    rw [if_pos rfl, zipperTape_at_head]
  · rw [if_neg hpb]
    unfold zipperTape
    by_cases hle : b ≤ p
    · rw [if_pos hle, if_pos hle]
      have hidx : (p - b).toNat = (p - b - 1).toNat + 1 := by omega
      rw [hidx]
      rfl
    · rw [if_neg hle, if_neg hle]

theorem initConfig_eq_KR (M : Spec.Machine) (hEnt : M.entry = 13) :
    Spec.initConfig M = KR 13 0 [] [] := by
  unfold Spec.initConfig KR zipperTape
  rw [hEnt]
  congr 1
  funext p
  split <;> simp

theorem DSeq_eq_KR (S : List Nat) (h : Int) :
    DSeq S h = KR 14 h [] (false :: encSeq S) := by
  unfold DSeq KR zipperTape
  congr 1
  funext p
  by_cases hle : p ≤ h
  · rw [if_pos hle]
    by_cases hge : h ≤ p
    · have heq : p = h := by omega
      subst heq
      rw [if_pos (Int.le_refl p)]
      have hz : (p - p).toNat = 0 := by omega
      rw [hz]
      rfl
    · rw [if_neg hge]
      simp
  · rw [if_neg hle]
    have hge : h ≤ p := by omega
    rw [if_pos hge]
    have hidx : (p - h).toNat = (p - (h + 1)).toNat + 1 := by omega
    rw [hidx]
    rfl

/-! ## 3. Generic Single-Step Zipper Transitions for Arbitrary `M : Spec.Machine` -/

theorem step_KR_R (M : Spec.Machine) {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    (hd : delta M q x = some { write := w, dir := .R, next := some q' }) :
    Spec.step M (KR q b lr (x :: r)) = KR q' (b + 1) (w :: lr) r := by
  unfold delta at hd
  unfold Spec.step KR
  dsimp only
  cases hrow : Spec.lookupRow M.table q with
  | none => rw [hrow] at hd; nomatch hd
  | some row =>
    rcases row with ⟨tr0, tr1⟩
    rw [hrow] at hd
    injection hd with htr
    dsimp only
    simp only [zipperTape_at_head, htr, Spec.Dir.stepHead]
    rw [zipperTape_write_head, ← zipperTape_shift]

theorem step_KR_L (M : Spec.Machine) {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    (hd : delta M q x = some { write := w, dir := .L, next := some q' }) :
    Spec.step M (KR q b lr (x :: r)) = KL q' b lr (w :: r) := by
  unfold delta at hd
  unfold Spec.step KR KL
  dsimp only
  cases hrow : Spec.lookupRow M.table q with
  | none => rw [hrow] at hd; nomatch hd
  | some row =>
    rcases row with ⟨tr0, tr1⟩
    rw [hrow] at hd
    injection hd with htr
    dsimp only
    simp only [zipperTape_at_head, htr, Spec.Dir.stepHead]
    rw [zipperTape_write_head]

theorem step_KL_R (M : Spec.Machine) {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    (hd : delta M q x = some { write := w, dir := .R, next := some q' }) :
    Spec.step M (KL q b (x :: lr) r) = KR q' b (w :: lr) r := by
  rw [KL_cons, step_KR_R M hd]
  have hb : b - 1 + 1 = b := by omega
  rw [hb]

theorem step_KL_L (M : Spec.Machine) {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    (hd : delta M q x = some { write := w, dir := .L, next := some q' }) :
    Spec.step M (KL q b (x :: lr) r) = KL q' (b - 1) lr (w :: r) := by
  rw [KL_cons, step_KR_L M hd]

/-! ## 4. Shared Positive-Step Execution `StepsPos` and `EvPos` -/

def PosSafeCfg (c : Spec.Config) : Prop :=
  (∃ q : Nat, c.state = some q ∧ q < 27) ∧ ¬ (c.state = some 16 ∧ c.tape c.head = false)

def StepsPos (M : Spec.Machine) (n : Nat) (c c' : Spec.Config) : Prop :=
  runFrom M n c = c' ∧
  (∀ i : Nat, i < n → PosSafeCfg (runFrom M i c)) ∧
  (∀ i : Nat, i < n → ∃ q' : Nat, (runFrom M (i + 1) c).state = some q' ∧ q' < 27)

def EvPos (M : Spec.Machine) (N : Nat) (c : Spec.Config) (P : Spec.Config → Prop) : Prop :=
  ∃ c' : Spec.Config, ∃ n : Nat, n ≤ N ∧ StepsPos M n c c' ∧ P c'

theorem stepsPos_no_state27 {M : Spec.Machine} {n : Nat} {c c' : Spec.Config}
    (hs : StepsPos M n c c') :
    ∀ i : Nat, i < n → (runFrom M (i + 1) c).state ≠ some qBeep28 := by
  intro i hi h27
  obtain ⟨q', hst, hlt⟩ := hs.2.2 i hi
  rw [h27] at hst
  injection hst with heq
  dsimp [qBeep28] at heq
  omega

theorem stepsPos_no_mark16 {M : Spec.Machine} {n : Nat} {c c' : Spec.Config}
    (hs : StepsPos M n c c') :
    ∀ i : Nat, i < n →
      ¬ ((runFrom M i c).state = some qMark27 ∧ (runFrom M i c).tape (runFrom M i c).head = symMark27) := by
  intro i hi
  exact (hs.2.1 i hi).2

theorem ev_done {M : Spec.Machine} {c : Spec.Config} {P : Spec.Config → Prop} (hP : P c) :
    EvPos M 0 c P :=
  ⟨c, 0, Nat.le_refl 0, ⟨rfl, (fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩, hP⟩

theorem ev_mono {M : Spec.Machine} {N1 N2 : Nat} {c : Spec.Config} {P : Spec.Config → Prop}
    (hle : N1 ≤ N2) (h : EvPos M N1 c P) : EvPos M N2 c P := by
  rcases h with ⟨c', n, hn, hs, hp⟩
  exact ⟨c', n, Nat.le_trans hn hle, hs, hp⟩

theorem stepsPos_trans {M : Spec.Machine} {n1 n2 : Nat} {c1 c2 c3 : Spec.Config}
    (h1 : StepsPos M n1 c1 c2) (h2 : StepsPos M n2 c2 c3) :
    StepsPos M (n1 + n2) c1 c3 := by
  refine ⟨by rw [runFrom_add, h1.1, h2.1], ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_or_ge i n1 with hlt | hge
    · exact h1.2.1 i hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      rw [runFrom_add, h1.1]
      exact h2.2.1 k (by omega)
  · intro i hi
    rcases Nat.lt_or_ge i n1 with hlt | hge
    · exact h1.2.2 i hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
      have hadd : n1 + k + 1 = n1 + (k + 1) := by omega
      rw [hadd, runFrom_add, h1.1]
      exact h2.2.2 k (by omega)

theorem ev_bind {M : Spec.Machine} {N1 N2 : Nat} {c : Spec.Config} {Q P : Spec.Config → Prop}
    (h1 : EvPos M N1 c Q) (h2 : ∀ c1, Q c1 → EvPos M N2 c1 P) :
    EvPos M (N1 + N2) c P := by
  rcases h1 with ⟨c1, n1, hn1, hs1, hq⟩
  rcases h2 c1 hq with ⟨c2, n2, hn2, hs2, hp⟩
  exact ⟨c2, n1 + n2, Nat.add_le_add hn1 hn2, stepsPos_trans hs1 hs2, hp⟩

theorem ev_step_pos {M : Spec.Machine} {N : Nat} {c c' : Spec.Config} {P : Spec.Config → Prop}
    (hsafe : PosSafeCfg c)
    (hstep : Spec.step M c = c')
    (hnext : ∃ q' : Nat, c'.state = some q' ∧ q' < 27)
    (hk : EvPos M N c' P) : EvPos M (N + 1) c P := by
  rcases hk with ⟨cf, n, hn, ⟨hrun, hsafe_tail, hnext_tail⟩, hp⟩
  refine ⟨cf, n + 1, by omega, ⟨?_, ?_, ?_⟩, hp⟩
  · simp [runFrom_succ, hstep, hrun]
  · intro i hi
    cases i with
    | zero => simpa using hsafe
    | succ j =>
      simp only [runFrom_succ, hstep]
      exact hsafe_tail j (by omega)
  · intro i hi
    cases i with
    | zero =>
      simp only [Nat.zero_add, runFrom_succ, runFrom_zero, hstep]
      exact hnext
    | succ j =>
      have hsucc : j + 1 + 1 = (j + 1) + 1 := rfl
      rw [runFrom_succ, hstep]
      exact hnext_tail j (by omega)

theorem eRR {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    {P : Spec.Config → Prop}
    (hd : posDelta q x = some { write := w, dir := .R, next := some q' })
    (hk : EvPos M N (KR q' (b + 1) (w :: lr) r) P) :
    EvPos M (N + 1) (KR q b lr (x :: r)) P := by
  obtain ⟨hq, hnot16, q0, hnxt, hq0⟩ := posDelta_safe q x _ hd
  injection hnxt with hqq0
  subst hqq0
  refine ev_step_pos ?_ (step_KR_R M (hM q x _ hd)) ⟨q', rfl, hq0⟩ hk
  refine ⟨⟨q, rfl, hq⟩, ?_⟩
  rintro ⟨hst, htp⟩
  injection hst with hq16
  dsimp only [KR] at htp
  rw [zipperTape_at_head] at htp
  exact hnot16 ⟨hq16, htp⟩

theorem eRL {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    {P : Spec.Config → Prop}
    (hd : posDelta q x = some { write := w, dir := .L, next := some q' })
    (hk : EvPos M N (KL q' b lr (w :: r)) P) :
    EvPos M (N + 1) (KR q b lr (x :: r)) P := by
  obtain ⟨hq, hnot16, q0, hnxt, hq0⟩ := posDelta_safe q x _ hd
  injection hnxt with hqq0
  subst hqq0
  refine ev_step_pos ?_ (step_KR_L M (hM q x _ hd)) ⟨q', rfl, hq0⟩ hk
  refine ⟨⟨q, rfl, hq⟩, ?_⟩
  rintro ⟨hst, htp⟩
  injection hst with hq16
  dsimp only [KR] at htp
  rw [zipperTape_at_head] at htp
  exact hnot16 ⟨hq16, htp⟩

theorem eLR {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    {P : Spec.Config → Prop}
    (hd : posDelta q x = some { write := w, dir := .R, next := some q' })
    (hk : EvPos M N (KR q' b (w :: lr) r) P) :
    EvPos M (N + 1) (KL q b (x :: lr) r) P := by
  rw [KL_cons]
  exact eRR hM hd (by
    have hb : (b - 1) + 1 = b := by omega
    rw [hb]; exact hk)

theorem eLL {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    {P : Spec.Config → Prop}
    (hd : posDelta q x = some { write := w, dir := .L, next := some q' })
    (hk : EvPos M N (KL q' (b - 1) lr (w :: r)) P) :
    EvPos M (N + 1) (KL q b (x :: lr) r) P := by
  rw [KL_cons]
  exact eRL hM hd hk

attribute [irreducible] zipperTape

/-! ## 5. Generic Bit-Repeat and Pair-Word Scan Lemmas on `EvPos M` -/

theorem scan1R {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} {q : Nat} {x : Bool} {P : Spec.Config → Prop}
    (hd : posDelta q x = some { write := x, dir := .R, next := some q }) :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    EvPos M N (KR q (b + ↑k) (List.replicate k x ++ lr) r) P →
    EvPos M (N + k) (KR q b lr (List.replicate k x ++ r)) P
  | 0, b, lr, r, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    simp only [List.replicate_succ, List.cons_append]
    have h1 := eRR hM hd (scan1R hM hd k (b + 1) (x :: lr) r (by
      have hb : (b + 1) + ↑k = b + ↑(k + 1) := by omega
      have hrep : List.replicate k x ++ (x :: lr) = List.replicate (k + 1) x ++ lr := by
        rw [replicate_snoc, List.append_assoc]; rfl
      rw [hb, hrep]
      exact hk))
    have hN : N + k + 1 = N + (k + 1) := by omega
    rwa [hN] at h1

theorem scan1L {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} {q : Nat} {x : Bool} {P : Spec.Config → Prop}
    (hd : posDelta q x = some { write := x, dir := .L, next := some q }) :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    EvPos M N (KL q (b - ↑k) lr (List.replicate k x ++ r)) P →
    EvPos M (N + k) (KL q b (List.replicate k x ++ lr) r) P
  | 0, b, lr, r, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    simp only [List.replicate_succ, List.cons_append]
    have h1 := eLL hM hd (scan1L hM hd k (b - 1) lr (x :: r) (by
      have hb : (b - 1) - ↑k = b - ↑(k + 1) := by omega
      have hrep : List.replicate k x ++ (x :: r) = List.replicate (k + 1) x ++ r := by
        rw [replicate_snoc, List.append_assoc]; rfl
      rw [hb, hrep]
      exact hk))
    have hN : N + k + 1 = N + (k + 1) := by omega
    rwa [hN] at h1

theorem scanR {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (qa : Nat) (m : Pr → Nat) (f : Pr → Pr) (Q : Pr → Prop)
    {P : Spec.Config → Prop}
    (hArm : ∀ p, Q p →
      posDelta qa (fb p) = some { write := fb (f p), dir := .R, next := some (m p) } ∧
      posDelta (m p) (sb p) = some { write := sb (f p), dir := .R, next := some qa }) :
    (W : List Pr) → (∀ p ∈ W, Q p) → (b : Int) → (lr r : List Bool) →
    EvPos M N (KR qa (b + 2 * ↑W.length) (rc (W.map f) ++ lr) r) P →
    EvPos M (N + 2 * W.length) (KR qa b lr (cells W ++ r)) P
  | [], _, b, lr, r, hk => by simpa using hk
  | p :: ws, hW, b, lr, r, hk => by
    obtain ⟨hd1, hd2⟩ := hArm p (hW p (.head ws))
    simp only [cells_cons, List.cons_append]
    have hstep :=
      eRR hM hd1 <|
      eRR hM hd2 <|
      scanR hM qa m f Q hArm ws (fun x hx => hW x (.tail p hx))
        ((b + 1) + 1) (sb (f p) :: fb (f p) :: lr) r (by
          have hb : ((b + 1) + 1) + 2 * ↑ws.length = b + 2 * ↑(p :: ws).length := by
            simp; omega
          have hrc : rc (ws.map f) ++ (sb (f p) :: fb (f p) :: lr) =
              rc ((p :: ws).map f) ++ lr := by
            simp only [List.map_cons, rc_cons, List.append_assoc]
            rfl
          rw [hb, hrc]
          exact hk)
    have hN : N + 2 * ws.length + 1 + 1 = N + 2 * (p :: ws).length := by simp; omega
    rwa [hN] at hstep

theorem scanL {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (qb : Nat) (m : Pr → Nat) (f : Pr → Pr) (Q : Pr → Prop)
    {P : Spec.Config → Prop}
    (hArm : ∀ p, Q p →
      posDelta qb (sb p) = some { write := sb (f p), dir := .L, next := some (m p) } ∧
      posDelta (m p) (fb p) = some { write := fb (f p), dir := .L, next := some qb }) :
    (W : List Pr) → (∀ p ∈ W, Q p) → (b : Int) → (lr r : List Bool) →
    EvPos M N (KL qb (b - 2 * ↑W.length) lr (cells (W.map f) ++ r)) P →
    EvPos M (N + 2 * W.length) (KL qb b (rc W ++ lr) r) P
  | [], _, b, lr, r, hk => by simpa using hk
  | p :: ws, hW, b, lr, r, hk => by
    obtain ⟨hd1, hd2⟩ := hArm p (hW p (.head ws))
    rw [rc_cons, List.append_assoc]
    have hinner :
        EvPos M (N + 2) (KL qb (b - 2 * ↑ws.length) ([sb p, fb p] ++ lr)
          (cells (ws.map f) ++ r)) P := by
      have hs := eLL hM hd1 (eLL hM hd2 (by
        have hb : (b - 2 * ↑ws.length - 1) - 1 = b - 2 * ↑(p :: ws).length := by
          simp; omega
        have hc : fb (f p) :: sb (f p) :: (cells (ws.map f) ++ r) =
            cells ((p :: ws).map f) ++ r := rfl
        rw [hb, hc]
        exact hk))
      simpa [Nat.add_assoc] using hs
    have hstep := scanL hM qb m f Q hArm ws (fun x hx => hW x (.tail p hx))
      b ([sb p, fb p] ++ lr) r hinner
    have hN : N + 2 + 2 * ws.length = N + 2 * (p :: ws).length := by simp; omega
    rwa [hN] at hstep

theorem skipR {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (qa : Nat) (m : Pr → Nat) (Q : Pr → Prop)
    {P : Spec.Config → Prop}
    (hArm : ∀ p, Q p →
      posDelta qa (fb p) = some { write := fb p, dir := .R, next := some (m p) } ∧
      posDelta (m p) (sb p) = some { write := sb p, dir := .R, next := some qa })
    (W : List Pr) (hW : ∀ p ∈ W, Q p) (b : Int) (lr r : List Bool)
    (hk : EvPos M N (KR qa (b + 2 * ↑W.length) (rc W ++ lr) r) P) :
    EvPos M (N + 2 * W.length) (KR qa b lr (cells W ++ r)) P := by
  apply scanR hM qa m id Q hArm W hW b lr r
  simpa using hk

theorem skipL {M : Spec.Machine} (hM : PosCompatible M)
    {N : Nat} (qb : Nat) (m : Pr → Nat) (Q : Pr → Prop)
    {P : Spec.Config → Prop}
    (hArm : ∀ p, Q p →
      posDelta qb (sb p) = some { write := sb p, dir := .L, next := some (m p) } ∧
      posDelta (m p) (fb p) = some { write := fb p, dir := .L, next := some qb })
    (W : List Pr) (hW : ∀ p ∈ W, Q p) (b : Int) (lr r : List Bool)
    (hk : EvPos M N (KL qb (b - 2 * ↑W.length) lr (cells W ++ r)) P) :
    EvPos M (N + 2 * W.length) (KL qb b (rc W ++ lr) r) P := by
  apply scanL hM qb m id Q hArm W hW b lr r
  simpa using hk

theorem mem_of_AllXU : {W : List Pr} → AllXU W → ∀ p ∈ W, XU p
  | [], _, _, hp => nomatch hp
  | q :: qs, ⟨hq, hqs⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hq
    · exact mem_of_AllXU hqs p hmem

/-! ## 6. Tape Ones-Count Physical Time Lower Bounds (`M28` and `M27`) -/

theorem encSeq_allZero_28 (ζ : Nat) :
    encSeq ([1, 0] ++ List.replicate ζ 0) = List.replicate (2 * ζ + 3) true ++ [false] := by
  unfold encSeq
  have hrev : ([1, 0] ++ List.replicate ζ 0).reverse = List.replicate (ζ + 1) 0 ++ [1] := by
    rw [List.reverse_append, List.reverse_replicate]
    change List.replicate ζ 0 ++ [0, 1] = List.replicate (ζ + 1) 0 ++ [1]
    rw [replicate_snoc, List.append_assoc]
    rfl
  rw [hrev, pw_replicate_zero_append (ζ + 1) (T := [1]) (by simp), pw_singleton]
  rw [cells_append, cells_replicate_pU]
  change List.replicate (2 * (ζ + 1)) true ++ [true, false] =
    List.replicate (2 * ζ + 3) true ++ [false]
  have hlen : 2 * ζ + 3 = 2 * (ζ + 1) + 1 := by omega
  rw [hlen, replicate_snoc, List.append_assoc]
  rfl

theorem encSeq_allZero_27 (ζ : Nat) :
    encSeq ([1, 0, 0] ++ List.replicate ζ 0) = List.replicate (2 * ζ + 5) true ++ [false] := by
  unfold encSeq
  have hrev : ([1, 0, 0] ++ List.replicate ζ 0).reverse = List.replicate (ζ + 2) 0 ++ [1] := by
    rw [List.reverse_append, List.reverse_replicate]
    change List.replicate ζ 0 ++ [0, 0, 1] = List.replicate (ζ + 2) 0 ++ [1]
    rw [replicate_snoc (ζ + 1) 0, replicate_snoc ζ 0, List.append_assoc, List.append_assoc]
    rfl
  rw [hrev, pw_replicate_zero_append (ζ + 2) (T := [1]) (by simp), pw_singleton]
  rw [cells_append, cells_replicate_pU]
  change List.replicate (2 * (ζ + 2)) true ++ [true, false] =
    List.replicate (2 * ζ + 5) true ++ [false]
  have hlen : 2 * ζ + 5 = 2 * (ζ + 2) + 1 := by omega
  rw [hlen, replicate_snoc, List.append_assoc]
  rfl

/-- Physical written-ones lower bound for `M28`: `D28 (0^ζ) h` at time `t` implies `2 * ζ + 3 ≤ t`. -/
theorem m28_ones_lower_bound (t ζ : Nat) (h : Int)
    (hRun : Spec.run M28 t = D28 (List.replicate ζ 0) h) :
    2 * ζ + 3 ≤ t := by
  let L := intRange (h + 1) (2 * ζ + 3)
  have hle : (L.filter (Spec.run M28 t).tape).length ≤ t :=
    filter_run_tape_le M28 (intRange_nodup (h + 1) (2 * ζ + 3)) t
  rw [hRun] at hle
  have hall : ∀ p ∈ L, (D28 (List.replicate ζ 0) h).tape p = true := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_intRange hp
    unfold D28 DSeq
    dsimp only
    have hnot : ¬ (p ≤ h) := by omega
    rw [if_neg hnot, encSeq_allZero_28]
    apply getD_replicate_true_append
    omega
  rw [filter_all_true hall, intRange_length] at hle
  exact hle

/-- Physical written-ones lower bound for `M27`: `D27 (0^ζ) h` at time `t` implies `2 * ζ + 5 ≤ t`. -/
theorem m27_ones_lower_bound (t ζ : Nat) (h : Int)
    (hRun : Spec.run M27 t = D27 (List.replicate ζ 0) h) :
    2 * ζ + 5 ≤ t := by
  let L := intRange (h + 1) (2 * ζ + 5)
  have hle : (L.filter (Spec.run M27 t).tape).length ≤ t :=
    filter_run_tape_le M27 (intRange_nodup (h + 1) (2 * ζ + 5)) t
  rw [hRun] at hle
  have hall : ∀ p ∈ L, (D27 (List.replicate ζ 0) h).tape p = true := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_intRange hp
    unfold D27 DSeq
    dsimp only
    have hnot : ¬ (p ≤ h) := by omega
    rw [if_neg hnot, encSeq_allZero_27]
    apply getD_replicate_true_append
    omega
  rw [filter_all_true hall, intRange_length] at hle
  exact hle

end BeeperPA.Machine28_27

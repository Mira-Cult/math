import BeeperPA.Machine26Stair.Table
import BeeperPA.Worm.Process

/-!
# Zipper Configurations, Settled Dispatch `D26`, `EvNoMark26` Combinators, Cold Boot, and Ones Bound

Defines:
- Pair alphabet `Pr` (`pX = 10`, `pU = 11`, `pO = 01`, `pG = 00`), `encSeq26`, `DSeq26`, and `D26`.
- Exact zipper views `KR q b lr r` and `KL q b lr r` with generic single-step transitions for `M26`.
- No-mark execution `StepsNoMark26` and `EvNoMark26` proving `state < 26` and
  `¬ (state = some 11 ∧ tape head = false)` at every step.
- Generic bit-repeat and pair-word scan combinators on `EvNoMark26` (`scan1R`, `scan1L`,
  `scanR`, `scanL`, `skipR`, `skipL`, `skipL6`, `scanR_15_20`, `skipR_20_pX_pU`).
- Cold blank bootstrap `m26_cold_boot : Spec.run M26 40 = D26 [0] 0`.
- Physical written-ones lower bound `m26_ones_lower_bound : 2 * ζ + 2 ≤ t`.
-/

set_option autoImplicit false

namespace BeeperPA.Machine26Stair

open BeeperPA

/-! ## 1. Pair Alphabet `Pr`, `encSeq26`, `DSeq26`, and `D26` -/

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
  | [], _       => rfl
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

theorem replicate_add_eq {α : Type} : (a b : Nat) → (x : α) →
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x
  | 0, _, _     => by simp
  | a + 1, b, x => by
    have : a + 1 + b = (a + b) + 1 := by omega
    rw [List.replicate_succ, List.cons_append, replicate_add_eq a b x, this, List.replicate_succ]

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
  | [], _, _, h2            => h2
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

theorem mem_of_AllXU : {W : List Pr} → AllXU W → ∀ p ∈ W, XU p
  | [], _, _, hp          => nomatch hp
  | q :: qs, ⟨hq, hqs⟩, p, hp => by
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact hq
    · exact mem_of_AllXU hqs p hmem

@[simp] theorem countX_nil : countX [] = 0 := rfl
@[simp] theorem countX_cons_pX (ps : List Pr) : countX (.pX :: ps) = 1 + countX ps := rfl
@[simp] theorem countX_cons_pU (ps : List Pr) : countX (.pU :: ps) = countX ps := rfl

theorem countX_append : (W1 W2 : List Pr) →
    countX (W1 ++ W2) = countX W1 + countX W2
  | [], _         => by simp
  | .pX :: ps, W2 => by simp [countX_append ps W2]; omega
  | .pU :: ps, W2 => by simp [countX_append ps W2]
  | .pO :: ps, W2 => by simp [countX, countX_append ps W2]
  | .pG :: ps, W2 => by simp [countX, countX_append ps W2]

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
  | nil      => exact absurd rfl hne
  | cons _ _ => rfl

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
def encSeq26 (S : List Nat) : List Bool :=
  cells (pw S.reverse)

/-- Generalized settled dispatch configuration `DSeq26 S h` in state `19` (`Q38`),
    with `false` at `h` and `h + 1` and `encSeq26 S` starting at `h + 2`. -/
def DSeq26 (S : List Nat) (h : Int) : Spec.Config :=
  { state := some 19
  , head  := h
  , tape  := fun p =>
      if p ≤ h + 1 then false
      else (encSeq26 S).getD (p - (h + 2)).toNat false }

/-- Settled dispatch configuration `D26 W h` for a nonempty word `W` (`[0, 0] ++ W`). -/
abbrev D26 (W : Worm.Worm) (h : Int) : Spec.Config :=
  DSeq26 ([0, 0] ++ W) h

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

theorem initConfig_eq_KR :
    Spec.initConfig M26 = KR 19 0 [] [] := by
  unfold Spec.initConfig KR zipperTape
  rw [m26_entry]
  congr 1
  funext p
  split <;> simp

theorem DSeq26_eq_KR (S : List Nat) (h : Int) :
    DSeq26 S h = KR 19 h [] (false :: false :: encSeq26 S) := by
  unfold DSeq26 KR zipperTape
  congr 1
  funext p
  by_cases hle : p ≤ h + 1
  · rw [if_pos hle]
    by_cases hge : h ≤ p
    · have h01 : p = h ∨ p = h + 1 := by omega
      rw [if_pos hge]
      rcases h01 with rfl | rfl
      · have hz : (p - p).toNat = 0 := by omega
        rw [hz]; rfl
      · have h1 : (h + 1 - h).toNat = 1 := by omega
        rw [h1]; rfl
    · rw [if_neg hge]
      simp
  · rw [if_neg hle]
    have hge : h ≤ p := by omega
    rw [if_pos hge]
    have hidx : (p - h).toNat = (p - (h + 2)).toNat + 2 := by omega
    rw [hidx]
    rfl

/-! ## 3. Generic Single-Step Zipper Transitions for `M26` -/

theorem step_KR_R {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    (hd : delta M26 q x = some { write := w, dir := .R, next := some q' }) :
    Spec.step M26 (KR q b lr (x :: r)) = KR q' (b + 1) (w :: lr) r := by
  unfold delta at hd
  unfold Spec.step KR
  dsimp only
  cases hrow : Spec.lookupRow M26.table q with
  | none => rw [hrow] at hd; nomatch hd
  | some row =>
    rcases row with ⟨tr0, tr1⟩
    rw [hrow] at hd
    injection hd with htr
    dsimp only
    simp only [zipperTape_at_head, htr, Spec.Dir.stepHead]
    rw [zipperTape_write_head, ← zipperTape_shift]

theorem step_KR_L {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    (hd : delta M26 q x = some { write := w, dir := .L, next := some q' }) :
    Spec.step M26 (KR q b lr (x :: r)) = KL q' b lr (w :: r) := by
  unfold delta at hd
  unfold Spec.step KR KL
  dsimp only
  cases hrow : Spec.lookupRow M26.table q with
  | none => rw [hrow] at hd; nomatch hd
  | some row =>
    rcases row with ⟨tr0, tr1⟩
    rw [hrow] at hd
    injection hd with htr
    dsimp only
    simp only [zipperTape_at_head, htr, Spec.Dir.stepHead]
    rw [zipperTape_write_head]

theorem step_KL_R {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    (hd : delta M26 q x = some { write := w, dir := .R, next := some q' }) :
    Spec.step M26 (KL q b (x :: lr) r) = KR q' b (w :: lr) r := by
  rw [KL_cons, step_KR_R hd]
  have hb : b - 1 + 1 = b := by omega
  rw [hb]

theorem step_KL_L {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    (hd : delta M26 q x = some { write := w, dir := .L, next := some q' }) :
    Spec.step M26 (KL q b (x :: lr) r) = KL q' (b - 1) lr (w :: r) := by
  rw [KL_cons, step_KR_L hd]

/-! ## 4. No-Mark Execution `StepsNoMark26` and `EvNoMark26` -/

def NoMarkSafeCfg (c : Spec.Config) : Prop :=
  (∃ q : Nat, c.state = some q ∧ q < 26) ∧ ¬ (c.state = some 11 ∧ c.tape c.head = false)

def StepsNoMark26 (n : Nat) (c c' : Spec.Config) : Prop :=
  runFrom M26 n c = c' ∧
  (∀ i : Nat, i < n → NoMarkSafeCfg (runFrom M26 i c)) ∧
  (∀ i : Nat, i < n → ∃ q' : Nat, (runFrom M26 (i + 1) c).state = some q' ∧ q' < 26)

def EvNoMark26 (N : Nat) (c : Spec.Config) (P : Spec.Config → Prop) : Prop :=
  ∃ c' : Spec.Config, ∃ n : Nat, n ≤ N ∧ StepsNoMark26 n c c' ∧ P c'

theorem stepsNoMark_no_mark11 {n : Nat} {c c' : Spec.Config}
    (hs : StepsNoMark26 n c c') :
    ∀ i : Nat, i < n →
      ¬ ((runFrom M26 i c).state = some qMark26 ∧
         (runFrom M26 i c).tape (runFrom M26 i c).head = symMark26) := by
  intro i hi
  exact (hs.2.1 i hi).2

theorem ev_done {c : Spec.Config} {P : Spec.Config → Prop} (hP : P c) :
    EvNoMark26 0 c P :=
  ⟨c, 0, Nat.le_refl 0, ⟨rfl, (fun _ hi => nomatch hi), (fun _ hi => nomatch hi)⟩, hP⟩

theorem ev_mono {N1 N2 : Nat} {c : Spec.Config} {P : Spec.Config → Prop}
    (hle : N1 ≤ N2) (h : EvNoMark26 N1 c P) : EvNoMark26 N2 c P := by
  rcases h with ⟨c', n, hn, hs, hp⟩
  exact ⟨c', n, Nat.le_trans hn hle, hs, hp⟩

theorem stepsNoMark_trans {n1 n2 : Nat} {c1 c2 c3 : Spec.Config}
    (h1 : StepsNoMark26 n1 c1 c2) (h2 : StepsNoMark26 n2 c2 c3) :
    StepsNoMark26 (n1 + n2) c1 c3 := by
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

theorem ev_bind {N1 N2 : Nat} {c : Spec.Config} {Q P : Spec.Config → Prop}
    (h1 : EvNoMark26 N1 c Q) (h2 : ∀ c1, Q c1 → EvNoMark26 N2 c1 P) :
    EvNoMark26 (N1 + N2) c P := by
  rcases h1 with ⟨c1, n1, hn1, hs1, hq⟩
  rcases h2 c1 hq with ⟨c2, n2, hn2, hs2, hp⟩
  exact ⟨c2, n1 + n2, Nat.add_le_add hn1 hn2, stepsNoMark_trans hs1 hs2, hp⟩

theorem ev_step_noMark {N : Nat} {c c' : Spec.Config} {P : Spec.Config → Prop}
    (hsafe : NoMarkSafeCfg c)
    (hstep : Spec.step M26 c = c')
    (hnext : ∃ q' : Nat, c'.state = some q' ∧ q' < 26)
    (hk : EvNoMark26 N c' P) : EvNoMark26 (N + 1) c P := by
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
      rw [runFrom_succ, hstep]
      exact hnext_tail j (by omega)

theorem eRR {N : Nat} {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    {P : Spec.Config → Prop}
    (hd : noMarkDelta q x = some { write := w, dir := .R, next := some q' })
    (hk : EvNoMark26 N (KR q' (b + 1) (w :: lr) r) P) :
    EvNoMark26 (N + 1) (KR q b lr (x :: r)) P := by
  obtain ⟨hq, hnot11, q0, hnxt, hq0⟩ := noMarkDelta_safe q x _ hd
  injection hnxt with hqq0
  subst hqq0
  refine ev_step_noMark ?_ (step_KR_R (noMarkDelta_sound q x _ hd)) ⟨q', rfl, hq0⟩ hk
  refine ⟨⟨q, rfl, hq⟩, ?_⟩
  rintro ⟨hst, htp⟩
  injection hst with hq11
  dsimp only [KR] at htp
  rw [zipperTape_at_head] at htp
  exact hnot11 ⟨hq11, htp⟩

theorem eRL {N : Nat} {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    {P : Spec.Config → Prop}
    (hd : noMarkDelta q x = some { write := w, dir := .L, next := some q' })
    (hk : EvNoMark26 N (KL q' b lr (w :: r)) P) :
    EvNoMark26 (N + 1) (KR q b lr (x :: r)) P := by
  obtain ⟨hq, hnot11, q0, hnxt, hq0⟩ := noMarkDelta_safe q x _ hd
  injection hnxt with hqq0
  subst hqq0
  refine ev_step_noMark ?_ (step_KR_L (noMarkDelta_sound q x _ hd)) ⟨q', rfl, hq0⟩ hk
  refine ⟨⟨q, rfl, hq⟩, ?_⟩
  rintro ⟨hst, htp⟩
  injection hst with hq11
  dsimp only [KR] at htp
  rw [zipperTape_at_head] at htp
  exact hnot11 ⟨hq11, htp⟩

theorem eLR {N : Nat} {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    {P : Spec.Config → Prop}
    (hd : noMarkDelta q x = some { write := w, dir := .R, next := some q' })
    (hk : EvNoMark26 N (KR q' b (w :: lr) r) P) :
    EvNoMark26 (N + 1) (KL q b (x :: lr) r) P := by
  rw [KL_cons]
  exact eRR hd (by
    have hb : (b - 1) + 1 = b := by omega
    rw [hb]; exact hk)

theorem eLL {N : Nat} {q q' : Nat} {b : Int} {lr r : List Bool} {x w : Bool}
    {P : Spec.Config → Prop}
    (hd : noMarkDelta q x = some { write := w, dir := .L, next := some q' })
    (hk : EvNoMark26 N (KL q' (b - 1) lr (w :: r)) P) :
    EvNoMark26 (N + 1) (KL q b (x :: lr) r) P := by
  rw [KL_cons]
  exact eRL hd hk

/-! ## 5. Generic Bit-Repeat and Pair-Word Scan Lemmas on `EvNoMark26` -/

theorem scan1R {N : Nat} {q : Nat} {x : Bool} {P : Spec.Config → Prop}
    (hd : noMarkDelta q x = some { write := x, dir := .R, next := some q }) :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    EvNoMark26 N (KR q (b + ↑k) (List.replicate k x ++ lr) r) P →
    EvNoMark26 (N + k) (KR q b lr (List.replicate k x ++ r)) P
  | 0, b, lr, r, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    simp only [List.replicate_succ, List.cons_append]
    have h1 := eRR hd (scan1R hd k (b + 1) (x :: lr) r (by
      have hb : (b + 1) + ↑k = b + ↑(k + 1) := by omega
      have hrep : List.replicate k x ++ (x :: lr) = List.replicate (k + 1) x ++ lr := by
        rw [replicate_snoc, List.append_assoc]; rfl
      rw [hb, hrep]
      exact hk))
    have hN : N + k + 1 = N + (k + 1) := by omega
    rwa [hN] at h1

theorem scan1L {N : Nat} {q : Nat} {x : Bool} {P : Spec.Config → Prop}
    (hd : noMarkDelta q x = some { write := x, dir := .L, next := some q }) :
    (k : Nat) → (b : Int) → (lr r : List Bool) →
    EvNoMark26 N (KL q (b - ↑k) lr (List.replicate k x ++ r)) P →
    EvNoMark26 (N + k) (KL q b (List.replicate k x ++ lr) r) P
  | 0, b, lr, r, hk => by simpa using hk
  | k + 1, b, lr, r, hk => by
    simp only [List.replicate_succ, List.cons_append]
    have h1 := eLL hd (scan1L hd k (b - 1) lr (x :: r) (by
      have hb : (b - 1) - ↑k = b - ↑(k + 1) := by omega
      have hrep : List.replicate k x ++ (x :: r) = List.replicate (k + 1) x ++ r := by
        rw [replicate_snoc, List.append_assoc]; rfl
      rw [hb, hrep]
      exact hk))
    have hN : N + k + 1 = N + (k + 1) := by omega
    rwa [hN] at h1

theorem scanR {N : Nat} (qa : Nat) (m : Pr → Nat) (f : Pr → Pr) (Q : Pr → Prop)
    {P : Spec.Config → Prop}
    (hArm : ∀ p, Q p →
      noMarkDelta qa (fb p) = some { write := fb (f p), dir := .R, next := some (m p) } ∧
      noMarkDelta (m p) (sb p) = some { write := sb (f p), dir := .R, next := some qa }) :
    (W : List Pr) → (∀ p ∈ W, Q p) → (b : Int) → (lr r : List Bool) →
    EvNoMark26 N (KR qa (b + 2 * ↑W.length) (rc (W.map f) ++ lr) r) P →
    EvNoMark26 (N + 2 * W.length) (KR qa b lr (cells W ++ r)) P
  | [], _, b, lr, r, hk => by simpa using hk
  | p :: ws, hW, b, lr, r, hk => by
    obtain ⟨hd1, hd2⟩ := hArm p (hW p (.head ws))
    simp only [cells_cons, List.cons_append]
    have hstep :=
      eRR hd1 <|
      eRR hd2 <|
      scanR qa m f Q hArm ws (fun x hx => hW x (.tail p hx))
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

theorem scanL {N : Nat} (qb : Nat) (m : Pr → Nat) (f : Pr → Pr) (Q : Pr → Prop)
    {P : Spec.Config → Prop}
    (hArm : ∀ p, Q p →
      noMarkDelta qb (sb p) = some { write := sb (f p), dir := .L, next := some (m p) } ∧
      noMarkDelta (m p) (fb p) = some { write := fb (f p), dir := .L, next := some qb }) :
    (W : List Pr) → (∀ p ∈ W, Q p) → (b : Int) → (lr r : List Bool) →
    EvNoMark26 N (KL qb (b - 2 * ↑W.length) lr (cells (W.map f) ++ r)) P →
    EvNoMark26 (N + 2 * W.length) (KL qb b (rc W ++ lr) r) P
  | [], _, b, lr, r, hk => by simpa using hk
  | p :: ws, hW, b, lr, r, hk => by
    obtain ⟨hd1, hd2⟩ := hArm p (hW p (.head ws))
    rw [rc_cons, List.append_assoc]
    have hinner :
        EvNoMark26 (N + 2) (KL qb (b - 2 * ↑ws.length) ([sb p, fb p] ++ lr)
          (cells (ws.map f) ++ r)) P := by
      have hs := eLL hd1 (eLL hd2 (by
        have hb : (b - 2 * ↑ws.length - 1) - 1 = b - 2 * ↑(p :: ws).length := by
          simp; omega
        have hc : fb (f p) :: sb (f p) :: (cells (ws.map f) ++ r) =
            cells ((p :: ws).map f) ++ r := rfl
        rw [hb, hc]
        exact hk))
      simpa [Nat.add_assoc] using hs
    have hstep := scanL qb m f Q hArm ws (fun x hx => hW x (.tail p hx))
      b ([sb p, fb p] ++ lr) r hinner
    have hN : N + 2 + 2 * ws.length = N + 2 * (p :: ws).length := by simp; omega
    rwa [hN] at hstep

theorem skipR {N : Nat} (qa : Nat) (m : Pr → Nat) (Q : Pr → Prop)
    {P : Spec.Config → Prop}
    (hArm : ∀ p, Q p →
      noMarkDelta qa (fb p) = some { write := fb p, dir := .R, next := some (m p) } ∧
      noMarkDelta (m p) (sb p) = some { write := sb p, dir := .R, next := some qa })
    (W : List Pr) (hW : ∀ p ∈ W, Q p) (b : Int) (lr r : List Bool)
    (hk : EvNoMark26 N (KR qa (b + 2 * ↑W.length) (rc W ++ lr) r) P) :
    EvNoMark26 (N + 2 * W.length) (KR qa b lr (cells W ++ r)) P := by
  apply scanR qa m id Q hArm W hW b lr r
  simpa using hk

theorem skipL {N : Nat} (qb : Nat) (m : Pr → Nat) (Q : Pr → Prop)
    {P : Spec.Config → Prop}
    (hArm : ∀ p, Q p →
      noMarkDelta qb (sb p) = some { write := sb p, dir := .L, next := some (m p) } ∧
      noMarkDelta (m p) (fb p) = some { write := fb p, dir := .L, next := some qb })
    (W : List Pr) (hW : ∀ p ∈ W, Q p) (b : Int) (lr r : List Bool)
    (hk : EvNoMark26 N (KL qb (b - 2 * ↑W.length) lr (cells W ++ r)) P) :
    EvNoMark26 (N + 2 * W.length) (KL qb b (rc W ++ lr) r) P := by
  apply scanL qb m id Q hArm W hW b lr r
  simpa using hk

/-- `Q15` (`6`) left sweep across `AllXU`: `2` steps per `.pX`, `4` steps per `.pU`. -/
theorem skipL6 {N : Nat} {P : Spec.Config → Prop} :
    (W : List Pr) → AllXU W → (b : Int) → (lr r : List Bool) →
    EvNoMark26 N (KL 6 (b - 2 * ↑W.length) lr (cells W ++ r)) P →
    EvNoMark26 (N + 4 * W.length) (KL 6 b (rc W ++ lr) r) P
  | [], _, b, lr, r, hk => by simpa using hk
  | p :: ws, ⟨hp, hws⟩, b, lr, r, hk => by
    rw [rc_cons, List.append_assoc]
    have hinner :
        EvNoMark26 (N + 4) (KL 6 (b - 2 * ↑ws.length) ([sb p, fb p] ++ lr)
          (cells ws ++ r)) P := by
      rcases hp with rfl | rfl
      · -- p = .pX: 2 steps (`6/0 -> 0L7`, `7/1 -> 1L6`)
        dsimp only [fb, sb]
        have hs := eLL (q := 6) (x := false) rfl <| eLL (q := 7) (x := true) rfl <| (by
          have hb : (b - 2 * ↑ws.length - 1) - 1 = b - 2 * ↑(Pr.pX :: ws).length := by
            simp; omega
          have hc : true :: false :: (cells ws ++ r) = cells (.pX :: ws) ++ r := rfl
          rw [hb, hc]
          exact hk)
        exact ev_mono (by omega) hs
      · -- p = .pU: 4 steps (`6/1 -> 0L23`, `23/1 -> 1R19`, `19/0 -> 1L7`, `7/1 -> 1L6`)
        dsimp only [fb, sb]
        have hs : EvNoMark26 (N + 1 + 1 + 1 + 1)
            (KL 6 (b - 2 * ↑ws.length) ([true, true] ++ lr) (cells ws ++ r)) P :=
          eLL (q := 6)  (x := true)  rfl <|
          eLR (q := 23) (x := true)  rfl <|
          eRL (q := 19) (x := false) rfl <|
          eLL (q := 7)  (x := true)  rfl <| (by
            have hb : ((b - 2 * ↑ws.length - 1) - 1) = b - 2 * ↑(Pr.pU :: ws).length := by
              simp; omega
            have hc : true :: true :: (cells ws ++ r) = cells (.pU :: ws) ++ r := rfl
            rw [hb, hc]
            exact hk)
        exact ev_mono (by omega) hs
    have hstep := skipL6 ws hws b ([sb p, fb p] ++ lr) r hinner
    have hN : N + 4 + 4 * ws.length = N + 4 * (p :: ws).length := by simp; omega
    rwa [hN] at hstep

/-- `Q33` (`15`) and `Q39` (`20`) right sweep from `fb` of `X^m ++ [.pU]`. -/
theorem scanR_15_20 {N : Nat} {P : Spec.Config → Prop} :
    (m : Nat) → (b : Int) → (lr r : List Bool) →
    EvNoMark26 N (KR 20 (b + 2 * ↑m + 2) (rc (List.replicate m .pX ++ [.pU]) ++ lr) r) P →
    EvNoMark26 (N + 2 * m + 2) (KR 15 b lr (cells (List.replicate m .pX ++ [.pU]) ++ r)) P
  | 0, b, lr, r, hk => by
    simp only [List.replicate_zero, List.nil_append, cells_cons, cells_nil, fb, sb] at hk ⊢
    have h := eRR (q := 15) (x := true) rfl <| eRR (q := 20) (x := true) rfl <| (by
      have hb : b + 1 + 1 = b + 2 * ↑(0 : Nat) + 2 := by omega
      have hrc : true :: true :: lr = rc [.pU] ++ lr := rfl
      rw [hb, hrc]
      exact hk)
    exact ev_mono (by omega) h
  | m + 1, b, lr, r, hk => by
    simp only [List.replicate_succ, List.cons_append, cells_cons, fb, sb]
    have h :=
      eRR (q := 15) (x := true)  rfl <|
      eRR (q := 20) (x := false) rfl <|
      scanR_15_20 m ((b + 1) + 1) (false :: true :: lr) r (by
        have hb : (b + 1 + 1) + 2 * ↑m + 2 = b + 2 * ↑(m + 1) + 2 := by omega
        have hrc : rc (List.replicate m .pX ++ [.pU]) ++ (false :: true :: lr) =
            rc (List.replicate (m + 1) .pX ++ [.pU]) ++ lr := by
          rw [List.replicate_succ, List.cons_append, rc_cons, List.append_assoc]
          rfl
        rw [hb, hrc]
        exact hk)
    exact ev_mono (by omega) h

theorem skipR_20_pX_pU {N : Nat} {P : Spec.Config → Prop} :
    (m : Nat) → (b : Int) → (lr r : List Bool) →
    EvNoMark26 N (KR 20 (b + 2 * ↑m + 2) (rc (List.replicate m .pX ++ [.pU]) ++ lr) r) P →
    EvNoMark26 (N + 2 * m + 2) (KR 20 b lr (cells (List.replicate m .pX ++ [.pU]) ++ r)) P
  | 0, b, lr, r, hk => by
    simp only [List.replicate_zero, List.nil_append, cells_cons, cells_nil, fb, sb] at hk ⊢
    have h := eRR (q := 20) (x := true) rfl <| eRR (q := 20) (x := true) rfl <| (by
      have hb : b + 1 + 1 = b + 2 * ↑(0 : Nat) + 2 := by omega
      have hrc : true :: true :: lr = rc [.pU] ++ lr := rfl
      rw [hb, hrc]
      exact hk)
    exact ev_mono (by omega) h
  | m + 1, b, lr, r, hk => by
    simp only [List.replicate_succ, List.cons_append, cells_cons, fb, sb]
    have h :=
      eRR (q := 20) (x := true)  rfl <|
      eRR (q := 20) (x := false) rfl <|
      scanR_15_20 m ((b + 1) + 1) (false :: true :: lr) r (by
        have hb : (b + 1 + 1) + 2 * ↑m + 2 = b + 2 * ↑(m + 1) + 2 := by omega
        have hrc : rc (List.replicate m .pX ++ [.pU]) ++ (false :: true :: lr) =
            rc (List.replicate (m + 1) .pX ++ [.pU]) ++ lr := by
          rw [List.replicate_succ, List.cons_append, rc_cons, List.append_assoc]
          rfl
        rw [hb, hrc]
        exact hk)
    exact ev_mono (by omega) h

/-! ## 6. Cold Blank Bootstrap (`m26_cold_boot`) & Ones Lower Bound (`m26_ones_lower_bound`) -/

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
    match delta M26 z.q x with
    | some { write := w, dir := .R, next := some q' } => some ⟨true, q', z.b + 1, w :: z.lr, rt⟩
    | some { write := w, dir := .L, next := some q' } => some ⟨false, q', z.b, z.lr, w :: rt⟩
    | _ => none
  else
    let x := z.lr.headD false
    let lt := z.lr.tail
    match delta M26 z.q x with
    | some { write := w, dir := .R, next := some q' } => some ⟨true, q', z.b, w :: lt, z.r⟩
    | some { write := w, dir := .L, next := some q' } => some ⟨false, q', z.b - 1, lt, w :: z.r⟩
    | _ => none

private theorem stepZipOpt_sound (z z' : ZipCfg) (h : stepZipOpt z = some z') :
    Spec.step M26 z.toCfg = z'.toCfg := by
  rcases z with ⟨isR, q, b, lr, r⟩
  cases isR
  · dsimp only [stepZipOpt, ZipCfg.toCfg] at h ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    cases lr with
    | nil =>
      dsimp only [List.headD, List.tail] at h
      cases hd : delta M26 q false with
      | none => simp [hd] at h
      | some tr =>
        rcases tr with ⟨w, dir, nxt⟩
        cases dir <;> cases nxt <;> simp [hd] at h
        · subst h
          rw [← KL_padL q b [] r]
          exact step_KL_L hd
        · subst h
          rw [← KL_padL q b [] r]
          exact step_KL_R hd
    | cons x lt =>
      dsimp only [List.headD, List.tail] at h
      cases hd : delta M26 q x with
      | none => simp [hd] at h
      | some tr =>
        rcases tr with ⟨w, dir, nxt⟩
        cases dir <;> cases nxt <;> simp [hd] at h
        · subst h; exact step_KL_L hd
        · subst h; exact step_KL_R hd
  · dsimp only [stepZipOpt, ZipCfg.toCfg] at h ⊢
    simp only [↓reduceIte] at h ⊢
    cases r with
    | nil =>
      dsimp only [List.headD, List.tail] at h
      cases hd : delta M26 q false with
      | none => simp [hd] at h
      | some tr =>
        rcases tr with ⟨w, dir, nxt⟩
        cases dir <;> cases nxt <;> simp [hd] at h
        · subst h
          rw [← KR_padR q b lr []]
          exact step_KR_L hd
        · subst h
          rw [← KR_padR q b lr []]
          exact step_KR_R hd
    | cons x rt =>
      dsimp only [List.headD, List.tail] at h
      cases hd : delta M26 q x with
      | none => simp [hd] at h
      | some tr =>
        rcases tr with ⟨w, dir, nxt⟩
        cases dir <;> cases nxt <;> simp [hd] at h
        · subst h; exact step_KR_L hd
        · subst h; exact step_KR_R hd

private def runZipOpt : Nat → ZipCfg → Option ZipCfg
  | 0, z => some z
  | n + 1, z =>
    match stepZipOpt z with
    | some z1 => runZipOpt n z1
    | none    => none

private theorem runZipOpt_sound : (n : Nat) → (z z' : ZipCfg) →
    runZipOpt n z = some z' → runFrom M26 n z.toCfg = z'.toCfg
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

private def zip0  : ZipCfg := ⟨true, 19, 0, [], []⟩
private def zip40 : ZipCfg := ⟨false, 19, 1, [false, false, false], [false, true, true, true, true]⟩

/-- From the completely blank initial tape, `M26` reaches settled `D26 [0] 0` at `t = 40`. -/
theorem m26_cold_boot : Spec.run M26 40 = D26 [0] 0 := by
  rw [run_eq_runFrom M26 40, initConfig_eq_KR]
  change runFrom M26 40 zip0.toCfg = D26 [0] 0
  rw [runZipOpt_sound 40 zip0 zip40 (by decide)]
  dsimp only [zip40, ZipCfg.toCfg]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [KL_cons]
  have hb : (1 : Int) - 1 = 0 := by omega
  rw [hb]
  change KR 19 0 ([false] ++ [false]) [false, false, true, true, true, true] = D26 [0] 0
  rw [KR_padL]
  change KR 19 0 ([] ++ [false]) [false, false, true, true, true, true] = D26 [0] 0
  rw [KR_padL]
  unfold D26
  rw [DSeq26_eq_KR]
  rfl

theorem encSeq26_allZero (ζ : Nat) :
    encSeq26 ([0, 0] ++ List.replicate ζ 0) = List.replicate (2 * ζ + 2) true := by
  unfold encSeq26
  have hrev : ([0, 0] ++ List.replicate ζ 0).reverse = List.replicate (ζ + 1) 0 ++ [0] := by
    rw [List.reverse_append, List.reverse_replicate]
    change List.replicate ζ 0 ++ [0, 0] = List.replicate (ζ + 1) 0 ++ [0]
    rw [replicate_snoc ζ 0, List.append_assoc]
    rfl
  rw [hrev, pw_replicate_zero_append (ζ + 1) (T := [0]) (by simp), pw_singleton]
  simp only [List.replicate_zero, List.append_nil, cells_replicate_pU]
  have hlen : 2 * (ζ + 1) = 2 * ζ + 2 := by omega
  rw [hlen]

/-- Physical written-ones lower bound for `M26`: `D26 (0^ζ) h` (`1 ≤ ζ`) at time `t`
    implies `2 * ζ + 2 ≤ t`. -/
theorem m26_ones_lower_bound (t ζ : Nat) (h : Int) (hζ : 1 ≤ ζ)
    (hRun : Spec.run M26 t = D26 (List.replicate ζ 0) h) :
    2 * ζ + 2 ≤ t := by
  let L := intRange (h + 2) (2 * ζ + 2)
  have hle : (L.filter (Spec.run M26 t).tape).length ≤ t :=
    filter_run_tape_le M26 (intRange_nodup (h + 2) (2 * ζ + 2)) t
  rw [hRun] at hle
  have hall : ∀ p ∈ L, (D26 (List.replicate ζ 0) h).tape p = true := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_intRange hp
    unfold D26 DSeq26
    dsimp only
    have hnot : ¬ (p ≤ h + 1) := by omega
    rw [if_neg hnot, encSeq26_allZero ζ]
    have hrew : List.replicate (2 * ζ + 2) true = List.replicate (2 * ζ + 2) true ++ [] := by simp
    rw [hrew]
    apply getD_replicate_true_append
    omega
  rw [filter_all_true hall, intRange_length] at hle
  exact hle

attribute [irreducible] zipperTape

end BeeperPA.Machine26Stair

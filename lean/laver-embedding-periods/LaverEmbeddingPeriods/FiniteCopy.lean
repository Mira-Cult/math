import Init

/-!
A purely finite counting lemma adapted from R. Dougherty, arXiv:math/9205202,
Lemmas 2–6 and Corollary 8. Here all indices of strings must stay strictly
below a sink n, including the last image on each copied interval.

This module proves an implication from explicit finite action laws. It does
not assume any conclusion about growth, a rank embedding, or PA.
-/
set_option autoImplicit false

namespace LaverCopy

def Path (R : Nat → Nat → Prop) : Nat → Nat → Nat → Prop
  | 0, u, v => u = v
  | t+1, u, v => ∃ w, Path R t u w ∧ R w v

namespace Path
variable {R S : Nat → Nat → Prop} {u v w t m : Nat}

theorem singleton (h : R u v) : Path R 1 u v := ⟨u, rfl, h⟩

theorem first (h : Path R (t+1) u v) : ∃ z, R u z := by
  induction t generalizing v with
  | zero =>
    obtain ⟨z, h₀, h₁⟩ := h
    change u = z at h₀
    exact ⟨v,h₀.symm ▸ h₁⟩
  | succ t ih =>
    obtain ⟨_, p, _⟩ := h
    exact ih p

theorem append (p : Path R t u v) (q : Path R m v w) : Path R (t+m) u w := by
  induction m generalizing w with
  | zero => change v = w at q; exact q ▸ p
  | succ m ih =>
    obtain ⟨y, prior, last⟩ := q
    exact ⟨y, ih prior, last⟩

theorem image (p : Path R t u v) (T : Nat → Nat)
    (up : ∀ i j, R i j → i < j)
    (send : ∀ i j, R i j → j ≤ v → S (T i) (T j)) :
    Path S t (T u) (T v) := by
  induction t generalizing v with
  | zero => change u = v at p; exact congrArg T p
  | succ t ih =>
    obtain ⟨y, prior, last⟩ := p
    exact ⟨T y, ih prior (fun i j e hj => send i j e (Nat.le_trans hj (Nat.le_of_lt (up y v last)))),
      send y v last (Nat.le_refl v)⟩
end Path

def D : Nat → Nat → Nat
  | 0 => Nat.rec (motive := fun _ => Nat) 0 (fun _ w => w + 2^w)
  | i+1 => Nat.rec (motive := fun _ => Nat) 0 (fun _ w => w + D i (2^w))

def G : Nat → Nat → Nat
  | 0, t => 2^(2^D 0 t)
  | i+1, t => G i (2^D (i+1) t)

def g : Nat → Nat
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | i+3 => G i 1

section
variable {X : Type} {n : Nat} {c : X → Nat} {T : X → Nat → Nat} {mul : X → X → X}

def One (n : Nat) (c : X → Nat) (T : X → Nat → Nat) (a u v : Nat) :=
  a < u ∧ u < v ∧ v < n ∧ ∃ x, c x = a ∧ T x a = u ∧ T x u = v

def Two (n : Nat) (c : X → Nat) (T : X → Nat → Nat) (a b u v : Nat) :=
  a < b ∧ b < u ∧ u < v ∧ v < n ∧ ∃ x, c x = a ∧ T x a = b ∧ T x b = u ∧ T x u = v

theorem truncate {a b u v : Nat} (p : Two n c T a b u v) : One n c T a b u := by
  obtain ⟨ab, bu, uv, vn, x, h, k, l, _⟩ := p
  exact ⟨ab, bu, Nat.lt_trans uv vn, x, h, k, l⟩

/-- All laws apply to the tied cutoff. No injectivity is assumed on a clipped tail. -/
def Laws (n : Nat) (c : X → Nat) (T : X → Nat → Nat) (mul : X → X → X) : Prop :=
  (∀ x, c x ≤ n) ∧
  (∀ x h, h ≤ n → h ≤ T x h) ∧
  (∀ x h, h < c x → T x h = h) ∧
  (∀ x h, c x ≤ h → h < n → h < T x h) ∧
  (∀ x i j, i < j → j < n → T x j < n → T x i < T x j) ∧
  (∀ x y, c (mul x y) = T x (c y)) ∧
  (∀ x y h, h ≤ n → T (mul x y) (T x h) = T x (T y h))

namespace Laws
variable (H : Laws n c T mul)
include H

theorem strict (x : X) {i j : Nat} (ij : i < j) (jn : j < n) (tj : T x j < n) :
    T x i < T x j := H.2.2.2.2.1 x i j ij jn tj

theorem live (x : X) {i j : Nat} (ij : i ≤ j) (jn : j < n) (tj : T x j < n) :
    T x i < n := by
  rcases Nat.eq_or_lt_of_le ij with rfl|lt
  · exact tj
  exact Nat.lt_trans (H.strict x lt jn tj) tj

theorem fixed (x : X) {i : Nat} (hi : i < c x) : T x i = i :=
  H.2.2.1 x i hi

theorem transfer (x y : X) {i j : Nat} (hi : i < n) (u : T y i = j) :
    T (mul x y) (T x i) = T x j :=
  (H.2.2.2.2.2.2 x y i (Nat.le_of_lt hi)).trans (congrArg (T x) u)

theorem gap (x : X) {a b : Nat} (ab : a ≤ b) (bn : b < n) (tb : T x b < n) :
    b + T x a ≤ a + T x b := by
  induction b with
  | zero => have az : a = 0 := Nat.eq_zero_of_le_zero ab; subst a; exact Nat.le_refl _
  | succ b ih =>
    by_cases eq : a = b+1
    · rw [eq]; exact Nat.le_refl _
    have lt : T x b < T x (b+1) := H.strict x (Nat.lt_succ_self b) bn tb
    have w := ih (by omega) (by omega) (by omega)
    omega

theorem sendOne (x : X) {a u v : Nat} (p : One n c T a u v) (tv : T x v < n) :
    One n c T (T x a) (T x u) (T x v) := by
  obtain ⟨au, uv, vn, y, ya, yu, yv⟩ := p
  have tu := H.strict x uv vn tv
  exact ⟨H.strict x au (by omega) (by omega), tu, tv, mul x y,
    (H.2.2.2.2.2.1 x y).trans (congrArg (T x) ya),
    H.transfer x y (by omega) yu, H.transfer x y (by omega) yv⟩

theorem sendTwo (x : X) {a b u v : Nat} (p : Two n c T a b u v) (tv : T x v < n) :
    Two n c T (T x a) (T x b) (T x u) (T x v) := by
  obtain ⟨ab, bu, uv, vn, y, ya, yb, yu, yv⟩ := p
  have tu := H.strict x uv vn tv
  have tb := H.strict x bu (by omega) (by omega)
  exact ⟨H.strict x ab (by omega) (by omega), tb, tu, tv, mul x y,
    (H.2.2.2.2.2.1 x y).trans (congrArg (T x) ya),
    H.transfer x y (by omega) yb, H.transfer x y (by omega) yu,
    H.transfer x y (by omega) yv⟩

theorem double {a u v m : Nat} (au : a < u) (p : Path (One n c T a) m u v) :
    a + 2^m ≤ v := by
  induction m generalizing v with
  | zero =>
    change u = v at p
    exact p ▸ au
  | succ m ih =>
    obtain ⟨w,prior,aw,_,vn,x,_,xa,xw⟩ := p
    have gap := H.gap x (Nat.le_of_lt aw) (b := w) (by omega) (by rw [xw]; exact vn)
    rw [xa,xw] at gap
    have before := ih prior
    rw [Nat.pow_succ]
    omega

theorem expand {R : Nat → Nat → Prop} {b u v t : Nat}
    (rise : ∀ i j, R i j → i < j)
    (stable : ∀ x, c x = b → ∀ i j, R i j → T x j < n → R (T x i) (T x j))
    (opener : R b u) (p : Path (One n c T b) t u v) : Path R (2^t) b v := by
  induction t generalizing v with
  | zero =>
    change u = v at p
    exact p ▸ Path.singleton opener
  | succ t ih =>
    obtain ⟨w,prior,_,wv,vn,x,xc,xb,xw⟩ := p
    have q := ih prior
    have z := Path.image (S := R) q (T x) rise
      (fun i j e le => stable x xc i j e (H.live x le (Nat.lt_trans wv vn) (by rw [xw]; exact vn)))
    rw [xb,xw] at z
    rw [Nat.pow_succ, Nat.mul_two]
    exact q.append z

theorem expandOne {a b u v t : Nat}
    (opener : One n c T a b u) (p : Path (One n c T b) t u v) :
    Path (One n c T a) (2^t) b v := by
  refine H.expand (fun _ _ e => e.2.1) ?_ opener p
  intro x xc i j e tj
  have sent := H.sendOne x e tj
  rw [H.fixed x (show a < c x from xc.symm ▸ opener.1)] at sent
  exact sent

theorem expandTwo {a b z u v t : Nat}
    (opener : Two n c T a b z u) (p : Path (One n c T z) t u v) :
    Path (Two n c T a b) (2^t) z v := by
  refine H.expand (fun _ _ e => e.2.2.1) ?_ opener p
  intro x xc i j e tj
  have sent := H.sendTwo x e tj
  have hb : b < c x := xc.symm ▸ opener.2.1
  rw [H.fixed x (Nat.lt_trans opener.1 hb), H.fixed x hb] at sent
  exact sent

theorem attach {a b u w v t m : Nat} (prior : Path (One n c T b) t u w)
    (last : Two n c T a b w v) (fresh : Path (One n c T a) m b w) :
    Path (One n c T b) (t+m) u v := by
  obtain ⟨_,_,wv,vn,x,_,xa,xb,xw⟩ := last
  have z := Path.image (S := One n c T (T x a)) fresh (T x) (fun _ _ e => e.2.1)
    (fun _ _ e le => H.sendOne x e (H.live x le (Nat.lt_trans wv vn) (by rw [xw]; exact vn)))
  rw [xa,xb,xw] at z
  exact prior.append z

theorem nest (a : Nat → Nat) (i : Nat)
    (bg : ∀ k, k < i → Two n c T (a k) (a (k+1)) (a (k+2)) (a (k+3)))
    {m v : Nat} (p : Path (Two n c T (a i) (a (i+1))) m (a (i+2)) v) :
    Path (One n c T (a (i+1))) (D i m) (a (i+2)) v := by
  induction i generalizing m v with
  | zero =>
    induction m generalizing v with
    | zero => exact p
    | succ m inner =>
      obtain ⟨_,head⟩ := Path.first p
      obtain ⟨_,prior,last⟩ := p
      have q := inner prior
      exact H.attach q last (H.expandOne (truncate head) q)
  | succ i ih =>
    induction m generalizing v with
    | zero => exact p
    | succ m inner =>
      obtain ⟨_,prior,last⟩ := p
      have q := inner prior
      have stretched := H.expandTwo (bg i (Nat.lt_succ_self i)) q
      have fresh := ih (fun k hk => bg k (Nat.lt_succ_of_lt hk)) stretched
      exact H.attach q last fresh

theorem readout (a : Nat → Nat) (i : Nat) (first : a 0 < a 1) (second : a 1 < a 2)
    (bg : ∀ k, k < i → Two n c T (a k) (a (k+1)) (a (k+2)) (a (k+3)))
    {m v : Nat} (p : Path (Two n c T (a i) (a (i+1))) m (a (i+2)) v) : G i m ≤ v := by
  induction i generalizing m v with
  | zero =>
    cases m with
    | zero =>
      change a 2 = v at p
      change 2 ≤ v
      omega
    | succ m =>
      obtain ⟨_,head⟩ := Path.first p
      have q := H.nest a 0 bg p
      have lower := H.double first (H.expandOne (truncate head) q)
      exact Nat.le_trans (Nat.le_add_left _ _) lower
  | succ i ih =>
    have q := H.nest a (i+1) bg p
    have stretched := H.expandTwo (bg i (Nat.lt_succ_self i)) q
    exact ih (fun k hk => bg k (Nat.lt_succ_of_lt hk)) stretched

omit H in
def right (mul : X → X → X) (j : X) : Nat → X
  | 0 => j
  | i+1 => mul j (right mul j i)

omit H in
def orbit (mul : X → X → X) (c : X → Nat) (j : X) (i : Nat) :=
  c (right mul j i)

theorem step (j : X) (k : Nat) :
    T j (orbit mul c j k) = orbit mul c j (k+1) :=
  (H.2.2.2.2.2.1 j (right mul j k)).symm

theorem shift (j : X) (i k : Nat) (le : i ≤ k) :
    T (right mul j i) (orbit mul c j k) = orbit mul c j (k+1) := by
  induction i generalizing k with
  | zero => exact H.step j k
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      have hf := H.2.2.2.2.2.2 j (right mul j i) (orbit mul c j k) (H.1 (right mul j k))
      rw [H.step, ih k (Nat.le_of_succ_le_succ le), H.step] at hf
      exact hf

theorem earlier (j : X) {i k : Nat} (ik : i ≤ k) :
    orbit mul c j i ≤ orbit mul c j k := by
  induction k with
  | zero => have eq : i = 0 := Nat.eq_zero_of_le_zero ik; subst i; exact Nat.le_refl _
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le ik with eq|lt
    · exact eq ▸ Nat.le_refl _
    have h := H.2.1 j (orbit mul c j k) (H.1 (right mul j k))
    rw [H.step] at h
    exact Nat.le_trans (ih (Nat.le_of_lt_succ lt)) h

theorem advance (j : X) {i l : Nat} (liveEnd : orbit mul c j l < n) (hi : i ≤ l) :
    orbit mul c j i < orbit mul c j (i+1) := by
  have more := H.2.2.2.1 j (orbit mul c j i) (H.earlier j (Nat.zero_le i))
    (Nat.lt_of_le_of_lt (H.earlier j hi) liveEnd)
  rw [H.step] at more
  exact more

theorem packet (j : X) {i l : Nat} (liveEnd : orbit mul c j l < n) (hi : i+3 ≤ l) :
    Two n c T (orbit mul c j i) (orbit mul c j (i+1))
      (orbit mul c j (i+2)) (orbit mul c j (i+3)) :=
  ⟨H.advance j liveEnd (by omega), H.advance j liveEnd (by omega),
    H.advance j liveEnd (by omega), Nat.lt_of_le_of_lt (H.earlier j hi) liveEnd,
    right mul j i, rfl, H.shift j i i (Nat.le_refl _),
    H.shift j i (i+1) (by omega), H.shift j i (i+2) (by omega)⟩

/-- The cutoff-adapted finite counting lemma. -/
theorem amplifier (j : X) (l : Nat) (liveEnd : orbit mul c j l < n) :
    g l ≤ orbit mul c j l := by
  match l with
  | 0 => exact Nat.zero_le _
  | 1 =>
    have a := H.advance j liveEnd (Nat.zero_le _)
    exact Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) a
  | 2 =>
    have a := H.advance j liveEnd (Nat.zero_le _)
    have b := H.advance j liveEnd (show 1 ≤ 2 by decide)
    exact Nat.le_trans (Nat.succ_le_succ (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le _)) a)) b
  | i+3 =>
    exact H.readout (orbit mul c j) i (H.advance j liveEnd (Nat.zero_le _))
      (H.advance j liveEnd (show 1 ≤ i+3 by omega))
      (fun k hk => H.packet j liveEnd (by omega))
      (Path.singleton (H.packet j liveEnd (Nat.le_refl _)))

theorem arbitrary (j : X) (l e : Nat)
    (cut : ∀ h, h ≤ n → (T j h < n ↔ h < e))
    (ok : orbit mul c j (l+1) < n) : g l < e := by
  have liveBefore := Nat.lt_of_le_of_lt (H.earlier j (Nat.le_succ l)) ok
  have ok' := (cut _ (Nat.le_of_lt liveBefore)).mp ((H.step j l).symm ▸ ok)
  exact Nat.lt_of_le_of_lt (H.amplifier j l liveBefore) ok'

theorem firstClip (j : X) (l e : Nat)
    (cut : ∀ h, h ≤ n → (T j h < n ↔ h < e))
    (ok : orbit mul c j l < n)
    (before : ∀ h, h < orbit mul c j l → T j h < n) : g l ≤ e := by
  apply Nat.le_trans (H.amplifier j l ok)
  by_cases le : orbit mul c j l ≤ e
  · exact le
  have lt := Nat.lt_of_not_ge le
  exact False.elim ((Nat.lt_irrefl e)
    ((cut e (Nat.le_of_lt (Nat.lt_trans lt ok))).mp (before e lt)))

end Laws
open Laws

/-- Row action at valuation h uses a chosen representative of valuation h. -/
def act (c : X → Nat) (mul : X → X → X) (rep : Nat → X) (x : X) (h : Nat) :=
  c (mul x (rep h))

section Ranks
variable {e : X → Nat → Nat} {rep : Nat → X}
variable (hc : ∀ x, c x ≤ n) (hr : ∀ h, h ≤ n → c (rep h) = h)
  (test : ∀ x y r, r ≤ n → (r ≤ c (mul x y) ↔ e x r ≤ c y))
  (bound : ∀ x r, r ≤ n → e x r ≤ r)
  (grow : ∀ x r, r < n → e x (r+1) ≤ e x r + 1)
  (full : ∀ x r, r < n → (e x (r+1) = r+1 ↔ r < c x))
  (ld : ∀ x y z, mul (mul x y) (mul x z) = mul x (mul y z))

include hr test in
theorem evalOrder (x : X) (h r : Nat) (live : h ≤ n) (rr : r ≤ n) :
    r ≤ act c mul rep x h ↔ e x r ≤ h := by
  unfold act
  rw [test x (rep h) r rr, hr h live]

include hc hr test in
theorem evalRow (x y : X) : c (mul x y) = act c mul rep x (c y) := by
  apply Nat.le_antisymm
  · exact (evalOrder hr test x (c y) _ (hc y) (hc (mul x y))).mpr
      ((test x y _ (hc (mul x y))).mp (Nat.le_refl _))
  · exact (test x y _ (hc (mul x (rep (c y))))).mpr
      ((evalOrder hr test x (c y) _ (hc y) (hc (mul x (rep (c y))))).mp (Nat.le_refl _))

include hr test in
theorem periodCut (x : X) (h : Nat) (live : h ≤ n) :
    act c mul rep x h < n ↔ h < e x n := by
  have r := evalOrder hr test x h n live (Nat.le_refl n)
  exact Nat.not_le.symm.trans ((not_congr r).trans Nat.not_le)

include hc hr test bound grow full ld in
theorem rankAction : Laws n c (act c mul rep) mul := by
  have atLeast : ∀ x h, h ≤ n → h ≤ act c mul rep x h :=
    fun x h hn => (evalOrder hr test x h h hn hn).mpr (bound x h hn)
  refine ⟨hc, atLeast, ?_, ?_, ?_, evalRow hc hr test, ?_⟩
  · intro x h lt
    have hn := Nat.lt_of_lt_of_le lt (hc x)
    have lo := atLeast x h (Nat.le_of_lt hn)
    have rr := evalOrder hr test x h (h+1) (Nat.le_of_lt hn) hn
    rw [(full x h hn).mpr lt] at rr
    have bad : ¬ h+1 ≤ act c mul rep x h := fun z => Nat.not_le_of_gt (Nat.lt_succ_self h) (rr.mp z)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp bad)) lo
  · intro x h ge hn
    have ne := (not_congr (full x h hn)).mpr (Nat.not_lt.mpr ge)
    have hi := bound x (h+1) hn
    exact (evalOrder hr test x h (h+1) (Nat.le_of_lt hn) hn).mpr
      (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hi ne))
  · intro x i j ij jn tn
    let a := act c mul rep x i
    have ia := Nat.le_of_lt (Nat.lt_trans ij jn)
    have an : a ≤ n := hc (mul x (rep i))
    have ai := (evalOrder hr test x i a ia an).mp (Nat.le_refl _)
    have tj : a ≤ act c mul rep x j :=
      (evalOrder hr test x j a (Nat.le_of_lt jn) an).mpr (Nat.le_trans ai (Nat.le_of_lt ij))
    have proper : a < n := Nat.lt_of_le_of_lt tj tn
    have jump := grow x a proper
    exact (evalOrder hr test x j (a+1) (Nat.le_of_lt jn) proper).mpr
      (Nat.le_trans jump (Nat.le_trans (Nat.succ_le_succ ai) ij))
  · intro x y h _
    have a := evalRow hc hr test (mul x y) (mul x (rep h))
    have b := evalRow hc hr test x (mul y (rep h))
    rw [ld] at a
    exact a.symm.trans b

end Ranks

section Trace
variable {e : X → Nat → Nat} {rep : Nat → X}

theorem twoStrict {i j : Nat} (lt : i < j) : 2^i < 2^j := by
  have mid : 2^i < 2^(i+1) := by
    rw [Nat.pow_succ,Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos i)
  exact Nat.lt_of_lt_of_le mid (Nat.pow_le_pow_right (by decide) lt)

theorem separators (H : Laws n c (act c mul rep) mul)
    (hr : ∀ h, h ≤ n → c (rep h) = h)
    (test : ∀ x y r, r ≤ n → (r ≤ c (mul x y) ↔ e x r ≤ c y))
    (row : X → Nat)
    (allRows : ∀ q, 0 < q → q ≤ 2^n → ∃ x, row x = q)
    (valuation : ∀ x h, h ≤ n → 2^h ∣ row x → h ≤ c x)
    (size : ∀ x, row x < 2^n → 2^(e x n) + row x ≤ 2^n)
    (h : Nat) (hn : h < n) : ∃ z, e z n = h := by
  have small := twoStrict hn
  obtain ⟨z,rz⟩ := allRows _ (Nat.sub_pos_of_lt small) (Nat.sub_le _ _)
  have div : 2^h ∣ row z := by
    rw [rz]
    exact Nat.dvd_sub (Nat.pow_dvd_pow 2 (Nat.le_of_lt hn)) (Nat.dvd_refl _)
  have hz := valuation z h (Nat.le_of_lt hn) div
  have sz := size z (by rw [rz]; exact Nat.sub_lt (Nat.two_pow_pos n) (Nat.two_pow_pos h))
  have total : 2^h + row z = 2^n := by rw [rz]; exact Nat.add_sub_of_le (Nat.le_of_lt small)
  have up : e z n ≤ h := Nat.le_of_not_gt (fun lt =>
    Nat.not_lt_of_ge (Nat.le_of_add_le_add_right (Nat.le_trans sz (Nat.le_of_eq total.symm)))
      (twoStrict lt))
  refine ⟨z, Nat.le_antisymm up ?_⟩
  by_cases he : h ≤ e z n
  · exact he
  have lt := Nat.lt_of_not_ge he
  have fixe := H.fixed z (Nat.lt_of_lt_of_le lt hz)
  have ln := Nat.lt_trans lt hn
  have err := (periodCut hr test z (e z n) (Nat.le_of_lt ln)).mp (by rw [fixe]; exact ln)
  exact False.elim ((Nat.lt_irrefl _) err)

universe v

/-- Uniform comparison for all proper right inputs and common left realizations.
Only the actual product reading below/at the clipping threshold is used. -/
theorem traceIndex {Y : Type v} (rel : Y → Y → Prop)
    (trans : ∀ a b d, rel a b → rel b d → rel a d)
    (C : X → Y) (F : X → Y → Y) (top : Y)
    (order : ∀ x y z, c y < n → c z < n →
      (rel (F x (C y)) (F x (C z)) ↔ rel (C y) (C z)))
    (clipped : ∀ x y, c y < n → (n ≤ c (mul x y) ↔ rel top (F x (C y))))
    (hr : ∀ h, h ≤ n → c (rep h) = h)
    (test : ∀ x y r, r ≤ n → (r ≤ c (mul x y) ↔ e x r ≤ c y))
    (available : ∀ h, h < n → ∃ z, e z n = h)
    (j r : X) (liveEnd : c r < n) (last : F j (C r) = top)
    (topRefl : rel top top) : e j n = c r := by
  have final := (clipped j r liveEnd).mpr (by rw [last]; exact topRefl)
  have upper := (test j r n (Nat.le_refl _)).mp final
  refine Nat.le_antisymm upper ?_
  by_cases ge : c r ≤ e j n
  · exact ge
  have lt := Nat.lt_of_not_ge ge
  obtain ⟨z, ez⟩ := available _ liveEnd
  let y := rep (e j n)
  have cy : c y = e j n := hr _ (by omega)
  have yn : c y < n := by omega
  have jClips := (test j y n (Nat.le_refl _)).mpr (Nat.le_of_eq cy.symm)
  have jr : rel (F j (C r)) (F j (C y)) := by
    rw [last]
    exact (clipped j y yn).mp jClips
  have zr : rel top (F z (C r)) :=
    (clipped z r liveEnd).mp ((test z r n (Nat.le_refl _)).mpr (Nat.le_of_eq ez))
  have zy := trans _ _ _ zr ((order z r y liveEnd yn).mpr ((order j r y liveEnd yn).mp jr))
  have bad := (test z y n (Nat.le_refl _)).mp ((clipped z y yn).mpr zy)
  omega

end Trace

universe u

/-- Composed row-rank theorem. All input facts about the concrete table and
the external realization are shown explicitly. The target Y need not be in
the universe of the finite row labels. -/
theorem rankedAmplifier {e : X → Nat → Nat} {rep : Nat → X}
    (hc : ∀ x, c x ≤ n)
    (hr : ∀ h, h ≤ n → c (rep h) = h)
    (test : ∀ x y r, r ≤ n → (r ≤ c (mul x y) ↔ e x r ≤ c y))
    (bound : ∀ x r, r ≤ n → e x r ≤ r)
    (grow : ∀ x r, r < n → e x (r+1) ≤ e x r + 1)
    (full : ∀ x r, r < n → (e x (r+1) = r+1 ↔ r < c x))
    (ld : ∀ x y z, mul (mul x y) (mul x z) = mul x (mul y z))
    (row : X → Nat)
    (allRows : ∀ q, 0 < q → q ≤ 2^n → ∃ x, row x = q)
    (valuation : ∀ x h, h ≤ n → 2^h ∣ row x → h ≤ c x)
    (size : ∀ x, row x < 2^n → 2^(e x n) + row x ≤ 2^n)
    {Y : Type u} (rel : Y → Y → Prop)
    (trans : ∀ a b d, rel a b → rel b d → rel a d)
    (C : X → Y) (F : X → Y → Y) (top : Y)
    (order : ∀ x y z, c y < n → c z < n →
      (rel (F x (C y)) (F x (C z)) ↔ rel (C y) (C z)))
    (clipped : ∀ x y, c y < n → (n ≤ c (mul x y) ↔ rel top (F x (C y))))
    (topRefl : rel top top) (j : X) (l : Nat)
    (liveEnd : c (right mul j l) < n)
    (last : F j (C (right mul j l)) = top) :
    g l ≤ e j n := by
  have H := rankAction hc hr test bound grow full ld
  have seps := separators H hr test row allRows valuation size
  have index := traceIndex rel trans C F top order clipped hr test seps j _ liveEnd last topRefl
  rw [index]
  exact H.amplifier j l liveEnd
end

theorem baseG : g 0 = 0 ∧ g 1 = 1 ∧ g 2 = 2 ∧ g 3 = 4 ∧ g 4 = 256 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem D0_lower (t : Nat) : t ≤ D 0 t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    change t + 1 ≤ D 0 t + 2^(D 0 t)
    exact Nat.add_le_add ih Nat.one_le_two_pow

theorem G0Large (t : Nat) (five : 5 ≤ t) : 1000000 < G 0 t := by
  have a : 5 ≤ D 0 t := Nat.le_trans five (D0_lower t)
  have b : (2:Nat)^(2^5) ≤ 2^(2^D 0 t) :=
    Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) a)
  exact Nat.lt_of_lt_of_le (by decide : 1000000 < (2:Nat)^(2^5)) b

theorem depthFive : 1000000 < g 5 := by
  have step : ∀ i t, G (i+1) t = G i (2^D (i+1) t) := fun _ _ => rfl
  have start : ∀ i, g (i+3) = G i 1 := fun _ => rfl
  have fst : 2^D 2 1 = 2 := rfl
  have snd : 2^D 1 2 = 16 := rfl
  rw [start 2,step, fst, step, snd]
  exact G0Large 16 (by decide)

#check @rankedAmplifier
#check @Laws.arbitrary
#check depthFive
#print axioms rankAction
#print axioms Laws.amplifier
#print axioms Laws.arbitrary
#print axioms traceIndex
#print axioms rankedAmplifier
#print axioms baseG
#print axioms depthFive
end LaverCopy

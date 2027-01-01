import GradedClocks.ClosedOpening.Numerical.Interface

/-!
# A finite period for the external Build digit

Search terms · mixed radix prefix decoding | shift of the unread tail |
two reads for Seal | finite Build selector | empty and mismatched pools

A cutoff returns ground without consuming a digit. A ground tag consumes
one radix-five digit. The divisor records this distinction, so it also
controls the starting point for the second read of a Seal.
-/
set_option autoImplicit false

namespace Aperture.Graded.Port.Numerical

def decoderPeriod (d : Nat) : Nat → Nat
  | 0 => 1
  | h+1 => 5 * (d+1) * (decoderPeriod d h)^2

theorem decoderPeriod_pos (d h : Nat) : 0 < decoderPeriod d h := by
  induction h with
  | zero => exact Nat.zero_lt_one
  | succ h ih =>
    rw [decoderPeriod, Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos d)) (Nat.mul_pos ih ih)

/-- Increasing the input by a multiple of the consumed radix leaves the
decoded form unchanged and increases the unread tail by that multiple's
coefficient. The radix divides a bound independent of the input. -/
theorem get_shift (d h x : Nat) :
    ∃ c, 0 < c ∧ c ∣ decoderPeriod d h ∧ ∀ z,
      Form.get d h (x+c*z) = ((Form.get d h x).1, (Form.get d h x).2 + z) := by
  induction h generalizing x with
  | zero =>
    exact ⟨1, Nat.zero_lt_one, Nat.dvd_refl _, by simp [Form.get]⟩
  | succ h ih =>
    have D : 5 ∣ decoderPeriod d (h+1) :=
      Nat.dvd_trans (Nat.dvd_mul_right 5 (d+1)) (Nat.dvd_mul_right _ _)
    have grow (c : Nat) (dc : c ∣ (decoderPeriod d h)^2) :
        5*c ∣ decoderPeriod d (h+1) :=
      Nat.mul_dvd_mul (Nat.dvd_mul_right _ _) dc
    have limit := Nat.mod_lt x (by decide : 0 < 5)
    have atFive (z : Nat) := Nat.add_mul_div_left x z (by decide : 0 < 5)
    obtain ⟨c,pc,dc,sc⟩ := ih (x/5)
    have one : 5*c ∣ decoderPeriod d (h+1) := grow c (by
      rw [Nat.pow_two]
      exact Nat.dvd_trans dc (Nat.dvd_mul_right _ _))
    match e : x%5 with
    | 0 =>
      refine ⟨5, by decide, D, ?_⟩
      intro z
      simp only [Form.get,Nat.add_mul_mod_self_left,atFive,e]
    | 1 =>
      refine ⟨5*(d+1), Nat.mul_pos (by decide) (Nat.succ_pos _),
        Nat.dvd_mul_right _ _, ?_⟩
      intro z
      simp only [Form.get,Nat.mul_assoc,Nat.add_mul_mod_self_left,atFive,e,
        Nat.add_mul_div_left _ _ (Nat.succ_pos d)]
    | 2 =>
      obtain ⟨b,pb,db,sb⟩ := ih (Form.get d h (x/5)).2
      refine ⟨5*(c*b), Nat.mul_pos (by decide) (Nat.mul_pos pc pb),
        grow _ (by rw [Nat.pow_two]; exact Nat.mul_dvd_mul dc db), ?_⟩
      intro z
      simp only [Form.get,Nat.mul_assoc,Nat.add_mul_mod_self_left,atFive,e,sc,sb]
    | 3 =>
      refine ⟨5*c, Nat.mul_pos (by decide) pc, one, ?_⟩
      intro z
      simp only [Form.get,Nat.mul_assoc,Nat.add_mul_mod_self_left,atFive,e,sc]
    | 4 =>
      refine ⟨5*c, Nat.mul_pos (by decide) pc, one, ?_⟩
      intro z
      simp only [Form.get,Nat.mul_assoc,Nat.add_mul_mod_self_left,atFive,e,sc]
    | _ + 5 => omega


/-- The first two forms are unchanged under the common shift. The position
of the second form may depend on the first form. -/
theorem two_reads (d h x k : Nat) :
    let r := Form.get d h x
    let s := Form.get d h (x+(decoderPeriod d h)^2*k)
    s.1 = r.1 ∧ (Form.get d h s.2).1 = (Form.get d h r.2).1 := by
  obtain ⟨c,_,dc,sc⟩ := get_shift d h x
  obtain ⟨b,_,db,sb⟩ := get_shift d h (Form.get d h x).2
  obtain ⟨t,eq⟩ := Nat.mul_dvd_mul dc db
  simp only [Nat.pow_two,eq,Nat.mul_assoc,sc,sb,and_self]

private theorem choice_shift (q : Plan) (n d l x k : Nat) (raw : Action Nat Nat) :
    q.choice n d l (x+(decoderPeriod d (d+1))^2*k) raw = q.choice n d l x raw := by
  obtain ⟨u,v⟩ := two_reads d (d+1) x k
  cases raw <;> simp only [Plan.choice,u,v]

/-- Product of all positive pool lengths at most the given bound. -/
def lengthProduct : Nat → Nat
  | 0 => 1
  | d+1 => (d+1) * lengthProduct d

private theorem lengthProduct_pos (d : Nat) : 0 < lengthProduct d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih => exact Nat.mul_pos (Nat.succ_pos d) ih

private theorem lengthProduct_dvd {l d : Nat} (p : 0 < l) (h : l ≤ d) :
    l ∣ lengthProduct d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rw [lengthProduct]
    by_cases e : l = d+1
    · rw [e]
      exact Nat.dvd_mul_right _ _
    exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

def period (d : Nat) := 5 * ((decoderPeriod d (d+1))^2 * lengthProduct (d+1))

theorem period_pos (d : Nat) : 0 < period d := by
  have p := decoderPeriod_pos d (d+1)
  rw [period, Nat.pow_two]
  exact Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos p p) (lengthProduct_pos _))

/-- An empty pool has no permitted pick for any index. -/
theorem empty_pick {q : Plan} (h : q.pool.length = 0) (l i : Nat) :
    q.permits l i = false := by simp [Plan.permits,h]

private theorem pick_shift (q : Plan) {d : Nat} (h : q.pool.length ≤ d+1) (n y : Nat)
    (x c : Nat) (hc : lengthProduct (d+1) ∣ c) :
    q.choice n d q.pool.length y (.pick ((x+c)%q.pool.length)) =
    q.choice n d q.pool.length y (.pick (x%q.pool.length)) := by
  by_cases e : q.pool.length = 0
  · simp only [Plan.choice,empty_pick e,Bool.false_eq_true,ite_false]
  obtain ⟨k,rfl⟩ := Nat.dvd_trans (lengthProduct_dvd (by omega) h) hc
  rw [Nat.add_mul_mod_self_left]

theorem build_shift {n d : Nat} (q : Plan) (h : q.valid n d = true) (l a k : Nat) :
    q.build n d l (a+period d*k) = q.build n d l a := by
  by_cases eq : q.pool.length = l
  · subst l
    have bound : q.pool.length ≤ d+1 := by
      simp only [Plan.valid,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1.1.1.2
    have pick (x c : Nat) (hc : lengthProduct (d+1) ∣ c) :=
      pick_shift q bound n (a/5) x c hc
    have v : lengthProduct (d+1) ∣ (decoderPeriod d (d+1))^2 * (lengthProduct (d+1)*k) :=
      Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _)
    have w := Nat.dvd_trans v (Nat.dvd_mul_left _ 5)
    simp only [Plan.build,period,Nat.mul_assoc,Nat.add_mul_div_left _ _ (by decide : 0 < 5),
      choice_shift]
    cases q.fuel with
    | zero => simp only [clock,Plan.enabled,pick a _ w]; rfl
    | succ f =>
      simp only [clock,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ (by decide : 0 < 5)]
      have := Nat.mod_lt a (by decide : 0 < 5)
      rcases (show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega) with e|e|e|e|e <;>
        simp only [e,Plan.enabled,pick (a/5) _ v]
  · rw [Plan.buildMismatch eq,Plan.buildMismatch eq]

theorem build_mod {n d : Nat} (q : Plan) (h : q.valid n d = true) (l a : Nat) :
    q.build n d l (a % period d) = q.build n d l a := by
  have e := build_shift q h l (a%period d) (a/period d)
  rw [Nat.mod_add_div] at e
  exact e.symm

end Aperture.Graded.Port.Numerical

namespace Aperture.Graded.Port.Numerical

theorem rawDigitInsufficient :
    let q := Plan.initial 1
    q.valid 1 1 = true ∧
    (clock 0 1).select q.fuel 1 2 = (clock 0 1).select q.fuel 1 7 ∧
    (q.build 1 1 1 2).isSome = true ∧ q.build 1 1 1 7 = none :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem oneReadInsufficient :
    let read := Form.get 0 1
    let x := decoderPeriod 0 1
    (read 0).1 = (read x).1 ∧ (read (read 0).2).1 ≠ (read (read x).2).1 :=
  ⟨rfl, by decide⟩

theorem groundSteps (d n z : Nat) :
    Form.get d 0 (5*z) = (.out,5*z) ∧ Form.get d (n+1) (5*z) = (.out,z) := by
  simp [Form.get,Nat.mul_mod_right]

end Aperture.Graded.Port.Numerical

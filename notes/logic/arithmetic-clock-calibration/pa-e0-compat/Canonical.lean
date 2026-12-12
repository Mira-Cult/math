import Ordinal
open BeeperPA.Ordinal BeeperPA.Ordinal.RawE0
namespace Aperture.Arrow.Canonical

abbrev R := RawE0
abbrev Fits (b n q : Nat) := b ^ q ≤ n ∧ n < b ^ (q+1)

theorem natPow (b : Nat) (hb : 2 ≤ b) (q : Nat) : q < b^q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.pow_succ]
    have x := Nat.mul_le_mul_left (b^q) hb
    omega

def digit (b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 =>
    let q := digit b n
    if b^(q+1) ≤ n+1 then q+1 else q

theorem sized (b : Nat) (hb : 2 ≤ b) {n : Nat} (hn : 0 < n) :
    Fits b n (digit b n) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases h : n=0
    · subst n
      have e : ¬b ≤ 1 := by omega
      simp [Fits,digit,e]; omega
    obtain ⟨l,r⟩ := ih (by omega)
    rw [digit]
    split
    · rename_i x
      refine ⟨x,?_⟩
      rw [Nat.pow_succ b (digit b n+1)]
      have g := Nat.mul_le_mul_left (b^(digit b n+1)) hb
      omega
    · rename_i x; exact ⟨by omega, by omega⟩

theorem powGrow {b p q : Nat} (hb : 2 ≤ b) (h : p ≤ q) : b^p ≤ b^q :=
  Nat.pow_le_pow_right (by omega) h

theorem least {b m n p q : Nat} (hb : 2 ≤ b) (hm : Fits b m p)
    (hn : Fits b n q) (mn : m ≤ n) : p ≤ q := by
  apply Nat.le_of_not_gt
  intro h
  have g := powGrow (b:=b) (p:=q+1) (q:=p) hb (by omega)
  exact absurd (Nat.le_trans (Nat.le_trans g hm.1) mn) (Nat.not_le_of_gt hn.2)

theorem unique {b n q : Nat} (hb : 2 ≤ b) (hn : Fits b n q) :
    digit b n = q := by
  have l := natPow _ hb q
  have h : 0 < n := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) l) hn.1
  have p := sized b hb h
  exact Nat.le_antisymm (least hb p hn (Nat.le_refl _)) (least hb hn p (Nat.le_refl _))

theorem part {b n : Nat} (hb : 2 ≤ b) (hn : 0 < n) :
    digit b n < n ∧ n-b^digit b n < n := by
  have q := natPow b hb (digit b n)
  have r := (sized b hb hn).1
  omega

def hereditary (b : Nat) (hb : 2 ≤ b) (n : Nat) : R :=
  if _h : 0 < n then
    .cons (hereditary b hb (digit b n)) (hereditary b hb (n - b^digit b n))
  else .zero
termination_by n
decreasing_by
  · exact (part hb _h).1
  · exact (part hb _h).2

theorem zero (b : Nat) (hb : 2 ≤ b) : hereditary b hb 0 = .zero := by rw [hereditary]; simp
theorem pos (b : Nat) (hb : 2 ≤ b) {n : Nat} (hn : 0 < n) :
    hereditary b hb n =
    .cons (hereditary b hb (digit b n)) (hereditary b hb (n-b^digit b n)) := by
  rw [hereditary]; simp [hn]

def value (b : Nat) : R → Nat
  | .zero => 0
  | .cons x y => b^(value b x) + value b y

theorem ordered {b : Nat} (hb : 2 ≤ b) {n m : Nat} (hm : m < n) :
    ltb (hereditary b hb m) (hereditary b hb n) = true := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    have hn : 0 < n := by omega
    rw [pos b hb hn]
    by_cases h : m=0
    · subst m; rw [zero]; rfl
    have h' : 0 < m := by omega
    rw [pos b hb h']
    obtain ⟨l,r⟩ := part hb hn
    have cmp := least hb (sized _ hb h') (sized _ hb hn) (Nat.le_of_lt hm)
    rcases Nat.lt_or_eq_of_le cmp with g|g
    · have p := ih _ l g
      have ne : hereditary b hb (digit b m) ≠ hereditary b hb (digit b n) := by
        intro e; rw [e,ltb_irrefl] at p; contradiction
      simpa only [ltb, beq_false_of_ne ne, Bool.false_eq_true, ↓reduceIte] using p
    · have k := (sized _ hb h').1
      rw [g] at k ⊢
      simp only [ltb,beq_self_eq_true, ↓reduceIte]
      exact ih _ r (by omega)

theorem normal {b : Nat} (hb : 2 ≤ b) (n : Nat) : isCNF (hereditary b hb n) = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · subst n; rw [zero]; rfl
    have hn : 0 < n := by omega
    have p := part hb hn
    rw [pos b hb hn]
    let r := n - b^digit b n
    have ok := ih r p.2
    by_cases h' : r=0
    · change isCNF (.cons _ (hereditary b hb r)) = true
      rw [h',zero]
      exact ih _ p.1
    have hr : 0 < r := Nat.pos_of_ne_zero h'
    have le := least hb (sized b hb hr) (sized b hb hn) (Nat.le_of_lt p.2)
    have ord : ltb (hereditary b hb (digit b n)) (hereditary b hb (digit b r)) = false := by
      rcases Nat.lt_or_eq_of_le le with u|u
      · exact ltb_asym _ _ (ordered hb u)
      · rw [u,ltb_irrefl]
    change isCNF (.cons _ (hereditary b hb r)) = true
    rw [pos b hb hr] at ok ⊢
    simp only [isCNF, ord, Bool.not_false, Bool.true_and, ih _ p.1]
    simpa only [isCNF] using ok

def cnf (b : Nat) (hb : 2 ≤ b) (n : Nat) : E0 :=
  ⟨hereditary b hb n,normal hb n⟩

theorem same {b : Nat} (hb : 2 ≤ b) (n : Nat) : value b (hereditary b hb n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · subst n; rw [zero]; rfl
    have hn := Nat.pos_of_ne_zero h
    obtain ⟨l,r⟩ := part hb hn
    rw [pos b hb hn,value,ih _ l,ih _ r]
    exact Nat.add_sub_of_le (sized b hb hn).1

theorem reflects {b : Nat} (hb : 2 ≤ b) {x y : Nat}
    (p : ltb (hereditary b hb x) (hereditary b hb y) = true) : x < y := by
  rcases Nat.lt_trichotomy x y with h|h|h
  · exact h
  · rw [h,ltb_irrefl] at p; contradiction
  · rw [ltb_asym _ _ (ordered hb h)] at p; contradiction

def shift (b : Nat) (hb : 2 ≤ b) (c : Nat) (n : Nat) := value c (hereditary b hb n)

theorem shiftZero (b : Nat) (hb : 2 ≤ b) (c : Nat) : shift b hb c 0 = 0 := by
  unfold shift; rw [zero]; rfl

theorem shiftPos {b : Nat} (hb : 2 ≤ b) (c : Nat) {n : Nat} (hn : 0 < n) :
    shift b hb c n =
    c^shift b hb c (digit b n) + shift b hb c (n-b^digit b n) := by
  unfold shift; rw [pos b hb hn,value]

theorem useNext {p y c e : Nat} (q : p ≤ c)
    (h : y < c^e * p) : y < c^(e+1) := by
  rw [Nat.pow_succ]
  exact Nat.lt_of_lt_of_le h (Nat.mul_le_mul_left _ q)

theorem digTail {b c q t r s : Nat}
    (tail : ∀ d, r < b^q*d → s < c^t*d) :
    ∀ d, b^q + r < b^q*d → c^t+s < c^t*d := by
  intro d hd
  cases d with
  | zero => simp at hd
  | succ d =>
    rw [Nat.mul_succ] at hd ⊢
    have p := tail d (by omega)
    omega

theorem invariant {b c : Nat} (hb : 2 ≤ b) (bc : b ≤ c) (n : Nat) :
    hereditary c (Nat.le_trans hb bc) (shift b hb c n) = hereditary b hb n ∧
    (∀ d, n < b^(digit b n)*d → shift b hb c n < c^shift b hb c (digit b n)*d) := by
  have hc := Nat.le_trans hb bc
  let σ := shift b hb c
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n=0
    · subst n; simp [shiftZero,zero,digit]
    have hn := Nat.pos_of_ne_zero h
    have eq := sized _ hb hn
    let q := digit b n
    let r := n-b^q
    have qr := part hb hn
    have hq : q < n := qr.1
    have hr : r < n := qr.2
    obtain ⟨iq,_⟩ := ih q hq
    obtain ⟨ir,dr⟩ := ih r hr
    have tail : ∀ d, r < b^q * d → σ r < c^σ q * d := by
      by_cases z : r = 0
      · intro d l
        rw [z] at l ⊢
        unfold σ; rw [shiftZero]
        have u : 0 < d := Nat.pos_of_ne_zero (fun t => by rw [t] at l; simp at l)
        exact Nat.mul_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) (natPow _ hc _)) u
      have h' := Nat.pos_of_ne_zero z
      have g : digit b r ≤ q := least hb (sized _ hb h') eq (Nat.le_of_lt hr)
      rcases Nat.lt_or_eq_of_le g with u|u
      · have io := (ih (digit b r) (Nat.lt_trans u hq)).1
        have lt : σ (digit b r) < σ q := by
          apply reflects hc
          rw [io,iq]
          exact ordered hb u
        have t := useNext bc (dr b (by rw [← Nat.pow_succ]; exact (sized _ hb h').2))
        have t' := Nat.lt_of_lt_of_le t (powGrow hc lt)
        intro d l
        have v : 1 ≤ d := by cases d with
          | zero => simp at l
          | succ d => omega
        exact Nat.lt_of_lt_of_le t' (Nat.le_mul_of_pos_right _ v)
      · rw [u] at dr; exact dr

    have cn : σ n = c^σ q + σ r := shiftPos hb _ hn
    have an : b^q+r=n := Nat.add_sub_of_le eq.1
    have bound : ∀ d, n < b^q*d → σ n < c^σ q*d := by
      intro d hd; rw [cn]
      apply digTail tail
      rw [an]; exact hd
    have fit : Fits c (σ n) (σ q) := by
      refine ⟨by rw [cn]; omega,useNext bc (bound b ?_)⟩
      rw [←Nat.pow_succ]; exact eq.2
    have nz : 0 < σ n := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.zero_le _) (natPow _ hc _)) fit.1
    refine ⟨?_,bound⟩
    have sub : σ n-c^σ q=σ r := by omega
    change hereditary c hc (σ n) = _
    rw [pos c hc nz,unique hc fit,sub,pos b hb hn]
    simp only [σ,iq,ir,r,q]

def drop (b : Nat) (hb : 2 ≤ b) (c n : Nat) := shift b hb c n - 1

theorem lower {b c : Nat} (hb : 2 ≤ b) (bc : b ≤ c) {n : Nat} (hn : 0 < n) :
    cnf c (Nat.le_trans hb bc) (drop b hb c n) < cnf b hb n := by
  have hc := Nat.le_trans hb bc
  have h := (invariant hb bc n).1
  have z : 0 < shift b hb c n := by
    rw [shiftPos hb c hn]
    have u := natPow c hc (shift b hb c (digit b n))
    omega
  change ltb (hereditary c hc (drop b hb c n)) (hereditary b hb n) = true
  rw [← h]
  exact ordered hc (by unfold drop; omega)

theorem four : drop 2 (by decide) 3 4 = 26 := by decide +kernel

#print axioms lower
#print axioms four

theorem standard (i n : Nat) (hn : 0<n) :
    cnf (i+3) (by omega) (drop (i+2) (by omega) (i+3) n) < cnf (i+2) (by omega) n :=
  lower _ (by omega) hn

def run (start : Nat) : Nat → Nat
  | 0 => start
  | i+1 => drop (i+2) (by omega) (i+3) (run start i)

theorem stops (start : Nat) : ∃ i, run start i = 0 := by
  let f (i : Nat) := cnf (i+2) (by omega) (run start i)
  suffices ∀ a, Acc E0.lt a → ∀ i, f i = a → ∃ j, run start j = 0 by
    exact this (f 0) (E0.wf_lt.apply _) 0 rfl
  intro a ha
  induction ha with
  | intro a _ ih =>
    intro i e
    by_cases h : run start i = 0
    · exact ⟨i,h⟩
    · exact ih (f (i+1)) (by rw [← e]; exact standard i _ (Nat.pos_of_ne_zero h)) (i+1) rfl

#print axioms standard
#print axioms stops
end Aperture.Arrow.Canonical

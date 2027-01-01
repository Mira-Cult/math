-- Search terms · countable limits | cofinal predecessor sequence | modulus
import OrdinalAnalysis.Capability.Notation

/-! Countable linear orders, limit points and cofinal sequences.

At step n+1 move beyond both the previous point and any predecessor coded
by n. Thus the code itself gives a modulus. This host construction uses
choice and requires neither a limit test nor well-foundedness.
-/
set_option autoImplicit false

namespace OrdinalAnalysis.LimitSequences
open Capability.Notation

universe u

/-- A nonzero limit in a strict linear order. -/
def IsLimit {C : Type u} (O : Order C) (a : O.Carrier) : Prop :=
  (∃ b, O.lt b a) ∧ ∀ b, O.lt b a → ∃ c, O.lt b c ∧ O.lt c a

variable {C : Type} (O : Order C) (L : Operational.LinearSpec O) (code : O.Carrier → Nat)
  (inj : MapInjective code)
include L inj in
private theorem advance (a : O.Carrier) (ha : IsLimit O a)
    (n : Nat) (x : O.Carrier) (hx : O.lt x a) :
    ∃ y, O.lt x y ∧ O.lt y a ∧ ∀ b, O.lt b a → code b = n → O.lt b y := by
  by_cases h : ∃ b, O.lt b a ∧ code b = n ∧ O.lt x b
  · obtain ⟨b,hb,bc,xb⟩ := h
    obtain ⟨y,by',ya⟩ := ha.2 b hb
    refine ⟨y,L.trans _ _ _ x.property b.property y.property xb by',ya,?_⟩
    intro d _ dc
    exact inj d b (dc.trans bc.symm) ▸ by'
  · obtain ⟨y,xy,ya⟩ := ha.2 x hx
    refine ⟨y,xy,ya,?_⟩
    intro b hb bc
    rcases L.comparable _ _ b.property x.property with e|bx|xb
    · exact (show b = x from Subtype.ext e) ▸ xy
    · exact L.trans _ _ _ b.property x.property y.property bx xy
    · exact False.elim (h ⟨b,hb,bc,xb⟩)

private noncomputable def walk (a : O.Carrier) (ha : IsLimit O a) :
    Nat → {b // O.lt b a}
  | 0 => ⟨Classical.choose ha.1,Classical.choose_spec ha.1⟩
  | n+1 =>
    let x := walk a ha n
    let h := advance O L code inj a ha n x.val x.property
    ⟨Classical.choose h,(Classical.choose_spec h).2.1⟩

noncomputable def seq (a : O.Carrier) (n : Nat) : O.Carrier := by
  classical
  exact if ha : IsLimit O a then (walk O L code inj a ha n).val else a

theorem step (a : O.Carrier) (n : Nat) (ha : IsLimit O a) :
    O.lt (seq O L code inj a n) (seq O L code inj a (n+1)) ∧
    ∀ b, O.lt b a → code b = n → O.lt b (seq O L code inj a (n+1)) := by
  simp only [seq,dite_eq_left ha]
  let x := walk O L code inj a ha n
  have h := Classical.choose_spec (advance O L code inj a ha n x.val x.property)
  rw [walk]
  exact ⟨h.1,h.2.2⟩

theorem modulus (a b : O.Carrier) (ha : IsLimit O a) (hb : O.lt b a) :
    O.lt b (seq O L code inj a (code b + 1)) :=
  (step O L code inj a (code b) ha).2 b hb rfl

noncomputable def fundamental : FundamentalSequence O (IsLimit O) where
  sequence := seq O L code inj
  below a n ha := by
    simp only [seq,dite_eq_left ha]
    exact (walk O L code inj a ha n).property
  increasing a m n ha hmn := by
    induction n with
    | zero => exact False.elim (Nat.not_lt_zero _ hmn)
    | succ n ih =>
      have h := (step O L code inj a n ha).1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hmn) with e|e
      · exact e ▸ h
      · exact L.trans _ _ _ (seq O L code inj a m).property
          (seq O L code inj a n).property (seq O L code inj a (n+1)).property (ih e) h
  cofinal a b ha hb := ⟨code b+1,Or.inr (modulus O L code inj a b ha hb)⟩

end OrdinalAnalysis.LimitSequences

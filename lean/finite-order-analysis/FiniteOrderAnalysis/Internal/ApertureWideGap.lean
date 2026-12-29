import FiniteOrderAnalysis.Internal.ApertureWideLinks

/-! Lookup across an arbitrary model gap. The represented ladder carries
only blank flags; induction takes place on the *model* length. -/
namespace Aperture.Names.Mixed.Numerics.Width.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine (ifZero ifLt sum diff ap_const)
open Aperture.Names.Mixed.Numerics.Colours.Machine
noncomputable section
variable {B : Base} {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
open scoped Classical

theorem seenGap (w : Term a f) : Term a (fun y => gapCode (f y)) := by
  have z := Term.one (Graded.Code.gapCode (.proj 0)) w
  simpa only [ap_gapCode,evProj1] using z

theorem blankGap (z : Q B) :
    first (gapCode z) = z ∧ first (second (gapCode z)) = S 0 ∧
    ∀ i, i < z → item (second (second (gapCode z))) i = 0 := by
  refine inductionQ (P := fun n => first (gapCode n) = n ∧
    first (second (gapCode n)) = S 0 ∧
    ∀ i, i < n → item (second (second (gapCode n))) i = 0) ?_ ?_ ?_ z
  · apply Form.conj
    · apply same
      · apply Term.first; apply seenGap; word_expr
      · word_expr
    · apply Form.conj
      · apply same
        · apply Term.first; apply Term.second; apply seenGap; word_expr
        · word_expr
      · apply allQ; apply Form.arr
        · word_expr
        · apply same
          · apply Term.item
            · apply Term.second; apply Term.second; apply seenGap; word_expr
            · word_expr
          · word_expr
  · have h : gapCode (0 : Q B) = encode 0 (encode (S 0) 0) :=
      (gap_exact B 0).trans (shift B 1)
    simp only [h,first_pair,second_pair]
    exact ⟨True.intro,True.intro,fun i h => (no_lt_zero i h).elim⟩
  · rintro n ⟨p,q,h⟩
    simp only [gap_step,bump,first_pair,second_pair,p,q]
    refine ⟨True.intro,True.intro,?_⟩
    intro i e
    rcases split i with rfl|⟨i,rfl⟩
    · rw [item_zero,head_push]
    · rw [item_push]; exact h i (s_cancel e)

theorem gap_lookup {r : Bool} {c z i j : Q B}
    (h : getCode (bit B r) c (gapCode z) i = S j) :
    (i < z ∧ i = j) ∨
      (if r then z ≤ j ∧ i = S j else z ≤ i ∧ j = S i) := by
  obtain ⟨p,q,b⟩ := blankGap z
  simp only [getCode,p,q,ifLt,ifZero,num_zero,sum,diff,add_s,add_zero] at h
  by_cases u : i < z
  · rw [ite_eq_left u,b i u,ite_eq_left rfl,S_inj] at h
    exact Or.inl ⟨u,h⟩
  · rw [ite_eq_right u] at h
    right
    cases r
    · rw [bit_false,ite_eq_left rfl,S_inj] at h
      exact ⟨le_not_lt.mp u,h.symm⟩
    · rw [bit_true,ite_eq_right (S_ne_zero _)] at h
      by_cases v : i < S z
      · erw [ite_eq_left v] at h
        exact (S_ne_zero _ h.symm).elim
      · erw [ite_eq_right v,S_inj] at h
        have w := le_not_lt.mp v
        have e := sub_rec (le_trans (s_mono (zero_le z)) w)
        rw [h,add_s,add_zero] at e
        rw [e] at w
        exact ⟨s_cancel w,e⟩

end
end Aperture.Names.Mixed.Numerics.Width.Machine

namespace Aperture.Names.Mixed.Telescopic
open Z3Source Z3Source.Diagram Bridge Formula
open Numerics hiding model val val_raw val_s val_zero val_eq
open Numerics.Colours (val model val_eq val_raw)
open Numerics.Width.Machine (seenGap gap_lookup)
noncomputable section
variable {vmax : Nat} {M : Henkin (vmax+4)}
  {r : Bool} {c : Height.Hue vmax} {z i j : NumTm}

theorem visibleGap (M : Henkin (vmax+4))
    {Y : Type} {a : Y → Assign.Map} {z w : Y → NumTm} (_h : Rich a)
    (u : Atom a .nat z) (v : Atom a .nat w) :
    Form M a (fun y => Equal M (gapNum M (z y)) (w y)) := by
  refine (same (seenGap (Term.atom (B := model M) u)) (Term.atom v)).iffOf fun y => ?_
  rw [← val_eq,gapNum,val_raw]

theorem moveGap (h : Move M r c (gapNum M z) i j) :
    (val M i < val M z ∧ val M i = val M j) ∨
    (if r then val M z ≤ val M j ∧ val M i = S (val M j)
     else val M z ≤ val M i ∧ val M j = S (val M i)) := by
  rw [Move,gapNum,val_raw] at h
  exact gap_lookup h

end
end Aperture.Names.Mixed.Telescopic

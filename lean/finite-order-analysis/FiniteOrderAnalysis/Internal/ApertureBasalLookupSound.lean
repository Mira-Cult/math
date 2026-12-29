import FiniteOrderAnalysis.Internal.ApertureBasalLookup

/-! Every successful literal lookup satisfies the link relation at the corresponding arbitrary model names. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

theorem bump_stay {r : Bool} {c : Basal.Hue vmax} (p : Option Nat) (m : Q B) {j : Q B}
    (h : getCode (bit B r) (numeral B c.val) (bump (numeral B (Code.opt p)) m) 0 = S j) :
    (p = none ∨ p = some c.val) ∧ j=0 := by
  rw [bump_zero] at h
  cases p with
  | none =>
    rw [Code.opt,num_zero,ite_eq_left rfl,S_inj] at h
    exact ⟨Or.inl rfl,h.symm⟩
  | some t =>
    rw [Code.opt,num_s,ite_eq_right (S_ne_zero _),S_inj,num_eq] at h
    split at h
    · rename_i e
      exact ⟨Or.inr (congrArg some e),(S_inj.mp h).symm⟩
    · exact (S_ne_zero _ h.symm).elim

variable {M : Henkin (vmax+2)} {i j : NumTm}

theorem lookup (r : Bool) (c : Basal.Hue vmax) (m : Graded.Link)
    (h : getCode (bit (model M) r) (numeral (model M) c.val) (key (model M) m) (val M i) = S (val M j)) :
    Basal.Move M r c m i j := by
  induction m generalizing i j with
  | shift n =>
    rw [shift] at h
    simp only [getCode,first_pair,second_pair,ifLt,ifZero,no_lt_zero,ite_false,sum,
      diff,zero_add,num_zero] at h
    rw [Basal.Move]
    cases r
    · rw [bit_false,ite_eq_left rfl,S_inj] at h
      exact val_eq.mp (h.symm.trans (val_skip _ _ _).symm)
    · rw [bit_true,ite_eq_right (S_ne_zero _)] at h
      by_cases p : val M i < numeral (model M) n
      · erw [ite_eq_left p] at h; exact (S_ne_zero _ h.symm).elim
      · erw [ite_eq_right p,S_inj] at h
        apply val_eq.mp
        rw [val_skip,←h]; exact sub_rec (le_not_lt.mp p)
  | lift p m ih =>
    rw [lift_key] at h
    rw [Basal.Move]
    rcases split (val M i) with e|⟨x,e⟩
    · rw [e] at h
      obtain ⟨b,v⟩ := bump_stay (c := c) p _ h
      exact Or.inl ⟨b,val_eq.mp e,val_eq.mp v⟩
    · rw [e,bump_step] at h
      obtain ⟨y,ey,u⟩ := from_more h
      refine Or.inr ⟨raw x,raw y,val_eq.mp ?_,val_eq.mp ?_,ih ?_⟩
      · rw [val_s,val_raw,e]
      · rw [val_s,val_raw,ey]
      · rw [val_raw,val_raw]; exact u

end
end Aperture.Names.Mixed.Numerics.BasalColours.Machine

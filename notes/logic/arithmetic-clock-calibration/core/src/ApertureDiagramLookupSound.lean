import ApertureDiagramLookup

/-! Every successful literal lookup satisfies the link relation at the corresponding arbitrary model names. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

theorem bump_stay {r c : Bool} (p : Bool) (m : Q B) {j : Q B}
    (h : getCode (bit B r) (bit B c) (bump (bit B p) m) 0 = S j) :
    (p && c)=false ∧ j=0 := by
  rw [bump_zero] at h
  cases p <;> cases c <;>
    simp only [bit_false,bit_true,show numeral B 1=S 0 from rfl,ite_true,
      S_ne_zero,ite_false,S_inj,Ne.symm (S_ne_zero _)] at h <;>
    exact ⟨rfl,h.symm⟩

theorem wrong_stay {r c : Bool} (m : Q B) {j : Q B}
    (h : getCode (bit B r) (bit B c) (bump (numeral B 2) m) 0 = S j) :
    c=true ∧ j=0 := by
  rw [bump_zero] at h
  cases c <;> simp (config := { decide := true }) only [num_eq_zero,num_eq,ite_false,
    bit_false,bit_true,S_ne_zero,ite_true,S_inj,Ne.symm (S_ne_zero _)] at h
  exact ⟨rfl,h.symm⟩

variable {M : Henkin 3} {i j : NumTm}

theorem lookup (r c : Bool) (m : Link)
    (h : getCode (bit (model M) r) (bit (model M) c) (key (model M) m) (val M i) = S (val M j)) :
    Board.Move M r c m i j := by
  induction m generalizing i j with
  | shift n =>
    rw [shift] at h
    simp only [getCode,first_pair,second_pair,ifLt,ifZero,no_lt_zero,ite_false,sum,
      diff,zero_add,num_zero] at h
    rw [Board.Move]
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
    rw [Board.Move]
    rcases split (val M i) with e|⟨x,e⟩
    · rw [e] at h
      obtain ⟨b,v⟩ := bump_stay p _ h
      exact Or.inl ⟨b,val_eq.mp e,val_eq.mp v⟩
    · rw [e,bump_step] at h
      obtain ⟨y,ey,u⟩ := from_more h
      refine Or.inr ⟨raw x,raw y,val_eq.mp ?_,val_eq.mp ?_,ih ?_⟩
      · rw [val_s,val_raw,e]
      · rw [val_s,val_raw,ey]
      · rw [val_raw,val_raw]; exact u
  | wrongPin m ih =>
    rw [wrong_key] at h
    rw [Board.Move]
    rcases split (val M i) with e|⟨x,e⟩
    · rw [e] at h
      obtain ⟨b,v⟩ := wrong_stay _ h
      exact Or.inl ⟨b,val_eq.mp e,val_eq.mp v⟩
    · rw [e,bump_step] at h
      obtain ⟨y,ey,u⟩ := from_more h
      refine Or.inr ⟨raw x,raw y,val_eq.mp ?_,val_eq.mp ?_,ih ?_⟩
      · rw [val_s,val_raw,e]
      · rw [val_s,val_raw,ey]
      · rw [val_raw,val_raw]; exact u

end
end Aperture.Names.Mixed.Numerics.Machine

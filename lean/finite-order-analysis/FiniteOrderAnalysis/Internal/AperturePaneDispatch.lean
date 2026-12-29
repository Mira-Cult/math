import FiniteOrderAnalysis.Internal.AperturePaneHitting

/-! Wire dispatch, including the exhausted depth menu. Remainder at any model input lands in a standard finite palette. -/
namespace Aperture.Names.Mixed.Numerics.Pane.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.BasalColours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.BasalColours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Glazed

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop} {d : NumTm}

theorem wires (t : Glazed.Binary M U) (h : Closed (testAt M U) (vmax) (BasalColours.val M d)) :
    Glazed.Wires M (ops M U) (data M d) d where
  zero := by
    intro z r x k
    paneRegisters t
    intro p u
    have f (a : Q (BasalColours.model M)) : Pays (testAt M U)
        (hitCode (BasalColours.val M d) (two Code.remainder a (numeral _ (vmax+1))) (BasalColours.val M x) (BasalColours.val M k)
          (BasalColours.val M z) (bit _ r)) := by
      obtain ⟨c,v⟩ := BasalColours.colour (vmax) a
      rw [v]
      exact hit_pay t h (z := z) (r := r) (x := x) (k := k) (c := c) (u c)
    paneIssue h
    rw [wireCode,neg_bit,ifZero]
    split
    · exact pays_ret p
    rw [ifZero,ite_eq_left rfl]
    exact f _
  succ := by
    intro n z r x k
    paneRegisters t
    intro p u g b
    have f (a : Q (BasalColours.model M)) : Pays (testAt M U)
        (hitCode (BasalColours.val M d) (two Code.remainder a (numeral _ (vmax+1))) (BasalColours.val M x) (BasalColours.val M k)
          (BasalColours.val M z) (bit _ r)) := by
      obtain ⟨c,v⟩ := BasalColours.colour (vmax) a
      rw [v]
      exact hit_pay t h (z := z) (r := r) (x := x) (k := k) (c := c) (u c)
    paneIssue h
    rw [wireCode,neg_bit,ifZero]
    split
    · exact pays_ret p
    rw [ifZero,ite_eq_right (S_ne_zero _)]
    simp only [ifEq,pred_next]
    split
    · exact pays_ret g
    · split
      · exact pays_ret b
      · exact f _
  arr := by intro n z r f; exact no_read _ _ _ _
  arrCall := by
    intro n z r f x k
    paneRegisters t
    intro p
    paneIssue h
    paneFaces
    simp only [arrowCall,first_pair,second_pair,neg_bit]
    exact pays_ret p
  arrOpen := by
    intro n z r f k
    paneRegisters t
    paneIssue h
    paneFaces
    exact h.block
  paired := by intro n z r f; exact no_read _ _ _ _
  pairedCall := by
    intro n z r f x k
    paneRegisters t
    paneIssue h
    paneFaces
    exact h.block
  pairedOpen := by
    intro n z r f k
    paneRegisters t
    intro p
    paneIssue h
    paneFaces
    exact pays_ret p

end
end Aperture.Names.Mixed.Numerics.Pane.Machine

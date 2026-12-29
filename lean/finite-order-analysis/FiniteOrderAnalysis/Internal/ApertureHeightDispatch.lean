import FiniteOrderAnalysis.Internal.ApertureHeightHitting

/-! Wire dispatch, including the exhausted depth menu. Remainder at any model input lands in a standard finite palette. -/
namespace Aperture.Names.Mixed.Numerics.Colours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop} {d : Nat}

theorem wires (t : Height.Binary M U) (h : Closed (testAt M U) (vmax+1) d) :
    Height.Wires (ops M U) (data M d) d where
  wire := by
    intro w z r x k
    gradedRegisters t
    intro p u o
    have f (a : Q (model M)) : Pays (testAt M U)
        (hitCode d (two Code.remainder a (numeral _ (vmax+2))) (val M x) (val M k)
          (numeral _ z) (bit _ r)) := by
      obtain ⟨c,v⟩ := colour (vmax+1) a
      rw [v]
      exact hit_pay t h (z := z) (r := r) (x := x) (k := k) (c := c) (u c)
    issueGrade h
    rename_i i
    rw [wireCode,gap_exact,neg_bit,ifZero]
    split
    · exact pays_ret p
    cases w
    · rw [ifZero,num_zero,ite_eq_left rfl]
      exact f _
    · rename_i n
      rw [ifZero,ite_eq_right (by simp)]
      simp only [ifEq,num_pred,Nat.add_sub_cancel]
      split
      · exact pays_ret (o n rfl).1
      · split
        · exact pays_ret (o n rfl).2
        · exact f _
  arr := by intro n z r f; exact no_read _ _ _ _
  arrCall := by
    intro n z r f x k
    gradedRegisters t
    intro p
    issueGrade h
    gradeFaces
    simp only [arrowCall,first_pair,second_pair,neg_bit]
    exact pays_ret p
  arrOpen := by
    intro n z r f k
    gradedRegisters t
    issueGrade h
    gradeFaces
    exact h.block
  paired := by intro n z r f; exact no_read _ _ _ _
  pairedCall := by
    intro n z r f x k
    gradedRegisters t
    issueGrade h
    gradeFaces
    exact h.block
  pairedOpen := by
    intro n z r f k
    gradedRegisters t
    intro p
    issueGrade h
    gradeFaces
    exact pays_ret p

end
end Aperture.Names.Mixed.Numerics.Colours.Machine

import ApertureDiagramHitting

/-! Wire dispatch, including the exhausted depth menu. At depth zero only three residues can be selected in the model. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {M : Henkin 3} {U : NumTm → NumTm → Prop} {d : Nat}

theorem wires (t : Board.Binary M U) (h : Closed (testAt M U) d) :
    Board.Wires (ops M U) (data M d) d where
  wire := by
    intro w z r x k
    registers t
    intro p u o
    have f := hit_pay t h (z := z) (r := r) (x := x) (k := k) (c := false) (u false)
    have b := hit_pay t h (z := z) (r := r) (x := x) (k := k) (c := true) (u true)
    issue h
    rename_i i
    rw [wireCode,gap_exact,neg_bit]
    cases w
    · simp only [num_zero,ifZero,ite_true,ifEq]
      rcases rem_three i with e|e|e
      · rw [ite_eq_left e]; exact pays_ret p
      · rw [ite_eq_right (e ▸ (show numeral (model M) 1 ≠ 0 by simp)),ite_eq_left e]
        exact f
      · rw [ite_eq_right (e ▸ (show numeral (model M) 2 ≠ 0 by simp)),
          ite_eq_right (e ▸ (show numeral (model M) 2 ≠ numeral (model M) 1 by simp)),
          ite_eq_left e]
        exact b
    · rename_i n
      simp only [ifZero,num_eq_zero,Nat.succ_ne_zero,ite_false,ifEq,num_pred,
        Nat.add_sub_cancel]
      split
      · exact pays_ret p
      · split
        · exact f
        · split
          · exact b
          · split
            · exact pays_ret (o n rfl).1
            · exact pays_ret (o n rfl).2
  arr := by intro n z r f; exact no_read _ _ _ _
  arrCall := by
    intro n z r f x k
    registers t
    intro p
    issue h
    faces
    simp only [arrowCall,first_pair,second_pair,neg_bit]
    exact pays_ret p
  arrOpen := by
    intro n z r f k
    registers t
    issue h
    faces
    exact h.block
  paired := by intro n z r f; exact no_read _ _ _ _
  pairedCall := by
    intro n z r f x k
    registers t
    issue h
    faces
    exact h.block
  pairedOpen := by
    intro n z r f k
    registers t
    intro p
    issue h
    faces
    exact pays_ret p

end
end Aperture.Names.Mixed.Numerics.Machine

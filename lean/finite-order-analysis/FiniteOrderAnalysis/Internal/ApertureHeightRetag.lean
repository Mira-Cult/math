import FiniteOrderAnalysis.Internal.ApertureHeightActions

/-! Guard and atom dispatch. A successful cache shift must carry the original payload and preserve the newest lower-grade pin. -/
namespace Aperture.Names.Mixed.Numerics.Colours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop} {d : Nat}

theorem guardLaws (t : Height.Binary M U) (h : Closed (testAt M U) (vmax+1) d) :
    Height.Faces M (ops M U) (data M d) where
  retag := by intro c a m r f i u v; exact retag v
  offCall := by
    intro m r f x k
    gradedRegisters t
    issueGrade h
    gradeFaces
    rw [guardedCall,first_pair,ifZero,num_zero,ite_eq_left rfl]; exact h.block
  offOpen := by
    intro m r f k
    gradedRegisters t
    issueGrade h
    gradeFaces
    exact h.block
  toCall := by
    intro a m r f x k
    gradedRegisters t
    intro v
    issueGrade h
    gradeFaces
    simp only [guardedCall,first_pair,second_pair,ifZero,num_s,S_ne_zero,ite_false,
      neg_bit,pred_next]
    exact pays_ret v
  toOpen := by
    intro a m r f k
    gradedRegisters t
    intro v
    issueGrade h
    gradeFaces
    rw [ite_eq_right (Nat.succ_ne_zero _),num_s a,pred_next]
    erw [lift_exact _ none]
    exact pays_ret v
  transport := by
    intro a m r f k
    gradedRegisters t
    intro v
    issueGrade h
    simp only [transportCode,first_pair,second_pair]
    exact pays_ret v
  tag := by intro b c z v i u e; exact marked_read z e
  tagCall := by
    intro b z v x k
    gradedRegisters t
    issueGrade h
    gradeFaces
    exact h.block
  tagOpen := by
    intro b z v k
    gradedRegisters t
    issueGrade h
    gradeFaces
    exact h.block

end
end Aperture.Names.Mixed.Numerics.Colours.Machine

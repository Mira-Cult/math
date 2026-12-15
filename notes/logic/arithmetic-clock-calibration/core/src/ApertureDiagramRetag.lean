import ApertureDiagramActions

/-! Guard and atom dispatch. A successful cache shift must carry the original payload and preserve the newest proper pin. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {M : Henkin 3} {U : NumTm → NumTm → Prop} {d : Nat}

theorem guardLaws (t : Board.Binary M U) (h : Closed (testAt M U) d) :
    Board.Faces M (ops M U) (data M d) where
  retag := by intro c a m r f i u v; exact retag v
  offCall := by
    intro m r f x k
    registers t
    issue h
    faces
    rw [guardedCall,first_pair,ifZero,num_zero,ite_eq_left rfl]; exact h.block
  offOpen := by
    intro m r f k
    registers t
    issue h
    faces
    exact h.block
  toCall := by
    intro a m r f x k
    registers t
    intro v
    issue h
    faces
    simp only [guardedCall,first_pair,second_pair,ifZero,num_s,S_ne_zero,ite_false,
      neg_bit,pred_next]
    exact pays_ret v
  toOpen := by
    intro a m r f k
    registers t
    intro v
    issue h
    faces
    rw [ite_eq_right (Nat.succ_ne_zero _),num_s a,pred_next,lift_exact]
    exact pays_ret v
  transport := by
    intro a m r f k
    registers t
    intro v
    issue h
    simp only [transportCode,first_pair,second_pair]
    exact pays_ret v
  tag := by intro b c z v i u e; exact marked_read z e
  tagCall := by
    intro b z v x k
    registers t
    issue h
    faces
    exact h.block
  tagOpen := by
    intro b z v k
    registers t
    issue h
    faces
    exact h.block

end
end Aperture.Names.Mixed.Numerics.Machine

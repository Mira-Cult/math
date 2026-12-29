import FiniteOrderAnalysis.Internal.AperturePaneActions

/-! Guard and atom dispatch. A successful cache shift must carry the original payload and preserve the newest lower-grade pin. -/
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

theorem guardLaws (t : Glazed.Binary M U) (h : Closed (testAt M U) (vmax) (BasalColours.val M d)) :
    Glazed.Faces M (ops M U) (data M d) where
  retag := by intro c a m r f i u v; exact retag v
  offCall := by
    intro m r f x k
    paneRegisters t
    paneIssue h
    paneFaces
    rw [guardedCall,first_pair,ifZero,ite_eq_left rfl]; exact h.block
  offOpen := by
    intro m r f k
    paneRegisters t
    paneIssue h
    paneFaces
    exact h.block
  toCall := by
    intro a m r f x k
    paneRegisters t
    intro v
    paneIssue h
    paneFaces
    simp only [guardedCall,first_pair,second_pair,ifZero,S_ne_zero,ite_false,
      neg_bit,pred_next]
    exact pays_ret v
  toOpen := by
    intro a m r f k
    paneRegisters t
    intro v
    paneIssue h
    paneFaces
    rw [ite_eq_right (S_ne_zero _),pred_next]
    exact pays_ret v
  transport := by
    intro a m r f k
    paneRegisters t
    intro v
    paneIssue h
    simp only [transportCode,first_pair,second_pair]
    exact pays_ret v
  tag := by intro b c z v i u e; exact marked_read z e
  tagCall := by
    intro b z v x k
    paneRegisters t
    paneIssue h
    paneFaces
    exact h.block
  tagOpen := by
    intro b z v k
    paneRegisters t
    paneIssue h
    paneFaces
    exact h.block

end
end Aperture.Names.Mixed.Numerics.Pane.Machine

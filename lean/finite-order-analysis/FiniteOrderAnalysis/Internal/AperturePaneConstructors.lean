import FiniteOrderAnalysis.Internal.AperturePaneRetag

/-! Build and closure instructions, including exits via every declared pool index. No enumeration of a model length is assumed. -/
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

theorem pick (h : Closed (testAt M U) (vmax) (BasalColours.val M d)) {l k : NumTm}
    (p : ∀ y, pool (BasalColours.val M l) (BasalColours.val M y) → testAt M U (BasalColours.val M y) (BasalColours.val M k))
    (i : Q (BasalColours.model M)) : Pays (testAt M U) (readPool (BasalColours.val M l) i (BasalColours.val M k)) := by
  rw [readPool,ifLt]
  split
  · rename_i v
    have e := p (raw (item (second (BasalColours.val M l)) i)) ⟨i,v,(BasalColours.val_raw _).symm⟩
    rw [BasalColours.val_raw] at e
    exact pays_ret e
  · exact h.block

theorem builders (t : Glazed.Binary M U) (h : Closed (testAt M U) (vmax) (BasalColours.val M d)) :
    Glazed.Builders M (ops M U) (data M d) d where
  nil := by intro y; exact nil_pool
  cons := by intro x l y e; exact cons_pool e
  moved := by intro l y e; exact moved_pool e
  zero := by
    intro l x k
    paneRegisters t
    intro v
    paneIssue h
    rw [buildCode,ifZero,ite_eq_left rfl]
    exact pick h v _
  succ := by
    intro n l x k
    paneRegisters t
    intro p b f o r
    have rel : gapCode (S (0 : Q (BasalColours.model M))) =
        numeral _ (Graded.Code.link (Graded.gap 1)) := gap_exact _ 1
    rw [rel] at r
    paneIssue h
    rw [buildCode,ifZero,ite_eq_right (S_ne_zero _)]
    simp only [pred_next,ifZero,ifEq]
    split
    · exact pick h p _
    · split
      · exact pays_ret b
      · split
        · exact pays_ret f
        · split
          · exact pays_ret o
          · exact pays_ret r
  clos := by intro n l; exact no_read _ _ _ _
  closCall := by
    intro n l x k
    paneRegisters t
    intro v
    paneIssue h
    paneFaces
    rw [closureCall,first_pair,second_pair]
    exact pays_ret v
  closOpen := by
    intro n l k
    paneRegisters t
    intro v
    paneIssue h
    paneFaces
    exact pays_ret v
  second := by
    intro n l x k
    paneRegisters t
    intro v
    paneIssue h
    exact pays_ret v
  unsealStep := by
    intro x k
    paneRegisters t
    intro v
    paneIssue h
    exact pays_ret v

end
end Aperture.Names.Mixed.Numerics.Pane.Machine

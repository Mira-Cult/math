import FiniteOrderAnalysis.Internal.ApertureWideRetag

/-! Build and closure instructions, including exits via every declared pool index. No enumeration of a model length is assumed. -/
namespace Aperture.Names.Mixed.Numerics.Width.Machine
open Z3Source Z3Source.Diagram Bridge Formula
open Aperture.Names.Mixed.Numerics.Machine
  (ifZero ifEq ifLt sum diff ap_zero ap_eq ap_lt ap_pair ap_add ap_sub ap_inc ap_const
   ap_one ap_two ap_hd ap_tl ap_left ap_right ap_cons ap_entry)
open Aperture.Names.Mixed.Numerics.Colours.Machine
noncomputable section
variable {vmax : Nat} {B : Base}
open scoped Classical
open Aperture.Names.Mixed.Numerics.Colours (val model val_eq val_raw val_zero val_s colour)
open Aperture.Names.Mixed.Telescopic

variable {M : Henkin (vmax+4)} {U : NumTm → NumTm → Prop} {d : NumTm}

theorem pick (h : Closed (testAt M U) (vmax+1) (Colours.val M d)) {l k : NumTm}
    (p : ∀ y, pool (Colours.val M l) (Colours.val M y) → testAt M U (Colours.val M y) (Colours.val M k))
    (i : Q (Colours.model M)) : Pays (testAt M U) (readPool (Colours.val M l) i (Colours.val M k)) := by
  rw [readPool,ifLt]
  split
  · rename_i v
    have e := p (raw (item (second (Colours.val M l)) i)) ⟨i,v,(Colours.val_raw _).symm⟩
    rw [Colours.val_raw] at e
    exact pays_ret e
  · exact h.block

theorem builders (t : Telescopic.Binary M U) (h : Closed (testAt M U) (vmax+1) (Colours.val M d)) :
    Telescopic.Builders M (ops M U) (data M d) d where
  nil := by intro y; exact nil_pool
  cons := by intro x l y e; exact cons_pool e
  moved := by intro l y e; exact moved_pool e
  zero := by
    intro l x k
    wideRegisters t
    intro v
    wideIssue h
    rw [buildCode,ifZero,ite_eq_left rfl]
    exact pick h v _
  succ := by
    intro n l x k
    wideRegisters t
    intro p b f o r
    have rel : gapCode (S (0 : Q (Colours.model M))) =
        numeral _ (Graded.Code.link (Graded.gap 1)) := gap_exact _ 1
    rw [rel] at r
    wideIssue h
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
    wideRegisters t
    intro v
    wideIssue h
    wideFaces
    rw [closureCall,first_pair,second_pair]
    exact pays_ret v
  closOpen := by
    intro n l k
    wideRegisters t
    intro v
    wideIssue h
    wideFaces
    exact pays_ret v
  second := by
    intro n l x k
    wideRegisters t
    intro v
    wideIssue h
    exact pays_ret v
  unsealStep := by
    intro x k
    wideRegisters t
    intro v
    wideIssue h
    exact pays_ret v

end
end Aperture.Names.Mixed.Numerics.Width.Machine

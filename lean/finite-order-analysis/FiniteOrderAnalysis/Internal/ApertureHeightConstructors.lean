import FiniteOrderAnalysis.Internal.ApertureHeightRetag

/-! Build and closure instructions, including exits via every declared pool index. No enumeration of a model length is assumed. -/
namespace Aperture.Names.Mixed.Numerics.Colours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop} {d : Nat}

theorem pick (h : Closed (testAt M U) (vmax+1) d) {l k : NumTm}
    (p : ∀ y, pool (val M l) (val M y) → testAt M U (val M y) (val M k))
    (i : Q (model M)) : Pays (testAt M U) (readPool (val M l) i (val M k)) := by
  rw [readPool,ifLt]
  split
  · rename_i v
    have e := p (raw (item (second (val M l)) i)) ⟨i,v,(val_raw _).symm⟩
    rw [val_raw] at e
    exact pays_ret e
  · exact h.block

theorem builders (t : Height.Binary M U) (h : Closed (testAt M U) (vmax+1) d) :
    Height.Builders M (ops M U) (data M d) d where
  nil := by intro y; exact nil_pool
  cons := by intro x l y e; exact cons_pool e
  moved := by intro l y e; exact moved_pool e
  zero := by
    intro l x k
    gradedRegisters t
    intro v
    issueGrade h
    rw [buildCode,ifZero,ite_eq_left rfl]
    exact pick h v _
  succ := by
    intro n l x k
    gradedRegisters t
    intro p b f o r
    issueGrade h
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
    gradedRegisters t
    intro v
    issueGrade h
    gradeFaces
    rw [closureCall,first_pair,second_pair]
    exact pays_ret v
  closOpen := by
    intro n l k
    gradedRegisters t
    intro v
    issueGrade h
    gradeFaces
    exact pays_ret v
  second := by
    intro n l x k
    gradedRegisters t
    intro v
    issueGrade h
    exact pays_ret v
  unsealStep := by
    intro x k
    gradedRegisters t
    intro v
    issueGrade h
    exact pays_ret v

end
end Aperture.Names.Mixed.Numerics.Colours.Machine

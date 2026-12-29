import FiniteOrderAnalysis.Internal.ApertureHeightConstructors

/-! The outside observer, genuine Ask and launcher. The end marker discards the old stack. -/
namespace Aperture.Names.Mixed.Numerics.Colours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+3)} {U : NumTm → NumTm → Prop} {d : Nat}

theorem dot_code (B : Base) : numeral B (Graded.Code.box .dot) = dot B := by
  simp only [Graded.Code.box,Graded.Code.summary,Graded.Code.frame,num_pair,num_s,num_zero,
    dot,make,push]

theorem nil_code (B : Base) : numeral B (Graded.Code.pool []) = nil B := by
  rw [Graded.Code.pool,num_pair]; rfl

theorem outside (t : Height.Binary M U) (h : Closed (testAt M U) (vmax+1) d) :
    Height.Outside M (ops M U) (data M d) d where
  dot := by intro c i u e; exact dot_read e
  dotCall := by
    intro x k
    gradedRegisters t
    intro v
    issueGrade h
    gradeFaces
    exact pays_ret v
  dotOpen := by
    intro k
    gradedRegisters t
    issueGrade h
    gradeFaces
    exact h.block
  gate := by intro f; exact gate_arg
  observe := by
    intro x k
    gradedRegisters t
    intro v
    issueGrade h
    let w := second (protect d (val M x))
    let f := second (tail w)
    simp only [observeCode,ifZero,ifEq]
    split
    · exact h.block
    next r =>
      split
      next c =>
        split
        next i =>
          split
          · exact pays_ret (h.done _)
          · split
            next q =>
              have a : read (0 : Height.Hue vmax) (protect d (val M x)) 0 (val M (raw f)) := by
                refine ⟨r,?_,i,val_raw f |>.symm⟩
                exact c
              rcases v (raw f) a with z|⟨g,⟨_,l⟩,p⟩
              · rw [val_raw] at z
                have e := q.symm.trans z
                exact absurd (num_eq.mp e) (by decide)
              · rw [val_raw] at l
                rw [l]
                exact pays_ret p
            · exact h.block
        · exact h.block
      · exact h.block
  ask := by
    intro f x k
    gradedRegisters t
    intro v
    issueGrade h
    rename_i i
    have e := v (raw i)
    rw [val_raw] at e
    exact pays_ret e
  launch := by
    intro k
    gradedRegisters t
    intro v
    issueGrade h
    rename_i i
    have e := v (raw i)
    rw [val_raw] at e
    rw [launchCode,dot_code,nil_code]
    exact pays_ret e

end
end Aperture.Names.Mixed.Numerics.Colours.Machine

import FiniteOrderAnalysis.Internal.AperturePaneConstructors

/-! The outside observer, genuine Ask and launcher. The end marker discards the old stack. -/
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

theorem dot_code (B : Base) : numeral B (Graded.Code.box .dot) = dot B := by
  simp only [Graded.Code.box,Graded.Code.summary,Graded.Code.frame,num_pair,num_s,num_zero,
    dot,make,push]

theorem nil_code (B : Base) : numeral B (Graded.Code.pool []) = nil B := by
  rw [Graded.Code.pool,num_pair]; rfl

theorem outside (t : Glazed.Binary M U) (h : Closed (testAt M U) (vmax) (BasalColours.val M d)) :
    Glazed.Outside M (ops M U) (data M d) d where
  dot := by intro c i u e; exact dot_read e
  dotCall := by
    intro x k
    paneRegisters t
    intro v
    paneIssue h
    paneFaces
    exact pays_ret v
  dotOpen := by
    intro k
    paneRegisters t
    paneIssue h
    paneFaces
    exact h.block
  gate := by intro f; exact gate_arg
  observe := by
    intro x k
    paneRegisters t
    intro v
    paneIssue h
    let w := second (protect (BasalColours.val M d) (BasalColours.val M x))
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
              have a : BasalColours.Machine.read (0 : Basal.Hue vmax) (protect (BasalColours.val M d) (BasalColours.val M x)) 0 (BasalColours.val M (raw f)) := by
                refine ⟨r,?_,i,BasalColours.val_raw f |>.symm⟩
                exact c
              rcases v (raw f) a with z|⟨g,⟨_,l⟩,p⟩
              · rw [BasalColours.val_raw] at z
                have e := q.symm.trans z
                exact absurd (num_eq.mp e) (by decide)
              · rw [BasalColours.val_raw] at l
                rw [l]
                exact pays_ret p
            · exact h.block
        · exact h.block
      · exact h.block
  ask := by
    intro f x k
    paneRegisters t
    intro v
    paneIssue h
    rename_i i
    have e := v (raw i)
    rw [BasalColours.val_raw] at e
    exact pays_ret e
  launch := by
    intro k
    paneRegisters t
    intro v
    paneIssue h
    rename_i i
    have e := v (raw i)
    rw [BasalColours.val_raw] at e
    rw [launchCode,dot_code,nil_code]
    exact pays_ret e

end
end Aperture.Names.Mixed.Numerics.Pane.Machine

import FiniteOrderAnalysis.Internal.AperturePaneLaws

/-! Local dispatch of the loop, numeral and iterator operations. Every issued proof covers every actual digit. -/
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

theorem wrapped (d x : Q B) :
    guarded d (encode 0 (encode 0 0)) false x = protect d x := by
  have e : encode 0 (encode (0 : Q B) 0) = key B (.shift 0) := by rw [BasalColours.Machine.shift,num_zero]
  rw [e]; rfl

macro "paneRegisters" h:term : tactic =>
  `(tactic| simp only [Glazed.Done,Glazed.wrap,ops,data,← testVal $h,
    Glazed.shiftNum,Glazed.liftNum,gapNum,pinNum,BasalColours.val_raw,BasalColours.val_zero,BasalColours.val_s,putAct,wrapped])

macro "paneIssue" h:term : tactic =>
  `(tactic| (apply Closed.operation $h; intro digit
             simp (config := { decide := true }) only
              [dispatch,first_pair,second_pair,ifEq,num_eq,ite_true,ite_false]))

macro "paneFaces" : tactic =>
  `(tactic| simp (config := { decide := true }) only
    [callCode,openingCode,guarded,makeGuard,arrow,paired,clos,iter,number,marked,dot,
      make_tag,make_args,first_pair,second_pair,ifEq,ifZero,num_eq,num_eq_zero,
      ite_true,ite_false])

theorem iterators (t : Glazed.Binary M U) (h : Closed (testAt M U) (vmax) (BasalColours.val M d)) :
    Glazed.Iterators M (ops M U) (data M d) d where
  zero := by
    intro f x k
    paneRegisters t
    intro v
    paneIssue h
    rw [loopCode,first_pair,ifZero,ite_eq_left rfl]; exact pays_ret v
  succ := by
    intro n f x k
    paneRegisters t
    intro v
    paneIssue h
    simp only [loopCode,first_pair,second_pair,ifZero,S_ne_zero,ite_false,pred_next]
    exact pays_ret v
  num := by intro n b; exact no_read _ _ _ _
  numCall := by
    intro n b f k
    paneRegisters t
    intro v
    paneIssue h
    paneFaces
    exact pays_ret v
  numOpen := by
    intro n b k
    paneRegisters t
    intro v
    paneIssue h
    cases b <;> paneFaces
    · rw [bit_false,ite_eq_left rfl]; exact h.block
    · rw [bit_true,ite_eq_right (S_ne_zero _)]; exact pays_ret (v rfl)
  iter := by intro n f; exact no_read _ _ _ _
  iterCall := by
    intro n f x k
    paneRegisters t
    intro v
    paneIssue h
    paneFaces
    exact pays_ret v
  iterOpen := by
    intro n f k
    paneRegisters t
    paneIssue h
    paneFaces
    exact h.block

end
end Aperture.Names.Mixed.Numerics.Pane.Machine

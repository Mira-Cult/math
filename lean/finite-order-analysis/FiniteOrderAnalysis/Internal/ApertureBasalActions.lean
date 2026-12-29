import FiniteOrderAnalysis.Internal.ApertureBasalPools

/-! Local dispatch of the loop, numeral and iterator operations. Every issued proof covers every actual digit. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

variable {M : Henkin (vmax+2)} {U : NumTm → NumTm → Prop} {d : Nat}

theorem wrapped (d : Nat) (x : Q B) : guarded d (.shift 0) false x = protect d x := rfl

macro "basalRegisters" h:term : tactic =>
  `(tactic| simp only [Basal.Done,Basal.wrap,ops,data,← testVal $h,
    val_raw,val_zero,val_s,putAct,wrapped])

macro "issueBasal" h:term : tactic =>
  `(tactic| (apply Closed.operation $h; intro digit
             simp (config := { decide := true }) only
              [dispatch,first_pair,second_pair,ifEq,num_eq,ite_true,ite_false]))

macro "basalFaces" : tactic =>
  `(tactic| simp (config := { decide := true }) only
    [callCode,openingCode,guarded,makeGuard,arrow,paired,clos,iter,number,marked,dot,
      make_tag,make_args,first_pair,second_pair,ifEq,ifZero,num_eq,num_eq_zero,
      ite_true,ite_false])

theorem iterators (t : Basal.Binary M U) (h : Closed (testAt M U) (vmax) d) :
    Basal.Iterators (ops M U) (data M d) d where
  zero := by
    intro f x k
    basalRegisters t
    intro v
    issueBasal h
    rw [loopCode,first_pair,ifZero,ite_eq_left rfl]; exact pays_ret v
  succ := by
    intro n f x k
    basalRegisters t
    intro v
    issueBasal h
    simp only [loopCode,first_pair,second_pair,ifZero,S_ne_zero,ite_false,pred_next]
    exact pays_ret v
  num := by intro n b; exact no_read _ _ _ _
  numCall := by
    intro n b f k
    basalRegisters t
    intro v
    issueBasal h
    basalFaces
    exact pays_ret v
  numOpen := by
    intro n b k
    basalRegisters t
    intro v
    issueBasal h
    cases b <;> basalFaces
    · rw [bit_false,ite_eq_left rfl]; exact h.block
    · rw [bit_true,ite_eq_right (S_ne_zero _)]; exact pays_ret (v rfl)
  iter := by intro n f; exact no_read _ _ _ _
  iterCall := by
    intro n f x k
    basalRegisters t
    intro v
    issueBasal h
    basalFaces
    exact pays_ret v
  iterOpen := by
    intro n f k
    basalRegisters t
    issueBasal h
    basalFaces
    exact h.block

end
end Aperture.Names.Mixed.Numerics.BasalColours.Machine

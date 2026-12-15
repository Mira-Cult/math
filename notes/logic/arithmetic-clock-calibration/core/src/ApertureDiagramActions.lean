import ApertureDiagramPools

/-! Local dispatch of the loop, numeral and iterator operations. Every issued proof covers every actual digit. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

variable {M : Henkin 3} {U : NumTm → NumTm → Prop} {d : Nat}

theorem wrapped (d : Nat) (x : Q B) : guarded d (.shift 0) false x = protect d x := rfl

macro "registers" h:term : tactic =>
  `(tactic| simp only [Board.Done,Board.wrap,ops,data,← testVal $h,
    val_raw,val_zero,val_s,putAct,wrapped])

macro "issue" h:term : tactic =>
  `(tactic| (apply Closed.operation $h; intro digit
             simp (config := { decide := true }) only
              [dispatch,first_pair,second_pair,ifEq,num_eq,ite_true,ite_false]))

macro "faces" : tactic =>
  `(tactic| simp (config := { decide := true }) only
    [callCode,openingCode,guarded,makeGuard,arrow,paired,clos,iter,number,marked,dot,
      make_tag,make_args,first_pair,second_pair,ifEq,ifZero,num_eq,num_eq_zero,
      ite_true,ite_false])

theorem iterators (t : Board.Binary M U) (h : Closed (testAt M U) d) :
    Board.Iterators (ops M U) (data M d) d where
  zero := by
    intro f x k
    registers t
    intro v
    issue h
    rw [loopCode,first_pair,ifZero,ite_eq_left rfl]; exact pays_ret v
  succ := by
    intro n f x k
    registers t
    intro v
    issue h
    simp only [loopCode,first_pair,second_pair,ifZero,S_ne_zero,ite_false,pred_next]
    exact pays_ret v
  num := by intro n b; exact no_read _ _ _ _
  numCall := by
    intro n b f k
    registers t
    intro v
    issue h
    faces
    exact pays_ret v
  numOpen := by
    intro n b k
    registers t
    intro v
    issue h
    cases b <;> faces
    · rw [bit_false,ite_eq_left rfl]; exact h.block
    · rw [bit_true,ite_eq_right (S_ne_zero _)]; exact pays_ret (v rfl)
  iter := by intro n f; exact no_read _ _ _ _
  iterCall := by
    intro n f x k
    registers t
    intro v
    issue h
    faces
    exact pays_ret v
  iterOpen := by
    intro n f k
    registers t
    issue h
    faces
    exact h.block

end
end Aperture.Names.Mixed.Numerics.Machine

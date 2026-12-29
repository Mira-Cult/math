import FiniteOrderAnalysis.Internal.ApertureHeightDispatch

/-! The literal history order has a checked stock proof at every standard width. There is no assumed source compiler or ordinal rank in this direction. -/
namespace Aperture.Names.Mixed.Numerics.Colours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

theorem localRules (M : Henkin (vmax+3)) (d : Nat) (U : NumTm → NumTm → Prop)
    (t : Height.Binary M U) (f : Height.Front (next M d) U) :
    Height.Local M (ops M U) (data M d) d := by
  have h := close t f
  exact ⟨visible t,guardLaws t h,wires t h,builders t h,iterators t h,outside t h⟩

def implementation (M : Henkin (vmax+3)) (d : Nat) : Interface M d where
  ops := ops M (fun _ _ => True)
  data := data M d
  init := init M d _
  localRules := localRules M d

theorem checked (vmax d : Nat) :
    ∃ p : Pf, infer (Ctx.empty (vmax+3)) p =
      some ⟨[],[WO (Formula.formula (Graded.Code.program (vmax+1) d))]⟩ :=
  proved (fun M => ⟨implementation M d⟩)

theorem each (k : Nat) (g : 3 ≤ k) (d : Nat) :
    ∃ p : Pf, infer (Ctx.empty k) p =
      some ⟨[],[WO (Formula.formula (Graded.Code.program (k-2) d))]⟩ := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm 3 r,show r+3-2=r+1 by omega]
  exact checked r d

theorem atFour (d : Nat) :
    ∃ p : Pf, infer (Ctx.empty 4) p =
      some ⟨[],[WO (Formula.formula (Graded.Code.program 2 d))]⟩ := checked 1 d

end
end Aperture.Names.Mixed.Numerics.Colours.Machine

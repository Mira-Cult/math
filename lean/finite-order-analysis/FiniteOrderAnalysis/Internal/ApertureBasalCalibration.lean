import FiniteOrderAnalysis.Internal.ApertureBasalDispatch

/-! The literal history order has a checked stock proof at every standard width. There is no assumed source compiler or ordinal rank in this direction. -/
namespace Aperture.Names.Mixed.Numerics.BasalColours.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {vmax : Nat}
variable {B : Base} {m n : Nat}

open scoped Classical
open Aperture.Names.Mixed.Numerics.Machine

theorem localRules (M : Henkin (vmax+2)) (d : Nat) (U : NumTm → NumTm → Prop)
    (t : Basal.Binary M U) (f : Basal.Front (next M d) U) :
    Basal.Local M (ops M U) (data M d) d := by
  have h := close t f
  exact ⟨visible t,guardLaws t h,wires t h,builders t h,iterators t h,outside t h⟩

def implementation (M : Henkin (vmax+2)) (d : Nat) : Interface M d where
  ops := ops M (fun _ _ => True)
  data := data M d
  init := init M d _
  localRules := localRules M d

theorem checked (vmax d : Nat) :
    ∃ p : Pf, infer (Ctx.empty (vmax+2)) p =
      some ⟨[],[WO (Formula.formula (Graded.Code.program (vmax) d))]⟩ :=
  proved (fun M => ⟨implementation M d⟩)

theorem each (k : Nat) (g : 2 ≤ k) (d : Nat) :
    ∃ p : Pf, infer (Ctx.empty k) p =
      some ⟨[],[WO (Formula.formula (Graded.Code.program (k-2) d))]⟩ := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [Nat.add_comm 2 r,show r+2-2=r by omega]
  exact checked r d

theorem atFour (d : Nat) :
    ∃ p : Pf, infer (Ctx.empty 4) p =
      some ⟨[],[WO (Formula.formula (Graded.Code.program 2 d))]⟩ := checked 2 d

end
end Aperture.Names.Mixed.Numerics.BasalColours.Machine

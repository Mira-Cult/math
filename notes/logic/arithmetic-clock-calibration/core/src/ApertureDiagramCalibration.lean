import ApertureDiagramDispatch

/-! The literal history order has a checked stock proof at every standard width. There is no assumed source compiler or ordinal rank in this direction. -/
namespace Aperture.Names.Mixed.Numerics.Machine
open Z3Source Z3Source.Diagram Bridge Formula
noncomputable section
variable {B : Base} {m n : Nat}

open scoped Classical

theorem localRules (M : Henkin 3) (d : Nat) (U : NumTm → NumTm → Prop)
    (t : Board.Binary M U) (f : Board.Front (next M Code.transition d) U) :
    Board.Local M (ops M U) (data M d) d := by
  have h := close t f
  exact ⟨visible t,guardLaws t h,wires t h,builders t h,iterators t h,outside t h⟩

def implementation (M : Henkin 3) (d : Nat) : Interface M Code.transition d where
  ops := ops M (fun _ _ => True)
  data := data M d
  init := init M d _
  localRules := localRules M d

theorem each : Code.EachProof :=
  allWidths (fun M d => ⟨implementation M d⟩)

theorem checked (d : Nat) :
    ∃ p : Pf, infer Ctx.z3 p = some ⟨[],[WO (Formula.formula (Code.program d))]⟩ :=
  each d

theorem cofinal : Code.CofinalProofs := Code.cofinalOfEach each
theorem generated : KB.Generated Formula.formula := Code.generated each
theorem internal : Bridge.Internal Formula.formula := KB.internal (KB.generated generated)

/- The upper direction still takes an actual Stages implementation. -/
theorem ceiling (s : Bridge.Stages Formula.formula) (full : Bool) (u : Tree Nat) :
    Tree.Below (limit full) u ↔
      ∀ i : StrictInput, Tree.Below (Descent.descent i.exampleOf.order) u :=
  Code.ceiling s each full u

end
end Aperture.Names.Mixed.Numerics.Machine

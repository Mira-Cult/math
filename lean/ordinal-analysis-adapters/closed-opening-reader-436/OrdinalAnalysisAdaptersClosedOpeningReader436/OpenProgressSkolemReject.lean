import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemSelectedStep
set_option autoImplicit false
set_option maxHeartbeats 250000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d m : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d m) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemReject : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemReject : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "T" => ModelExpr parity s
local notation "E" => Aperture.PRA.eval
local notation "O1" => Aperture.PRA.O
local notation "F1" => Aperture.PRA.Packed.F
local notation "G1" => Aperture.PRA.Packed.G

/-- An actual definable counterexample to the universal test yields a
definable set of genuine prefix nodes disjoint from the accessibility
row, by full-language leastness. -/
theorem rootReject (i : Nat) (hi : i<m) (j : Fin (layerTests n d i).length)
    (z : M) (Y : M→Prop) (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (start : s.evalWith ES HE i Y
      (Prenex.convert ((layerTests n d i)[j]).neg).formula (decodedEnv parity s (consN z Z))) :
    ¬row n d m parity s i (at1 (rootPR (1+j.val)) z) := by
  let p := Prenex.convert ((layerTests n d i)[j]).neg
  let f := fullAssignment parity s i p Y dY z
  let P := selectedNode n d m parity s (1+j.val) z f
  have df : D (fun xs : Fin 2→M=>xs 1=f (xs 0)) := assignedDef parity s Y dY _
  have dp : D (fun xs : Fin 1→M=>P (xs 0)) := selectedNodeDef n d m parity s _ z f df
  intro hr
  have hclosed : ∀ x,(∀ y,childRel n d m parity s i y x→ ¬P y)→ ¬P x := by
    intro x hx hxP
    obtain ⟨y,hy,hyP⟩:=selectedExtend n d m parity s i j z Y dY start x hxP
    exact hx y hy hyP
  have hn := rowLeastDef n d m parity s i hi (fun x=>¬P x) dp.neg hclosed _ hr
  exact hn (selectedRoot n d m parity s _ z f)

#print axioms rootReject
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem

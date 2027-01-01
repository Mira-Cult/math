import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemSelected
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemChildExtend
set_option autoImplicit false
set_option maxHeartbeats 150000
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
local instance instOpsOpenProgressSkolemSelectedStep : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemSelectedStep : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "T" => ModelExpr parity s
local notation "E" => Aperture.PRA.eval
local notation "O1" => Aperture.PRA.O
local notation "F1" => Aperture.PRA.Packed.F
local notation "G1" => Aperture.PRA.Packed.G

theorem selectedExtend (i : Nat) (j : Fin (layerTests n d i).length) (z : M) (Y : M→Prop)
    (dY : D (fun xs : Fin 1→M=>Y (xs 0)))
    (start : s.evalWith ES HE i Y
      (Prenex.convert ((layerTests n d i)[j]).neg).formula (decodedEnv parity s (consN z Z)))
    (x : M) (hx : selectedNode n d m parity s (1+j.val) z
      (fullAssignment parity s i (Prenex.convert ((layerTests n d i)[j]).neg) Y dY z) x) :
    ∃ y,childRel n d m parity s i y x ∧
      selectedNode n d m parity s (1+j.val) z
        (fullAssignment parity s i (Prenex.convert ((layerTests n d i)[j]).neg) Y dY z) y := by
  let p := Prenex.convert ((layerTests n d i)[j]).neg
  let f := fullAssignment parity s i p Y dY z
  let w := G1 (G1 x)
  let w' := pathPush parity s w (f (width w))
  let y := pairN (lit (1+j.val)) (pairN z w')
  have hs : sequenceOK parity s (fun a b=>b=f a) (width w) w := hx.2.2
  have hs' := sequenceExtend parity s (fun a b=>b=f a) (width w) w (f (width w)) hs rfl
  have hw' : sequenceOK parity s (fun a b=>b=f a) (width w') w' := by
    exact ⟨rfl,fun a ha=>hs'.2 a (by rw [←hs'.1];exact ha)⟩
  have hy : selectedNode n d m parity s (1+j.val) z f y := by
    unfold selectedNode y
    simp only [fstPair,sndPair]
    exact ⟨True.intro,True.intro,hw'⟩
  refine ⟨y,?_,hy⟩
  have hvOld : modelValid parity s i p w z :=
    prefixValid parity s i p Y dY z w (Prenex.convertQF _) start hs.2
  have hvNew : modelValid parity s i p w' z :=
    prefixValid parity s i p Y dY z w' (Prenex.convertQF _) start hw'.2
  let ρ : Nat→M := fun _=>s.zero ES HE
  apply (s.evalWithOriginal ES HE i (childFormula n d i) (Seed.bindEnv y (Seed.bindEnv x ρ))).mp
  apply (bankChildRead parity s i 1 (layerTests n d i) (s.rowRel ES HE i) (Seed.bindEnv y (Seed.bindEnv x ρ))).mpr
  exact ⟨j,childExtendRead parity s i (1+j.val) p (s.rowRel ES HE i) z x (f (width w)) ρ hx.1 hx.2.1 hvOld hvNew⟩

#print axioms selectedExtend
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem

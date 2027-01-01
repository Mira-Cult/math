import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemForward
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressRowDefinable
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemTagged
set_option autoImplicit false
set_option maxHeartbeats 100000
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
local instance instOpsOpenProgressSkolemSelected : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemSelected : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "T" => ModelExpr parity s
local notation "E" => Aperture.PRA.eval
local notation "O1" => Aperture.PRA.O
local notation "F1" => Aperture.PRA.Packed.F
local notation "G1" => Aperture.PRA.Packed.G

/-- Every node on the selected total assignment's prefix tree is
defined by its genuine tag and numerical parameter, and exact finite
packed-slot agreement with the same definable total graph. -/
def selectedNode (k : Nat) (z : M) (f : M→M) (x : M) : Prop :=
  F1 x=lit k ∧ F1 (G1 x)=z ∧
    sequenceOK parity s (fun j v=>v=f j) (width (G1 (G1 x))) (G1 (G1 x))

def selectedNodeDef (k : Nat) (z : M) (f : M→M)
    (df : D (fun xs : Fin 2→M=>xs 1=f (xs 0))) :
    D (fun xs : Fin 1→M=>selectedNode n d m parity s k z f (xs 0)) := by
  let x : T 1 := ModelExpr.arg 0
  let tag := ModelExpr.one first x
  let tail := ModelExpr.one second x
  let par := ModelExpr.one first tail
  let word := ModelExpr.one second tail
  let len := ModelExpr.widthTerm parity s word
  let seq := len.binary word (sequenceOKDef parity s (fun j v=>v=f j) df)
  exact ((tag.eq (ModelExpr.param (lit k))).conj ((par.eq (ModelExpr.param z)).conj seq)).congr (fun _=>Iff.rfl)

theorem selectedRoot (k : Nat) (z : M) (f : M→M) :
    selectedNode n d m parity s k z f (at1 (rootPR k) z) := by
  rw [rootEval]
  simp only [selectedNode,fstPair,sndPair]
  refine ⟨True.intro,True.intro,rfl,?_⟩
  intro j hj
  rw [widthNil] at hj
  exact False.elim (noSuccZ j hj)

#print axioms selectedNodeDef
#print axioms selectedRoot
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem

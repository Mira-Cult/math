import ParameterFreeReadersPhysical.FactorInference
import GradedClocks.ClosedOpening.StaticModeRuntime
namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Tier Aperture.Tier.Factor
open Aperture.Graded.Port
open Aperture.Graded.ParametricRealize
set_option autoImplicit false

/-- The executable mode code is computed without building any
dependent term or comparing proof fields. -/
def compiledMode (t : IR) : Option (ModeProg 0) := do
  let p ← compileFactor t
  if h : p.color≤0 then some (modeErase id 0 p h) else none

theorem compiledModeWitness {t : IR} {u : ModeProg 0}
    (h : compiledMode t=some u) :
    ∃ w : Sigma fun m : Aperture.Pure.T=>Deriv [] m .ground,
      ∃ hc : (Aperture.Tier.Factor.factor w.2).color≤0,
      typedCompiledFast t=some w ∧ modeErase id 0 (Aperture.Tier.Factor.factor w.2) hc=u := by
  unfold compiledMode at h
  rw [←compileFactorExact] at h
  cases e : typedCompiledFast t with
  | none=>simp [e] at h
  | some w=>
    rw [e] at h
    simp only [Option.map_some,Option.bind,bind] at h
    split at h
    · rename_i hc
      exact ⟨w,hc,rfl,Option.some.inj h⟩
    · contradiction
#print axioms compiledModeWitness
end ParameterFreeReaders.PhysicalPlacement

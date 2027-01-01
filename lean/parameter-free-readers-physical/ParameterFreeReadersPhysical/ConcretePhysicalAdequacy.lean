import ParameterFreeReadersPhysical.ConcreteModeCode
import GradedClocks.ClosedOpening.PhysicalAdequacy
import ParameterFreeReadersPhysical.GammaCertificate

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture.Graded.Port Aperture.Graded.ParametricRealize
open Aperture.Tier
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- An actual ordinary term and an actual physical width/strategy,
obtained from the checked source compiler and exact mode certificate.
For every tree observed by that term the original board admits that
same tree under this one fixed strategy. -/
theorem physicalWitness {t : IR} {f : FactorPlan}
    (cert : TypedFactor 1 (Plan.initial f.height) f)
    (eq : compiledMode t=some (f.modeAt (Plan.initial f.height))) :
    ∃ w : Sigma fun m : Aperture.Pure.T=>Deriv [] m .ground,
      ∃ hc : (Aperture.Tier.Factor.factor w.2).color≤0,
      typedCompiledFast t=some w ∧
      ∃ d, ∃ root : Static 1 d (Plan.initial f.height),
      root.mode=modeErase id 0 (Aperture.Tier.Factor.factor w.2) hc ∧
      ∀ tree, Aperture.Pure.Sees w.1 tree → BoardShows 1 d Aperture.Graded.start tree := by
  obtain ⟨w,hc,hw,hm⟩:=compiledModeWitness eq
  let d := max cert.width (3*Scan.height w.2+6)
  let root := cert.emitAt (d:=d) (Nat.le_max_left ..)
  have he : root.mode=modeErase id 0 (Aperture.Tier.Factor.factor w.2) hc := by
    rw [show root.mode=f.modeAt (Plan.initial f.height) from cert.emittedMode _]
    exact hm.symm
  exact ⟨w,hc,hw,d,root,he,fun tree obs=>physicalAdequacy w.2 hc (Nat.le_max_right ..) root he obs⟩

theorem factorFromCertificate {s : Option FactorPlan}
    {w : Sigma fun f : FactorPlan => TypedFactor 1 (Plan.initial f.height) f}
    (h : (do let f ← s; let cert ← f.checkRootFast 1; some ⟨f,cert⟩)=some w) :
    s=some w.1 := by
  cases s with
  | none=>contradiction
  | some f=>
    simp only [Option.bind,bind] at h
    cases c : f.checkRootFast 1 with
    | none=>simp [c] at h
    | some cert=>simp only [c,Option.some.injEq] at h; cases h; rfl

end ParameterFreeReaders.PhysicalPlacement

namespace PhysicalGammaMode
open ParameterFreeReaders.PhysicalPlacement Aperture.Graded.Port
open Aperture.Graded.ParametricRealize Aperture.Tier
set_option maxRecDepth 32768
set_option maxHeartbeats 0

def gammaCert := PhysicalGammaReadable.gammaTyped.get PhysicalGammaReadable.gammaTypedFound
def gammaSuccCert := PhysicalGammaReadable.gammaSuccTyped.get PhysicalGammaReadable.gammaSuccTypedFound

theorem gammaFactorActual : PhysicalGammaReadable.gammaFactor=some gammaCert.1 := by
  exact factorFromCertificate (Option.some_get PhysicalGammaReadable.gammaTypedFound).symm

theorem gammaSuccFactorActual : PhysicalGammaReadable.gammaSuccFactor=some gammaSuccCert.1 := by
  exact factorFromCertificate (Option.some_get PhysicalGammaReadable.gammaSuccTypedFound).symm

theorem gammaPhysical :
    ∃ w : Sigma fun m : Aperture.Pure.T=>Deriv [] m .ground,
      ∃ hc : (Aperture.Tier.Factor.factor w.2).color≤0,
      typedCompiledFast PhysicalGammaReadable.gammaIR=some w ∧
      ∃ d, ∃ root : Static 1 d (Plan.initial gammaCert.1.height),
      root.mode=modeErase id 0 (Aperture.Tier.Factor.factor w.2) hc ∧
      ∀ tree, Aperture.Pure.Sees w.1 tree → BoardShows 1 d Aperture.Graded.start tree :=
  physicalWitness (t:=PhysicalGammaReadable.gammaIR) gammaCert.2
    (by rw [gammaModeCode,gammaFactorActual]; rfl)

theorem gammaSuccPhysical :
    ∃ w : Sigma fun m : Aperture.Pure.T=>Deriv [] m .ground,
      ∃ hc : (Aperture.Tier.Factor.factor w.2).color≤0,
      typedCompiledFast PhysicalGammaReadable.gammaSuccIR=some w ∧
      ∃ d, ∃ root : Static 1 d (Plan.initial gammaSuccCert.1.height),
      root.mode=modeErase id 0 (Aperture.Tier.Factor.factor w.2) hc ∧
      ∀ tree, Aperture.Pure.Sees w.1 tree → BoardShows 1 d Aperture.Graded.start tree :=
  physicalWitness (t:=PhysicalGammaReadable.gammaSuccIR) gammaSuccCert.2
    (by rw [gammaSuccModeCode,gammaSuccFactorActual]; rfl)

#print axioms gammaPhysical
#print axioms gammaSuccPhysical
end PhysicalGammaMode

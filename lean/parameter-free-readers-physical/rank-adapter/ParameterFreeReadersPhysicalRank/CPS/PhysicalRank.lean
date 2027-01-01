import ParameterFreeReadersPhysical.CPSMatch
import ParameterFreeReadersPhysicalRank.CPS.ConcreteMatch
import ParameterFreeReadersPhysicalRank.CPS.Readout
import ParameterFreeReadersPhysicalRank.DirectPhysicalRank
import GradedClocks.Internal.ApertureTierObserved

namespace ParameterFreeReaders.PhysicalPlacement
open Aperture Aperture.Tree Aperture.Graded Aperture.Graded.Port
open Aperture.Graded.ParametricRealize Aperture.Tier
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

/-- For the actual named Church/CPS front end, observation is obtained
from its genuine target typing derivation. The exact static mode
certificate then transports it to one literal admitted board strategy. -/
theorem compiledPhysicalExact {t : IR} {f : FactorPlan}
    (cert : TypedFactor 1 (Plan.initial f.height) f)
    (eq : compiledMode t=some (f.modeAt (Plan.initial f.height)))
    {tree : Tree Nat}
    (ident : ∀ w : Sigma fun m : Pure.T=>Deriv [] m .ground,
      typedCompiledFast t=some w → ∀ s, Pure.Sees w.1 s → s=tree) :
    ∃ d, ∃ root : Static 1 d (Plan.initial f.height),
      ∃ hs : Stops (strategyRules root) Graded.start,
        branch ParametricRealize.visible Graded.start (accessible hs)=tree ∧
        BoardShows 1 d Graded.start tree := by
  obtain ⟨w,hc,hw,hm⟩:=compiledModeWitness eq
  obtain ⟨s,obs⟩:=Aperture.Tier.witness w.2
  have he := ident w hw s obs
  subst s
  let d := max cert.width (3*Scan.height w.2+6)
  let root := cert.emitAt (d:=d) (Nat.le_max_left ..)
  have he' : root.mode=modeErase id 0 (Tier.Factor.factor w.2) hc := by
    rw [show root.mode=f.modeAt (Plan.initial f.height) from cert.emittedMode _]
    exact hm.symm
  obtain ⟨hs,hTree,hBoard⟩ := physicalObservationExact w.2 hc (Nat.le_max_right ..) root he' obs
  exact ⟨d,root,hs,hTree,hBoard⟩

end ParameterFreeReaders.PhysicalPlacement

namespace PhysicalGammaMode
open ParameterFreeReaders.PhysicalPlacement ParameterFreeReaders.VeblenWitness
open Aperture Aperture.Tree Aperture.Graded Aperture.Graded.Port
open Aperture.Graded.ParametricRealize Aperture.Tier Ordinal
open Aperture.Pure.LazyCPS
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem gammaSourcePhysicalRank :
    ∃ d, ∃ root : Static 1 d (Plan.initial gammaCert.1.height),
      ∃ hs : Stops (strategyRules root) Graded.start,
      ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=Γ₀ ∧
      ∀ full : Bool, Γ₀≤ordinalRank (branch (fun op=>full || boardPrompt op) Graded.start (accessible (boardStops 1 d))) := by
  have eq : compiledMode PhysicalGammaReadable.gammaIR=some (gammaCert.1.modeAt (Plan.initial gammaCert.1.height)) := by
    rw [gammaModeCode,gammaFactorActual]; rfl
  obtain ⟨d,root,hs,obs,board⟩:=compiledPhysicalExact gammaCert.2 eq
    (tree:=gammaShape.queryTree) (by
      intro w hw s obs
      have h := gammaCompilerTrace
      rw [hw,gammaChurchExact] at h
      have he : w.1=code (elaborate gammaProgram.term) Pure.T.var (.lam .z) := Option.some.inj h
      exact gammaCPSSees (he ▸ obs))
  refine ⟨d,root,hs,?_,?_⟩
  · rw [obs]; exact valRank valGamma
  · intro full
    rw [←valRank valGamma]
    exact ordinalRankMono (board.rankLower (accessible (boardStops 1 d)) full)

theorem gammaSuccSourcePhysicalRank :
    ∃ d, ∃ root : Static 1 d (Plan.initial gammaSuccCert.1.height),
      ∃ hs : Stops (strategyRules root) Graded.start,
      ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=Γ₀+1 ∧
      ∀ full : Bool, Γ₀+1≤ordinalRank (branch (fun op=>full || boardPrompt op) Graded.start (accessible (boardStops 1 d))) := by
  have eq : compiledMode PhysicalGammaReadable.gammaSuccIR=some (gammaSuccCert.1.modeAt (Plan.initial gammaSuccCert.1.height)) := by
    rw [gammaSuccModeCode,gammaSuccFactorActual]; rfl
  obtain ⟨d,root,hs,obs,board⟩:=compiledPhysicalExact gammaSuccCert.2 eq
    (tree:=(OShape.succ gammaShape).queryTree) (by
      intro w hw s obs
      have h := gammaSuccCompilerTrace
      rw [hw,gammaSuccChurchExact] at h
      have he : w.1=code (elaborate gammaSuccProgram.term) Pure.T.var (.lam .z) := Option.some.inj h
      exact gammaSuccCPSSees (he ▸ obs))
  refine ⟨d,root,hs,?_,?_⟩
  · rw [obs]; exact valRank (Val.succ valGamma)
  · intro full
    rw [←valRank (Val.succ valGamma)]
    exact ordinalRankMono (board.rankLower (accessible (boardStops 1 d)) full)

#print axioms ParameterFreeReaders.PhysicalPlacement.compiledPhysicalExact
#print axioms gammaSourcePhysicalRank
#print axioms gammaSuccSourcePhysicalRank
end PhysicalGammaMode

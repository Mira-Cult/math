import ParameterFreeReadersPhysicalRank.DirectCertificates
import GradedClocks.ClosedOpening.StaticObservationExact
import ParameterFreeReadersRank.VeblenWitness.OrdinalReadout

namespace Aperture.Tree
open Ordinal

theorem ordinalRankMono {t u : Tree Nat} (h : t ≼ u) : ordinalRank t≤ordinalRank u := by
  induction t generalizing u with
  | leaf=>rw [ordinalRankLeaf]; exact zero_le
  | node f ih=>
    cases u with
    | leaf=>exact False.elim h
    | node g=>
      rw [ordinalRankNode,ordinalRankNode]
      apply Ordinal.iSup_le
      intro a
      obtain ⟨b,hb⟩:=h a
      have hh := Order.succ_le_succ (ih a hb)
      rw [Order.succ_eq_add_one,Order.succ_eq_add_one] at hh
      exact hh.trans (Ordinal.le_iSup (fun i=>ordinalRank (g i)+1) b)
end Aperture.Tree

namespace ParameterFreeReaders.VeblenWitness.DirectIR
open ParameterFreeReaders.PhysicalPlacement
open Aperture Aperture.Tree Aperture.Graded Aperture.Graded.Port
open Aperture.Graded.ParametricRealize Aperture.Tier Ordinal
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 0
noncomputable section

theorem directPhysical {ir : IR} {f : FactorPlan} {m : Pure.T} {tree : Tree Nat}
    (cert : TypedFactor 1 (Plan.initial f.height) f)
    (eq : modeIR ir=some (f.modeAt (Plan.initial f.height)))
    (erasure : pureErase [] ir=some m) (obs : Pure.Sees m tree) :
    ∃ d, ∃ root : Static 1 d (Plan.initial f.height),
      ∃ hs : Stops (strategyRules root) Graded.start,
        branch ParametricRealize.visible Graded.start (accessible hs)=tree ∧
        BoardShows 1 d Graded.start tree := by
  obtain ⟨w,hc,hw,hm⟩:=modeIRWitness eq
  have he : w.1=m := Option.some.inj ((typedIRPure hw).symm.trans erasure)
  let d := max cert.width (3*Scan.height w.2+6)
  let root := cert.emitAt (d:=d) (Nat.le_max_left ..)
  have he' : root.mode=modeErase id 0 (Tier.Factor.factor w.2) hc := by
    rw [show root.mode=f.modeAt (Plan.initial f.height) from cert.emittedMode _]
    exact hm.symm
  have hmatch : (staticModeRuntime root).fitsMode ((staticModeRuntime root).root 0)
      (modeErase id 0 (Tier.Factor.factor w.2) hc) 1 := ⟨rfl,he'⟩
  have h := ParametricLive.realizes w.2 (Nat.le_max_right ..) (staticModeRuntime root) hc hmatch (he.symm ▸ obs)
  obtain ⟨hs,hTree⟩ := staticObservationExact root h
  exact ⟨d,root,hs,hTree,actualFromStatic root h⟩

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

def gammaCert := gammaTyped.get gammaFound
def gammaSuccCert := gammaSuccTyped.get gammaSuccFound

theorem gammaPlanActual : gammaPlan=some gammaCert.1 :=
  factorFromCertificate (Option.some_get gammaFound).symm
theorem gammaSuccPlanActual : gammaSuccPlan=some gammaSuccCert.1 :=
  factorFromCertificate (Option.some_get gammaSuccFound).symm

/-- The direct physical Γ₀ witness: exact rank of one admitted
strategy, and genuine lower bounds in both physical all-choice
board ranks. No original-source CPS theorem is used. -/
theorem gammaPhysicalRank :
    ∃ d, ∃ root : Static 1 d (Plan.initial gammaCert.1.height),
      ∃ hs : Stops (strategyRules root) Graded.start,
      ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=Γ₀ ∧
      ∀ full : Bool, Γ₀≤ordinalRank (branch (fun op=>full || boardPrompt op) Graded.start (accessible (boardStops 1 d))) := by
  have eq : modeIR gammaIR=some (gammaCert.1.modeAt (Plan.initial gammaCert.1.height)) := by
    rw [gammaModeCode,gammaPlanActual]; rfl
  obtain ⟨d,root,hs,obs,board⟩:=directPhysical gammaCert.2 eq gammaPureExact DirectPure.gammaSees
  refine ⟨d,root,hs,?_,?_⟩
  · rw [obs]; exact valRank valGamma
  · intro full
    rw [←valRank valGamma]
    exact ordinalRankMono (board.rankLower (accessible (boardStops 1 d)) full)

/-- The next paid query genuinely raises the selected physical rank
to Γ₀+1, and is admitted by the same closed-opening level. -/
theorem gammaSuccPhysicalRank :
    ∃ d, ∃ root : Static 1 d (Plan.initial gammaSuccCert.1.height),
      ∃ hs : Stops (strategyRules root) Graded.start,
      ordinalRank (branch ParametricRealize.visible Graded.start (accessible hs))=Γ₀+1 ∧
      ∀ full : Bool, Γ₀+1≤ordinalRank (branch (fun op=>full || boardPrompt op) Graded.start (accessible (boardStops 1 d))) := by
  have eq : modeIR gammaSuccIR=some (gammaSuccCert.1.modeAt (Plan.initial gammaSuccCert.1.height)) := by
    rw [gammaSuccModeCode,gammaSuccPlanActual]; rfl
  obtain ⟨d,root,hs,obs,board⟩:=directPhysical gammaSuccCert.2 eq gammaSuccPureExact DirectPure.gammaSuccSees
  refine ⟨d,root,hs,?_,?_⟩
  · rw [obs]; exact valRank (Val.succ valGamma)
  · intro full
    rw [←valRank (Val.succ valGamma)]
    exact ordinalRankMono (board.rankLower (accessible (boardStops 1 d)) full)

#print axioms gammaPhysicalRank
#print axioms gammaSuccPhysicalRank
end
end ParameterFreeReaders.VeblenWitness.DirectIR

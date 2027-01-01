import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSourceBad
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaSource
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 L2Logic.CodedOmega
open L2Logic.ACA0.PRWellFoundedness Aperture.Bridge
def sourceChallenge {Γ} (p : PR 2) (e : Env Γ) :
    Pack Γ (shape (Ground.Source.sentence p)).counter :=
  .cons streamGraph (badWitness p (graphEnv e))

def sourceNegOutput {Γ ps} (p : PR 2) (d : SequentCode Γ ps (Ground.Source.sentence p))
    (x : Pack Γ (contextWitness ps)) :
    Pack Γ (shape (.neg (sourceBad p))).witness :=
  Pack.call [FTy] _ (d.outAt x) (Pack.one streamGraph)

def sourceBadRequest {Γ ps} (p : PR 2) (d : SequentCode Γ ps (Ground.Source.sentence p))
    (x : Pack Γ (contextWitness ps)) (e : Env Γ) :
    Pack Γ (shape (sourceBad p)).counter :=
  Pack.call (shape (sourceBad p)).witness _ (sourceNegOutput p d x) (badWitness p (graphEnv e))

def sourceCounteredge {Γ ps} (p : PR 2) (d : SequentCode Γ ps (Ground.Source.sentence p))
    (x : Pack Γ (contextWitness ps)) (e : Env Γ) : Term Γ .nat :=
  headPack (descRequest p (graphEnv e) (sourceBadRequest p d x e))

theorem sourceCounteredge_valid {Γ ps} (p : PR 2) (d : SequentCode Γ ps (Ground.Source.sentence p))
    (x : Pack Γ (contextWitness ps)) (e : Env Γ) (valid : d.Valid e)
    (f : Nat→Nat) (ρ : DEnv Γ)
    (ctx : contextHolds (e.den f ρ) ps (x.den f ρ)
      (d.requestValue f ρ (x.den f ρ) ((sourceChallenge p e).den f ρ))) :
    Ground.Source.failure p f ((sourceCounteredge p d x e).den f ρ) := by
  have h := valid f ρ (x.den f ρ) ((sourceChallenge p e).den f ρ) ctx
  unfold sourceChallenge at h
  change ¬holds ((e.den f ρ).withSet 0 ((streamGraph : Term Γ FTy).den f ρ))
    (sourceBad p) ((badWitness p (graphEnv e)).den f ρ)
    (Values.call (shape (sourceBad p)).witness (shape (sourceBad p)).counter
      (Values.call [FTy] (shape (.neg (sourceBad p))).witness (d.outValue f ρ (x.den f ρ))
        (.cons ((streamGraph : Term Γ FTy).den f ρ) .nil))
      ((badWitness p (graphEnv e)).den f ρ)) at h
  have hn : ((sourceNegOutput p d x).den f ρ)=
      Values.call [FTy] (shape (.neg (sourceBad p))).witness (d.outValue f ρ (x.den f ρ))
        (.cons ((streamGraph : Term Γ FTy).den f ρ) .nil) := by
    unfold sourceNegOutput
    erw [Pack.den_call,d.outAtExact]
    rfl
  have br : ((sourceBadRequest p d x e).den f ρ)=
      Values.call (shape (sourceBad p)).witness (shape (sourceBad p)).counter
        ((sourceNegOutput p d x).den f ρ) ((badWitness p (graphEnv e)).den f ρ) := by
    unfold sourceBadRequest
    erw [Pack.den_call]
  erw [←hn,←br,←Env.den_withSet] at h
  exact Classical.byContradiction (fun no=>h (badWitness_valid p (graphEnv e) f ρ
    (graphEnv_valid e f ρ) (sourceBadRequest p d x e) no))

#print axioms sourceCounteredge_valid
end Ground.Elementary.Functional

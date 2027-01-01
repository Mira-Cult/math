import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphDescending
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaSource
/-! A selected numerical counteredge extracted directly from a proof of
the original source well-ordering formula. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 L2Logic.CodedOmega
open L2Logic.ACA0.PRWellFoundedness Aperture.Bridge
abbrev sourceLess (p : PR 2) := rel p (.var 2) (.var 1)
abbrev sourceDom := Form.eq .zero .zero
abbrev sourceBad (p : PR 2) := badGraph sourceDom (sourceLess p)
abbrev sourceDesc (p : PR 2) := descendingGraph (sourceLess p)

def graphEnv {Γ} (e : Env Γ) : Env Γ := e.withSet 0 streamGraph
theorem graphEnv_valid {Γ} (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ) :
    StreamEnv f ((graphEnv e).den f ρ) := by
  intro i u
  unfold graphEnv
  rw [Env.den_withSet]
  simpa [DEnvS.withSet] using streamGraphExact (Γ:=Γ) f ρ i u

def legalDescWitness {Γ} (p : PR 2) (e : Env Γ) :
    Pack Γ (shape (.and (legalGraph sourceDom) (sourceDesc p))).witness :=
  conjWitness (legalWitness e) (descWitness p e)

def singleRestWitness {Γ} (p : PR 2) (e : Env Γ) :
    Pack Γ (shape (.and singleGraph (.and (legalGraph sourceDom) (sourceDesc p)))).witness :=
  conjWitness (singleWitness e) (legalDescWitness p e)

def badWitness {Γ} (p : PR 2) (e : Env Γ) : Pack Γ (shape (sourceBad p)).witness :=
  conjWitness (totalWitness e) (singleRestWitness p e)

def badRight {Γ} (p : PR 2) (e : Env Γ) (c : Pack Γ (shape (sourceBad p)).counter) :=
  conjRightRequest (totalWitness e) (singleRestWitness p e) c
def singleRight {Γ} (p : PR 2) (e : Env Γ) (c : Pack Γ (shape (sourceBad p)).counter) :=
  conjRightRequest (singleWitness e) (legalDescWitness p e) (badRight p e c)
def descRequest {Γ} (p : PR 2) (e : Env Γ) (c : Pack Γ (shape (sourceBad p)).counter) :
    Pack Γ (shape (sourceDesc p)).counter :=
  conjRightRequest (legalWitness e) (descWitness p e) (singleRight p e c)

theorem conjWitness_at {Γ a b} (x : Pack Γ (shape a).witness) (y : Pack Γ (shape b).witness)
    (c : Pack Γ (shape (.and a b)).counter) (E : DEnvS) (f : Nat→Nat) (ρ : DEnv Γ)
    (ha : holds E a (x.den f ρ) ((conjLeftRequest x y c).den f ρ))
    (hb : holds E b (y.den f ρ) ((conjRightRequest x y c).den f ρ)) :
    holds E (.and a b) ((conjWitness x y).den f ρ) (c.den f ρ) := by
  erw [conjLeftRequestExact] at ha
  erw [conjRightRequestExact] at hb
  exact conjWitness_valid x y (c.den f ρ) E f ρ ha hb

theorem badWitness_valid {Γ} (p : PR 2) (e : Env Γ)
    (f : Nat→Nat) (ρ : DEnv Γ) (h : StreamEnv f (e.den f ρ))
    (c : Pack Γ (shape (sourceBad p)).counter)
    (edge : ¬Ground.Source.failure p f ((headPack (descRequest p e c)).den f ρ)) :
    holds (e.den f ρ) (sourceBad p) ((badWitness p e).den f ρ) (c.den f ρ) := by
  unfold badWitness
  apply conjWitness_at
  · exact totalWitness_valid e f ρ h _
  · unfold singleRestWitness
    apply conjWitness_at
    · exact singleWitness_valid e f ρ h _
    · unfold legalDescWitness
      apply conjWitness_at
      · exact legalWitness_valid e f ρ _
      · apply descWitness_valid p e f ρ h
        erw [←headPackExact (descRequest p e c) f ρ]
        exact edge


#print axioms badWitness_valid
end Ground.Elementary.Functional

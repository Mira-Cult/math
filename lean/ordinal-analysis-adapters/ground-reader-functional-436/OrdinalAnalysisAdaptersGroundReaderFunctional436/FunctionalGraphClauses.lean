import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalGraphWO
/-! Numeric local decisions for the three remaining clauses of the literal
coded stream. Every challenge specifies actual numerical rows. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2 L2Logic.CodedOmega
open L2Logic.ACA0.PRWellFoundedness Aperture.Bridge Aperture.Code Aperture.Batch

def body2 {Γ} (e : Env Γ) := body0 (body0 e 0) 1
def body3 {Γ} (e : Env Γ) := body0 (body2 e) 2

def gDecision {Γ} (e : Env Γ) (i u : Nat) : Decision Γ (g i u) :=
  graphMemberDecision e 0 3 (.var i) (.var u)

def singleDecision {Γ} (e : Env Γ) :=
  (gDecision e 0 1).imp ((gDecision e 0 2).imp (atomicCode e (.eq (.var 1) (.var 2))))

def legalDecision {Γ} (e : Env Γ) :=
  (gDecision e 0 1).imp (atomicCode e (.eq .zero .zero))

def descDecision {Γ} (p : PR 2) (e : Env Γ) :
    Decision Γ (.imp (g 0 1) (.imp gNext (rel p (.var 2) (.var 1)))) :=
  (gDecision e 0 1).imp ((graphMemberDecision e 0 3 (.succ (.var 0)) (.var 2)).imp
    (graphDecision p e (pairTerms (.var 2) (.var 1)) (.num 1)))

theorem singleDecision_valid {Γ} (e : Env Γ) : (singleDecision e).Valid e := by
  apply Decision.imp_valid
  · exact graphMemberDecision_valid _ _ _ _ _ (by decide) (by decide)
  · apply Decision.imp_valid
    · exact graphMemberDecision_valid _ _ _ _ _ (by decide) (by decide)
    · exact atomicCode_valid _ _ (by constructor)

theorem legalDecision_valid {Γ} (e : Env Γ) : (legalDecision e).Valid e := by
  apply Decision.imp_valid
  · exact graphMemberDecision_valid _ _ _ _ _ (by decide) (by decide)
  · exact atomicCode_valid _ _ (by constructor)

theorem descDecision_valid {Γ} (p : PR 2) (e : Env Γ) : (descDecision p e).Valid e := by
  apply Decision.imp_valid
  · exact graphMemberDecision_valid _ _ _ _ _ (by decide) (by decide)
  · apply Decision.imp_valid
    · exact graphMemberDecision_valid _ _ _ _ _ (by decide) (by decide)
    · exact graphDecision_valid _ _ _ _

def singleWitness {Γ} (e : Env Γ) : Pack Γ (shape singleGraph).witness :=
  allWitness (allWitness (allWitness (singleDecision (body3 e)).witness 2) 1) 0

def legalWitness {Γ} (e : Env Γ) : Pack Γ (shape (legalGraph (.eq .zero .zero))).witness :=
  allWitness (allWitness (legalDecision (body2 e)).witness 1) 0

def descWitness {Γ} (p : PR 2) (e : Env Γ) :
    Pack Γ (shape (descendingGraph (rel p (.var 2) (.var 1)))).witness :=
  allWitness (allWitness (allWitness (descDecision p (body3 e)).witness 2) 1) 0

theorem singleWitness_valid {Γ} (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (h : StreamEnv f (e.den f ρ)) (c : Values (shape singleGraph).counter) :
    holds (e.den f ρ) singleGraph ((singleWitness e).den f ρ) c := by
  unfold singleWitness singleGraph
  apply allWitness_valid
  intro i k
  apply allWitness_valid
  intro u k'
  apply allWitness_valid
  intro v k''
  let E:=body3 e
  let δ : DEnv (.nat::.nat::.nat::Γ):=extendD (extendD (extendD ρ i) u) v
  have valid:=singleDecision_valid E
  apply valid.good
  apply (valid.exact f δ).mpr
  change truth (E.den f δ) (g 0 1)→truth (E.den f δ) (g 0 2)→_
  unfold E body3 body2
  rw [body0Exact,body0Exact,body0Exact]
  unfold g
  rw [graphMemberTruth _ _ _ _ _ (by decide) (by decide),
      graphMemberTruth _ _ _ _ _ (by decide) (by decide)]
  simp only [DEnvS.withNum,PALogic.Spec.PA.Term.eval,truth]
  simp
  intro hu hv
  exact ((h i u).mp hu).symm.trans ((h i v).mp hv)

theorem legalWitness_valid {Γ} (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (c : Values (shape (legalGraph (.eq .zero .zero))).counter) :
    holds (e.den f ρ) (legalGraph (.eq .zero .zero)) ((legalWitness e).den f ρ) c := by
  unfold legalWitness legalGraph
  apply allWitness_valid
  intro i k
  apply allWitness_valid
  intro u k'
  let E:=body2 e
  let δ : DEnv (.nat::.nat::Γ):=extendD (extendD ρ i) u
  have valid:=legalDecision_valid E
  apply valid.good
  apply (valid.exact f δ).mpr
  intro _
  rfl

#print axioms singleWitness_valid
#print axioms legalWitness_valid
end Ground.Elementary.Functional

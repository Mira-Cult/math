import OrdinalAnalysisAdaptersPAClockReflection436.InitialEncodedSeed
import OrdinalAnalysisAdaptersPAClockReflection436.SelectedSourceGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.InitialSource
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown Aperture.PRA.LiteralDiagonal.StepDown.Dynamic
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable

def goalKeyPR:PR 1:=pair qFormPR qIndexPR
def readyGuardPR (leaf leafCap:PR 1):PR 2:=
  two (markerStateGuardPR leaf leafCap goalKeyPR) (.proj 1) (.proj 0)

theorem goalKeyExact (q:M):at1 goalKeyPR q=pairN (at1 qFormPR q) (at1 qIndexPR q):=by
  unfold goalKeyPR at1;rw [pairE]

theorem readyGuardExact (leaf leafCap:PR 1)(p q:M):
    at2 (readyGuardPR leaf leafCap) p q=O↔MarkerStateOK leaf leafCap goalKeyPR q p:=by
  unfold readyGuardPR at2
  rw [twoE,Equations.proj,Equations.proj]
  exact markerStateGuardExact _ _ _ _ _

/-- Actual state encoding agrees with the common marker runtime,
including the separately retained original f,n key. -/
theorem encodedSeedState (d:FamilySourceData)(extra:PR 1)(q:M):
    encodedSeed d extra q=sourceState (sourceCutFree d extra q) (initialRoster (at1 qFormPR q) (at1 qIndexPR q))
      (sideBound d extra q) (at1 goalKeyPR q):=by
  rw [encodedSeedExact,goalKeyExact];rfl

/-- This generic bridge applies to the final full common leaf checker:
only the actual original root leaf admission and cap bound must be
instantiated. Repeated E preserves them, and marker coverage is proved
directly from the literal initial goal+absence roster. -/
theorem encodedSeedOKOfRoot (leaf leafCap:PR 1)(d:FamilySourceData)(extra:PR 1)(q:M)
    (root:properCore leaf (sourceRoot d extra q))
    (capBound:coreCap leafCap (sourceRoot d extra q)≤ₚsideBound d extra q)
    (h4:lit 4≤ₚsideBound d extra q):
    MarkerStateOK leaf leafCap goalKeyPR q (encodedSeed d extra q):=by
  have f:=sourceRootFields d extra q
  have p:=eliminateAllFields leaf (sourceRoot d extra q) root
  have cap:=eliminateAllCap leafCap leaf _ _ root capBound
  have b:=sideBounds d extra q
  have shape:∀ a:M,member a (endM (sourceCutFree d extra q))→a=goalStart (at1 qFormPR q)∨F a=lit 3:=by
    intro a h
    rw [sourceCutFreeExact,p.2.1,f.2.1,memberCons] at h
    rcases h with e|e
    · exact .inl e.symm
    · exact .inr (absentRangeOnly _ _ e)
  rw [encodedSeedState]
  unfold MarkerStateOK
  have rd:=sourceStateFields (sourceCutFree d extra q) (initialRoster (at1 qFormPR q) (at1 qIndexPR q)) (sideBound d extra q) (at1 goalKeyPR q)
  rw [rd.1,rd.2.1,rd.2.2.1,rd.2.2.2,goalKeyExact,fstPair,sndPair]
  refine ⟨rfl,?_,?_,h4,b.2.1,b.2.2.1,?_,coverageSeed _ _ _ _ b.2.1 b.2.2.1 shape⟩
  · rw [sourceCutFreeExact];exact p.1
  · rw [sourceCutFreeExact];exact p.2.2.2
  · rw [sourceCutFreeExact];exact cap

/-- The actual Ready constructor for the normalized source/marker
executor uses the reversed guard argument order required by ReadySourceLocal. -/
def initializedCode (L:CoreLeafOps)(leaf leafCap:PR 1)(d:FamilySourceData)(extra weight:PR 1):ReadySourceCode:=
  markerReadyCode L leafCap (encodedSeedPR d extra) (readyGuardPR leaf leafCap) (sideBoundPR d extra) weight

theorem initializedSeed (L:CoreLeafOps)(leaf leafCap:PR 1)(d:FamilySourceData)(extra weight:PR 1)(q:M)
    (root:properCore leaf (sourceRoot d extra q))
    (capBound:coreCap leafCap (sourceRoot d extra q)≤ₚsideBound d extra q)
    (h4:lit 4≤ₚsideBound d extra q):
    let C:=initializedCode L leaf leafCap d extra weight
    at2 C.guard (at1 C.seed q) q=O∧validM (inflationRank (at1 C.rank (at1 C.seed q)))=O:=by
  dsimp only
  have ok:=encodedSeedOKOfRoot leaf leafCap d extra q root capBound h4
  change at2 (readyGuardPR leaf leafCap) (encodedSeed d extra q) q=O ∧
    validM (inflationRank (at1 stateRankPR (encodedSeed d extra q)))=O
  refine ⟨(readyGuardExact _ _ _ _).mpr ok,?_⟩
  rw [stateRankExact]
  unfold inflationRank inflationExponent
  exact singletonValid _ (singletonValid _ (properCoreFields _ _ ok.2.1).1)

#print axioms encodedSeedOKOfRoot
#print axioms initializedSeed
end PALogic.Spec.PA.Signed.Preproof.InitialSource

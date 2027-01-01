import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualFieldClosure
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualSeedReadData
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualNodeFoldData
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
variable {I : Index} (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C)
variable (q : Nat→Nat→Nat) (hq : HasTagCover C q) (wf : WellFounded (@beforeTag I))
variable {g : Nat} (R : Nat→Nat→Nat)
variable (agree : ∀ i j,I.valid i=true→I.valid j=true→R i j=beforeNumeral I i j)
local notation "sys" => actualOccurrences C q g R e S hq
include agree

/-- All actual generated lexical package operations, with no assumed
operation laws and no assumed syntactic readback data. -/
theorem actualGeneratedFields : CollapseFields wf sys (seedFamily C wf e) :=
  actualCollapseFields C e S q hq wf R agree
    (actualFoldData C q g R e S hq) (actualSeedReadData C q g R e S hq agree)

theorem actualGeneratedHighPack : HighPackRep wf sys :=
  actualHighPack C e S q hq wf R agree
    (actualFoldData C q g R e S hq) (actualSeedReadData C q g R e S hq agree)

theorem actualGeneratedLift : LiftPackageRep wf sys :=
  actualLiftPackage C e S q hq wf R agree
    (actualFoldData C q g R e S hq) (actualSeedReadData C q g R e S hq agree)

#print axioms actualGeneratedFields
#print axioms actualGeneratedHighPack
#print axioms actualGeneratedLift
end NativeLongAsk.IterativeCollapseTerms.Abstract

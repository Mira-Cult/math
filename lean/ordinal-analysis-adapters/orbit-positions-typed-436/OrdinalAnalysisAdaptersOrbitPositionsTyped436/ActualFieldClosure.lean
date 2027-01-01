import OrdinalAnalysisAdaptersOrbitPositionsTyped436.ActualClassInduction
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawHighInputPack
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace NativeLongAsk.IterativeCollapseTerms.Abstract
open NativeLongAsk.OrderSemantic.OrbitPosition
open IterativeCollapseTypes NativeLazyReceipt NativeQuery.NativeSelectedSemantics
variable {I : Index} (C : CoherentTags I) (e : Encoding I) (S : ImmediateSuccessors C) (q : Nat→Nat→Nat) (hq : HasTagCover C q)
variable (wf : WellFounded (@beforeTag I)) {g : Nat} (R : Nat→Nat→Nat)
variable (agree : ∀ i j,I.valid i=true→I.valid j=true→R i j=beforeNumeral I i j)
local notation "sys" => actualOccurrences C q g R e S hq
include agree
theorem actualCollapseFields
    (D : ∀ o,FoldData sys o) (SD : ∀ o,SeedReadData C sys o) :
    CollapseFields wf sys (seedFamily C wf e) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro o; exact o.witness.value
  · intro b o ho k hk; exact (actualClassSemantic C e S q hq wf R agree D SD b).seed o ho k hk
  · intro b o ho; exact nodeWitnessZero wf sys o.witness b
  · intro b o ho t x r; exact nodeWitnessSucc wf sys o.witness b t x r
  · intro b o ho t x r; exact ((actualClassSemantic C e S q hq wf R agree D SD b).vecCopy o ho).1 t x r
  · intro b o ho t p k hk r; exact (actualClassSemantic C e S q hq wf R agree D SD b).extract o ho t p k hk r
  · intro b o ho t f hf r; exact nodeWitnessNum wf sys o.witness b t f hf r
  · intro b o ho t u x y hx hy; exact nodeWitnessAdd wf sys o.witness b t u x y hx hy
  · intro a b o ha ho t k f hk hf r; exact nodeWitnessHigh wf sys o.witness ha o (containedLower C e S q hq R ha ho) t k f hk hf r

theorem actualHighPack (D : ∀ o,FoldData sys o) (SD : ∀ o,SeedReadData C sys o) :
    HighPackRep wf sys := by
  exact highPackOfCoordinate wf sys (classTagTrans e) (fun b=>(actualClassSemantic C e S q hq wf R agree D SD b).pack)

theorem actualLiftPackage (D : ∀ o,FoldData sys o) (SD : ∀ o,SeedReadData C sys o) :
    LiftPackageRep wf sys := by
  intro b; exact (actualClassSemantic C e S q hq wf R agree D SD b).lift

#print axioms actualCollapseFields
#print axioms actualHighPack
#print axioms actualLiftPackage
end NativeLongAsk.IterativeCollapseTerms.Abstract

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.RawNodeFoldTerm
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.LocalFoldProof
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.GeneratedFoldField
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLongAsk.OrderSemantic.OrbitPosition
open NativeQuery.NativeSelectedSemantics NativeLazyReceipt
open Abstract

variable {I : Index} (C : CoherentTags I) (q : Nat→Nat→Nat) (g : Nat) (R : Nat→Nat→Nat) (e : Encoding I) (S : ImmediateSuccessors C) (hq : HasTagCover C q)

/-- The concrete local-fold data of the actual generated occurrence
roster. Both the exported fold projection and every dependent child
selection are the checked original source computations. -/
noncomputable def actualFoldData (o : ActualOccurrence C q g R) : FoldData (actualOccurrences C q g R e S hq) o where
  child:=o.childTerm
  fieldEval:=by
    obtain ⟨Δ,Γ,f,σ,he,ev⟩:=o.actual.1.foldField
    rw [rawNodeFoldTerm,rawNodeFoldSub,he] at ev
    exact ev
  childEval:=by
    intro b hb k hk
    exact actualChildSelected e S hq o b hb k hk
  childValue:=by
    intro b hb k hk
    exact (actualOccurrenceChild e S hq o b hb k hk).witness.value

#print axioms actualFoldData
end NativeLongAsk.IterativeCollapseTerms

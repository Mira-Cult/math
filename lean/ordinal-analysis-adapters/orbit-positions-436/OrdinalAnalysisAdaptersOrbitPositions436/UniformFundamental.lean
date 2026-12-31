import OrdinalAnalysisAdaptersOrbitPositions436.UniformPrepend
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000
namespace NativeLongAsk.OrderSemantic.OrbitPosition
open OrdinalAnalysis

def uniformTagSequence {I:Index}(C:CoherentTags I)(a n:Nat):Nat:=
  if seedDomain C a=2 then limitValue C a n else a

theorem uniformTagSequenceComp {I:Index}(C:CoherentTags I)(U:UniformTags C):
    Computable₂ (uniformTagSequence C):=
  (ifComp (boolEqComp (U.seedComp.comp Computable.fst) (Computable.const 2))
    U.childrenComp Computable.fst).to₂.of_eq
      (fun p=>by rcases p with ⟨a,n⟩;by_cases h:seedDomain C a=2 <;>simp [uniformTagSequence,h])

theorem uniformTagSequenceExact {I:Index}(C:CoherentTags I)(a:(indexOrder I).Carrier)
    (h:tagLimit C a)(n:Nat):
    uniformTagSequence C a.val n=(tagSequence C a n).val:=by
  obtain ⟨f,h⟩:=h
  rw [tagSequenceValue C a n h]
  simp [uniformTagSequence,seedDomain,limitValue,h]

/-- Joint recursive realization of the actual neutral limit sequence,
with a total default on every nonlimit raw tag. -/
theorem collapseFundamentalJoint {I:Index}(C:CoherentTags I)(e:Encoding I)
    (S:ImmediateSuccessors C)(G:GreatestTag I)(U:UniformTags C)(R:RecursiveIndex I):
    ∃ f:Nat→Nat→Nat,Computable₂ f∧∀ a:(indexOrder (collapseIndex I)).Carrier,tagLimit (collapseCoherent C e S G) a→∀ n,
      f a.val n=((collapseFundamentalSequences C e S G).sequence a n).val :=
  ⟨uniformTagSequence (collapseCoherent C e S G),
   uniformTagSequenceComp _ (collapseUniformTags C e S G U R),
   fun a h n=>uniformTagSequenceExact _ a h n⟩

#print axioms collapseFundamentalJoint
end NativeLongAsk.OrderSemantic.OrbitPosition

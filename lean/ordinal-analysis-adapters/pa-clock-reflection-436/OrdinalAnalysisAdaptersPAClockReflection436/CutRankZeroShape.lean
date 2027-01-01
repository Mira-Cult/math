import OrdinalAnalysisAdaptersPAClockReflection436.MarkerCutBit
import OrdinalAnalysisAdaptersPAClockReflection436.SignedCutRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

theorem rawAtomOfZeroCut (a:M)(hv:at1 formHeightPR a≠Z)(hz:cutRank (rawPos a)=Z):F a=Z∨F a=O:=by
  by_cases h0:F a=Z
  · exact .inl h0
  by_cases h1:F a=O
  · exact .inr h1
  by_cases h3:F a=lit 3
  · have e:pairN (lit 3) (pairN (F (G a)) (G (G a)))=a:=by rw [←h3,decodePair,decodePair]
    have h:=cutRankImpBranches (F (G a)) (G (G a)) (by rw [e,validPos];exact hv)
    rw [e,hz] at h
    exact False.elim (noSuccZ _ h.2.2.1)
  by_cases h4:F a=lit 4
  · have e:pairN (lit 4) (G a)=a:=by rw [←h4,decodePair]
    have h:=cutRankNegBranch (G a) (by rw [e,validPos];exact hv)
    rw [e,hz] at h
    exact False.elim (noSuccZ _ h.2)
  by_cases h5:F a=lit 5
  · have e:pairN (lit 5) (pairN (F (G a)) (G (G a)))=a:=by rw [←h5,decodePair,decodePair]
    have h:=cutRankAllBranch (F (G a)) (G (G a)) Z (by rw [e,validPos];exact hv)
    rw [e,hz] at h
    exact False.elim (noSuccZ _ h.2)
  have bad:=formOther (F a) (G a) h0 h1 h3 h4 h5
  rw [decodePair] at bad
  exact False.elim (hv bad)

theorem cutRankZeroShape (A:M)(h:signedValid A)(hz:cutRank A=Z):
    SignedAtom A∨F A=lit 2∨F A=lit 3:=by
  rcases (signedValidExact A).mp h with ⟨sg,valid⟩|r|r
  · left
    refine ⟨sg,?_⟩
    have e:pairN (F A) (G A)=A:=decodePair _
    rcases sg with z|o
    · have e':pairN Z (G A)=A:=by rw [z] at e;exact e
      have hp:cutRank (rawPos (G A))=Z:=by unfold rawPos;rw [e'];exact hz
      exact rawAtomOfZeroCut _ valid hp
    · have e':pairN O (G A)=A:=by rw [o] at e;exact e
      have hn:cutRank (rawNeg (G A))=Z:=by unfold rawNeg;rw [e'];exact hz
      rw [cutRankNeg] at hn
      exact rawAtomOfZeroCut _ valid (by rw [cutRankPos,hn])
  · exact .inr (.inl r)
  · exact .inr (.inr r)
#print axioms cutRankZeroShape
end PALogic.Spec.PA.Signed.FalsePlan

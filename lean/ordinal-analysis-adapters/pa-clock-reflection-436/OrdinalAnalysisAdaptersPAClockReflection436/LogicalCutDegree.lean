import OrdinalAnalysisAdaptersPAClockReflection436.ReductionPadding
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.LiteralDiagonal.Model
open PALogic.Spec.PA.Signed
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
theorem predMono (a b:M)(le:a≤ₚb):P a≤ₚP b := by
  rcases casesZS a with z|⟨u,z⟩
  · rw [z,predZ];exact leZ _
  · rcases casesZS b with q|⟨v,q⟩
    · rw [z,q] at le;exact False.elim (noSuccZ _ le)
    · rw [z,q] at le ⊢
      rw [predS,predS]
      exact lePred le
theorem maxRight (a b:M)(h:a≤ₚb):normMax a b=b := by
  unfold normMax
  rcases ltOrEq h with lt|eq
  · rw [ite_eq_left lt]
  · rw [eq,ite_eq_right (notLT _)]
theorem maxLeft (a b:M)(h:b≤ₚa):normMax a b=a := by
  unfold normMax
  have no:¬ a<ₚb:=fun lt=>notLT a (leTrans lt h)
  rw [ite_eq_right no]
theorem maxMono (a b c d:M)(h:a≤ₚc)(k:b≤ₚd):normMax a b≤ₚnormMax c d := by
  have m: c≤ₚnormMax c d∧d≤ₚnormMax c d :=(normMaxLe _ _ _).mp (leR _)
  exact (normMaxLe _ _ _).mpr ⟨leTrans h m.1,leTrans k m.2⟩
theorem predMax (a b:M):P (normMax a b)=normMax (P a) (P b) := by
  rcases leOrLt a b with le|lt
  · rw [maxRight _ _ le,maxRight _ _ (predMono _ _ le)]
  · have le:b≤ₚa:=leTrans (leStep _) lt
    rw [maxLeft _ _ le,maxLeft _ _ (predMono _ _ le)]

theorem eliminateCutChildDegree (A l r:M):
    cutM (eliminateCutChild (logicalCutM A l r))=cutM (eliminate (logicalCutM A l r)) := by
  rw [eliminateCutChildOn,(logicalReduceFields _ _ _).2.2.1]
  unfold eliminate
  rw [(eliminateFields l).2.2.1,(eliminateFields r).2.2.1,(eliminateFields _).2.2.1,(logicalCutFields _ _ _).2.2.1,predMax,predMax]
theorem reduceDegreeCommute (A l r c:M)(h:cutM c≤ₚcutM r):
    cutM (logicalReduceM A l c)≤ₚcutM (logicalReduceM A l r) := by
  rw [(logicalReduceFields _ _ _).2.2.1,(logicalReduceFields _ _ _).2.2.1]
  exact maxMono _ _ _ _ (leR _) (maxMono _ _ _ _ (leR _) h)
theorem lowerToPred (x y:M)(h:x<ₚy):x≤ₚP y := by
  rcases casesZS y with z|⟨a,z⟩
  · rw [z] at h; exact False.elim (noSuccZ _ h)
  · rw [z,predS];rw [z] at h;exact lePred h
theorem lowerRuleDegree (A b l r:M)(h:lowerPair A b):
    cutRank b≤ₚcutM (logicalReduceM A l r) ∧
      cutRank (flipM b)≤ₚcutM (logicalReduceM A l r) := by
  rw [(logicalReduceFields _ _ _).2.2.1]
  have le:P (cutRank A)≤ₚnormMax (P (cutRank A)) (normMax (cutM l) (cutM r)):=
    ((normMaxLe _ _ _).mp (leR _)).1
  exact ⟨leTrans (lowerToPred _ _ h.2.2.1) le,leTrans (lowerToPred _ _ h.2.2.2) le⟩
#print axioms eliminateCutChildDegree
#print axioms reduceDegreeCommute
#print axioms lowerRuleDegree
end PALogic.Spec.PA.Signed.Preproof

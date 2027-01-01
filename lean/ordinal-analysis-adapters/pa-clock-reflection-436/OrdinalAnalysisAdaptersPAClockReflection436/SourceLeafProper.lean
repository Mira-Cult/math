import OrdinalAnalysisAdaptersPAClockReflection436.ProperSourceLeafFields
import OrdinalAnalysisAdaptersPAClockReflection436.ProperCoreGuard
import OrdinalAnalysisAdaptersPAClockReflection436.SignedCutRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.Preproof.SourceLeaf
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.Code.BoundedReceiptGuard Aperture.PRA.Packed.BoundedGuard
open Aperture.PRA.LiteralDiagonal.Model Aperture.PRA.LiteralDiagonal.StepDown.SmallRank
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]
attribute [local instance] Classical.propDecidable
local notation "oneOrd"=>consN (Z:M) Z

theorem checkedLeafProper (leaf:PR 1)(p:M)(tag7:at1 tag p=lit 7)(check:at1 leaf p=O)
    (v:validM (ordM p)=O)(large:lessM oneOrd (ordM p)=O)(a:accM p=Z∨accM p=O):
    properCore leaf p :=by
  apply (properCoreRoster _ _).mpr
  refine ⟨v,large,a,.inr (.inr (.inr (.inr (.inr (.inr ?_)))))⟩
  simp only [checkedLeafG,holdsM,oneBit]
  unfold at1 at *
  rw [constE,constE]
  exact ⟨tag7,check⟩

theorem rankLarge (m n:M)(h:m≠Z∨O<ₚn):lessM oneOrd (rank m n)=O:=by
  rcases casesZS m with z|⟨k,e⟩
  · rw [z,rankZero]
    have l:=h.resolve_left (fun e=>e z)
    have t:=Identity.finiteOrdinalStrict (O:M) n l
    rw [Identity.finiteOrdinalExact,Identity.finiteOrdinalExact,show (O:M)=S Z from rfl,copiesSucc,copiesZero] at t
    exact t
  · rw [e,rankSucc]
    exact headLower _ _ _ _ (lessZeroLeft _ (Equations.nz _))

theorem scaledRankLarge (m n:M)(h:m≠Z∨n≠Z):lessM oneOrd (scaledRank m n)=O:=by
  rw [scaledRankExact]
  apply rankLarge
  rcases h with hm|hn
  · exact .inl hm
  · right
    rcases casesZS n with z|⟨u,e⟩
    · exact False.elim (hn z)
    · rw [e,tripleSucc]
      exact leSucc (leSucc (leZ _))

theorem identityCountPositive (p:M)(h:Identity.identityAdmitted p):Identity.countM p≠Z:=by
  have hv:Identity.validIdentity p:=(Identity.identityAdmittedExact _).mp h
  have hp:at1 logicalSizePR (Identity.formM p)≠Z:=logicalSizePositive _ hv.1
  rw [Identity.countExact]
  split
  · exact Equations.nz _
  · intro z
    have e:at1 logicalSizePR (Identity.formM p)≤ₚZ:=z ▸ leParts _ _
    unfold LEq at e;rw [subZ] at e
    exact hp e

theorem identityRankLarge (s:M)(h:NormalizedIdentity.Valid s):lessM oneOrd (NormalizedIdentity.rankM s)=O:=by
  rcases NormalizedIdentity.casesValid s h with ⟨p,hp,rfl⟩|⟨p,i,hp,t,rfl⟩
  · rw [NormalizedIdentity.rankNormal]
    exact scaledRankLarge _ _ (.inr (identityCountPositive _ hp))
  · rw [NormalizedIdentity.rankPending,intermediate]
    apply rankLarge
    right
    have hl:Identity.identityAdmitted (Identity.nextM p i):=(Identity.identityStepAdmitted p i hp (by rw [t];exact Equations.nz _)).1
    have nz:=identityCountPositive _ hl
    rcases casesZS (Identity.countM (Identity.nextM p i)) with z|⟨u,e⟩
    · exact False.elim (nz z)
    · rw [e,tripleSucc];exact leSucc (leSucc (leZ _))

theorem frameRankLarge (s:M):lessM oneOrd (at1 frameRankPR s)=O :=by rw [frameRankExact];exact scaledRankLarge _ _ (.inl (Equations.nz _))

#print axioms checkedLeafProper
#print axioms identityRankLarge
#print axioms frameRankLarge
end PALogic.Spec.PA.Signed.Preproof.SourceLeaf

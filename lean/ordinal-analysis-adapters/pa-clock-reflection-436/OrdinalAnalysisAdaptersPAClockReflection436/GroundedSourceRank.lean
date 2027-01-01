import OrdinalAnalysisAdaptersPAClockReflection436.GroundedMPSourceTemplate
import OrdinalAnalysisAdaptersPAClockReflection436.MPSourceRank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.GroundedMP
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open Aperture.PRA.LiteralDiagonal.Model
open BeeperPA.Ordinal.Coding.Model OrdinalProperties.Goodstein.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable
open MP
private theorem small (n:Nat)(h:n≠0):(lit n:M)≠Z := by
  cases n with
  |zero=>contradiction
  |succ n=>exact Equations.nz _
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective a b e)
/-- Grounding changes arithmetic term codes, but preserves the logical size of every valid formula. Consequently the original MP ordinal program is unchanged. -/
theorem childHeightStrictGround (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):
    F (proofM (GroundedMP.firstChild s))<ₚF (proofM s) ∧ F (proofM (GroundedMP.secondChild s))<ₚF (proofM s) := by
  have hh:=acceptedMPMachine _ _ h tag
  dsimp only at hh
  have em:=hh.2.2.2.2.2.1
  rw [GroundedMP.firstChildExact,GroundedMP.secondChildExact]
  rw [(frameFields _ _ _ _).1,(frameFields _ _ _ _).1,em]
  unfold mmax
  split
  · rename_i lt
    exact ⟨leTrans lt (leStep _),leR _⟩
  · rename_i le
    exact ⟨leR _,leSucc ((leOrLt _ _).resolve_right le)⟩

theorem groundPSize (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):
    at1 logicalSizePR (GroundedMP.pRaw s)=at1 logicalSizePR (MP.pRaw s):=by
  have read:=acceptedMPMachine _ _ h tag
  dsimp only at read
  rw [GroundedMP.pRawExact, MP.pRawExact]
  exact groundRangeSize _ _ ((vFormIff _).mp read.1).2 _
theorem groundQSize (s:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):
    at1 logicalSizePR (GroundedMP.qRaw s)=at1 logicalSizePR (MP.qRaw s):=by
  have read:=acceptedMPMachine _ _ h tag
  dsimp only at read
  rw [GroundedMP.qRawExact, MP.qRawExact]
  exact groundRangeSize _ _ ((vFormIff _).mp read.2.1).2 _
theorem countBoundLeft (s w:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):Identity.countM (Identity.nodeM Z (pRaw s) w Z)<ₚconjCount s := by
  obtain ⟨a,b,c,d⟩:=Identity.nodeFields (Z:M) (pRaw s) w Z
  rw [Identity.countExact,a,b,ite_eq_left (show (Z:M)=Z from rfl)]
  unfold conjCount twice
  rw [←groundPSize s h tag,←groundQSize s h tag]
  apply leSucc
  apply leSucc
  exact leTrans (leAddRight (leParts (at1 logicalSizePR (pRaw s)) (at1 logicalSizePR (qRaw s))) (at1 logicalSizePR (pRaw s))) (leAddLeft _ (leParts _ _))
theorem countBoundRight (s w:M)(h:VProof (proofM s) (formM s))(tag:F (G (proofM s))=Z):Identity.countM (Identity.nodeM Z (qRaw s) w Z)<ₚconjCount s := by
  obtain ⟨a,b,c,d⟩:=Identity.nodeFields (Z:M) (qRaw s) w Z
  rw [Identity.countExact,a,b,ite_eq_left (show (Z:M)=Z from rfl)]
  unfold conjCount twice
  rw [←groundPSize s h tag,←groundQSize s h tag]
  apply leSucc
  apply leSucc
  exact leTrans (leAddRight (leParts' (at1 logicalSizePR (pRaw s)) (at1 logicalSizePR (qRaw s))) (at1 logicalSizePR (qRaw s))) (leAddLeft _ (leParts' _ _))
/-- Genuine strict CNF descent on all three MP decomposition modes.
At source/identity handoff the receiving own executor determines the next rule. -/
theorem sourceOrdinalStep (p i:M)(h:Valid p)(live:modeM p=Z∨modeM p=lit 1∨modeM p=lit 2):
    Valid (nextM p i)∧lessM (ordM (nextM p i)) (ordM p)=O := by
  refine ⟨sourceNextValid p i h,?_⟩
  cases h with
  |stage0 s h tag=>
    rw [nextExact,show modeM (pairN Z s)=Z from fstPair _ _,show payloadM (pairN Z s)=s from sndPair _ _,ite_eq_left (show (Z:M)=Z from rfl),rootLabel]
    by_cases z:i=Z
    · rw [ite_eq_left z, sourceLabel];unfold sourceOrd
      apply omegaRankStrict
      exact leTrans (twiceHeight _ _ (childHeightStrictGround s h tag).1) (leStep _)
    · rw [ite_eq_right z,pendingLabel];unfold pendingOrd sourceOrd
      exact omegaRankStrict _ _ (leR _)
  |stage1 s h tag=>
    rw [nextExact,show modeM (pairN O s)=O from fstPair _ _,show payloadM (pairN O s)=s from sndPair _ _,ite_eq_right (show (O:M)≠Z from Equations.nz _),ite_eq_left (show (O:M)=lit 1 from rfl)]
    have root:ordM (pairN O s)=pendingOrd s:=pendingLabel s
    rw [root]
    by_cases z:i=Z
    · rw [ite_eq_left z,sourceLabel];unfold pendingOrd sourceOrd
      exact omegaRankStrict _ _ (twiceHeight _ _ (childHeightStrictGround s h tag).2)
    · rw [ite_eq_right z,conjLabel];unfold pendingOrd
      apply finiteBelowOmegaRank
      have nz:= (proofRead h).1
      intro e
      have zero: F (proofM s)≤ₚZ:=e ▸ leParts (F (proofM s)) (F (proofM s))
      have eq:F (proofM s)=Z:=by unfold LEq at zero;rw [subZ] at zero;exact zero
      exact nz eq
  |stage2 s h tag=>
    rw [nextExact,show modeM (pairN (lit 2:M) s)=lit 2 from fstPair _ _,show payloadM (pairN (lit 2:M) s)=s from sndPair _ _,ite_eq_right (small 2 (by decide)),ite_eq_right (litNe 2 1 (by decide)),ite_eq_left rfl,conjLabel]
    by_cases z:i=Z
    · rw [ite_eq_left z,identityLabel,Identity.ordinalExact];exact Identity.finiteOrdinalStrict _ _ (countBoundLeft _ _ h tag)
    · rw [ite_eq_right z,identityLabel,Identity.ordinalExact];exact Identity.finiteOrdinalStrict _ _ (countBoundRight _ _ h tag)
  |source s h=>
    rw [show modeM (pairN (lit 3:M) s)=lit 3 from fstPair _ _] at live
    rcases live with a|a|a
    · exact False.elim (small 3 (by decide) a)
    · exact False.elim (litNe 3 1 (by decide) a)
    · exact False.elim (litNe 3 2 (by decide) a)
  |identity p h=>
    rw [show modeM (pairN (lit 4:M) p)=lit 4 from fstPair _ _] at live
    rcases live with a|a|a
    · exact False.elim (small 4 (by decide) a)
    · exact False.elim (litNe 4 1 (by decide) a)
    · exact False.elim (litNe 4 2 (by decide) a)
#print axioms sourceOrdinalStep
#print axioms omegaRankStrict
#print axioms childHeightStrictGround
#print axioms ordExact
#print axioms twiceHeight
end PALogic.Spec.PA.Signed.GroundedMP

import OrdinalAnalysisAdaptersPAClockReflection436.SelectedBranchLaw
import OrdinalAnalysisAdaptersPAClockReflection436.CutRankZeroShape
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Preproof
open PALogic.Spec.PA.Signed.Preproof (power3)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
private theorem litNe (a b:Nat)(h:a≠b):(lit a:M)≠lit b:=fun e=>h (litInjective _ _ e)

theorem coveredLiteralTruthImpossible (f n w k a:M)(hc:Covered (pairN f n) w k a)(ht:literalTruth a):False:=by
  rcases (literalTruthRead a).mp ht with mem|⟨_,_,hat,pol⟩
  · exact coveredNoMember _ _ _ _ _ hc mem
  · by_cases t:Identity.atomTruth (G a) Z
    · rw [ite_eq_left t] at pol
      exact coveredTrueAtomImpossible _ _ _ _ _ hc ⟨.inl pol,hat⟩ (.inl ⟨pol,t⟩)
    · rw [ite_eq_right t] at pol
      exact coveredTrueAtomImpossible _ _ _ _ _ hc ⟨.inr pol,hat⟩ (.inr ⟨pol,t⟩)
theorem terminalCoverageImpossible (f n w k p r:M)
    (cover:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O)
    (h:terminalGood p r):False:=by
  rcases h with ⟨ha,ht⟩|⟨ha,ht⟩
  · exact coveredLiteralTruthImpossible _ _ _ _ _ ((coverageExact _ _ _ _).mp cover _ ha) ht
  · exact coveredLiteralTruthImpossible _ _ _ _ _ ((coverageExact _ _ _ _).mp cover _ ha) ht
theorem ruleShapeNZ (f n w k p j r:M)(cover:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O)
    (h:ruleShape p j r):rtag r≠Z:=by
  intro z
  unfold ruleShape at h;rw [ite_eq_left z] at h
  exact terminalCoverageImpossible _ _ _ _ _ _ cover h

theorem ruleShapeTags (p j r:M)(h:ruleShape p j r)(nz:rtag r≠Z):
    LogicalTag (rtag r)∨rtag r=lit 6∨rtag r=lit 7:=by
  by_cases h7:rtag r=lit 7
  · exact .inr (.inr h7)
  by_cases h6:rtag r=lit 6
  · exact .inr (.inl h6)
  left
  unfold ruleShape at h
  rw [ite_eq_right nz,ite_eq_right h7,ite_eq_right h6] at h
  unfold LogicalTag
  by_cases h1:rtag r=O
  · exact .inl h1
  by_cases h2:rtag r=lit 2
  · exact .inr (.inl h2)
  by_cases h3:rtag r=lit 3
  · exact .inr (.inr (.inl h3))
  by_cases h4:rtag r=lit 4
  · exact .inr (.inr (.inr (.inl h4)))
  by_cases h5:rtag r=lit 5
  · exact .inr (.inr (.inr (.inr h5)))
  rw [ite_eq_right h1,ite_eq_right h2,ite_eq_right h3,ite_eq_right h4,ite_eq_right h5] at h
  exact False.elim h.2

theorem selectedFiniteReplyBit (L:CoreLeafOps)(f n p w k:M)
    (cover:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O)
    (shape:ruleShape p Z (sourceView0 L p))(notU:rtag (sourceView0 L p)≠lit 3):
    Bit (selectedReply L (pairN f n) p w k):=by
  rw [selectedReplyExact]
  by_cases h1:rtag (sourceView0 L p)=lit 1
  · rw [ite_eq_left h1]
    have h:=logicalMarkerInfo L f n p w k cover shape (.inl h1)
    exact goalConjChoiceBit _ _ _ _ h.2.1 (h.2.2.2.1.trans h1)
  · rw [ite_eq_right h1,ite_eq_right notU]
    by_cases h4:rtag (sourceView0 L p)=lit 4
    · rw [ite_eq_left h4];exact .inr rfl
    · rw [ite_eq_right h4]
      by_cases h6:rtag (sourceView0 L p)=lit 6
      · rw [ite_eq_left h6];exact cutChoiceBit _
      · rw [ite_eq_right h6];exact .inl rfl
theorem selectedFiniteReplyLe (L:CoreLeafOps)(f n p w k:M)
    (cover:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O)
    (shape:ruleShape p Z (sourceView0 L p))(notU:rtag (sourceView0 L p)≠lit 3)(k4:lit 4≤ₚk):
    selectedReply L (pairN f n) p w k≤ₚk:=by
  rcases selectedFiniteReplyBit L f n p w k cover shape notU with h|h
  · rw [h];exact leZ _
  · rw [h];exact leTrans (show (O:M)≤ₚlit 4 from leSucc (leZ _)) k4
theorem selectedReplyBudget (L:CoreLeafOps)(f n p w k B c:M)
    (cover:at2 coveragePR (endM p) (candidateKey (pairN f n) w k (endM p))=O)
    (shape:ruleShape p Z (sourceView0 L p))(k4:lit 4≤ₚk)
    (B4:lit 4≤ₚB)(weight:lit (formWeight goalGraph)≤ₚB)(ready:markerReserve B k≤ₚc):
    let j:=selectedReply L (pairN f n) p w k
    j≤ₚc∧power3 (S j)≤ₚc∧timesM (lit 12) (S (j⊕ₚB))≤ₚc:=by
  dsimp only
  by_cases h3:rtag (sourceView0 L p)=lit 3
  · have hi:=logicalMarkerInfo L f n p w k cover shape (.inr (.inr (.inl h3)))
    rw [selectedReplyExact,h3,ite_eq_right (litNe 3 1 (by decide)),ite_eq_left rfl]
    exact goalMarkQueryReady _ _ _ _ _ _ hi.2.1 (hi.2.2.2.1.trans h3) weight B4 ready
  · exact resourceChoiceReady _ _ _ _ (selectedFiniteReplyLe _ _ _ _ _ _ cover shape h3 k4) B4 ready

#print axioms terminalCoverageImpossible
#print axioms selectedReplyBudget
end PALogic.Spec.PA.Signed.FalsePlan

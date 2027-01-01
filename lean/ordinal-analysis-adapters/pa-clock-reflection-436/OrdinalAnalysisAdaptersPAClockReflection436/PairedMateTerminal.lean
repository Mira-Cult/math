import OrdinalAnalysisAdaptersPAClockReflection436.PairedMateReduction
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formSubPR termSubPR formHeightPR termHeightPR principalPR
/-- Actual terminal state with its original common source-substitution
witness selects a true arithmetic literal already in the retained
sequent. A terminal state can only occur at phase zero. -/
theorem mateTerminal (d:MateData M)(p i e:M)(h:d.Realizes p)(stop:F (pairRule p i)=Z):
    phM p=Z∧(F (plusM p)=Z∨F (plusM p)=O)∧member (pairTrueLiteral p e) (seqM p)∧
    ((pairTrueLiteral p e=rawPos (plusM p)∧atomTruth (plusM p) e)∨
      (pairTrueLiteral p e=rawNeg (minusM p)∧¬atomTruth (minusM p) e)):=by
  let a:=F (G d.body);let b:=G (G d.body)
  have eq:pairN (F d.body) (G d.body)=d.body:=decodePair _
  have eq2:pairN a b=G d.body:=decodePair _
  have atom (tag:Nat)(ht:tag=0∨tag=1)(eb:d.body=pairN (lit tag) (pairN a b)):
      phM p=Z∧(F (plusM p)=Z∨F (plusM p)=O)∧member (pairTrueLiteral p e) (seqM p)∧
      ((pairTrueLiteral p e=rawPos (plusM p)∧atomTruth (plusM p) e)∨
      (pairTrueLiteral p e=rawNeg (minusM p)∧¬atomTruth (minusM p) e)):=by
    have hp0:plusM p=pairN (lit tag) (pairN (at2 termSubPR a (pairN d.name d.termPos)) (at2 termSubPR b (pairN d.name d.termPos))):=by rw [h.2.1,MateData.pos,substN,eb,subAtom tag _ _ _ ht]
    have ph:phM p=Z:=by
      rcases h.2.2.2.2.2.1 with hz|ho
      · exact hz
      · have nz: F (principalM (rawPos (plusM p)) (replyM p))≠Z:=(h.2.2.2.2.2.2 ho).1
        rw [hp0,principalPosLiteral] at nz
        · exact False.elim (nz fstZ)
        all_goals rw [fstPair];intro er;have tr:=litInjective tag _ er;rcases ht with h|h <;> omega
    have same:atomTruth (plusM p) e↔atomTruth (minusM p) e:=by
      rw [h.2.1,h.2.2.1];exact mateAtomTruth d h.1 tag a b e ht eb
    have ha:F (plusM p)=Z∨F (plusM p)=O:=by
      rw [hp0,fstPair];rcases ht with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl
    exact ⟨ph,ha,pairedLeaf p e h.2.2.2 same⟩
  by_cases h0:F d.body=Z
  · apply atom 0 (.inl rfl)
    rw [eq2,show (lit 0:M)=Z from rfl,←h0,eq]
  by_cases h1:F d.body=O
  · apply atom 1 (.inr rfl)
    rw [eq2,show (lit 1:M)=O from rfl,←h1,eq]
  by_cases h3:F d.body=lit 3
  · have eb:d.body=impN a b:=by unfold impN;rw [eq2,←h3,eq]
    obtain ⟨ps,ns⟩:=mateImp d a b eb
    rcases h.2.2.2.2.2.1 with hz|ho
    · rw [pairRulePos p i hz,h.2.1,ps,principalImpPos,pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
    · rw [pairRuleNeg p i ho,h.2.2.1,ns,principalImpNeg,pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
  by_cases h4:F d.body=lit 4
  · have eb:d.body=negN (G d.body):=by unfold negN;rw [←h4,eq]
    obtain ⟨ps,ns⟩:=mateNeg d (G d.body) eb
    rcases h.2.2.2.2.2.1 with hz|ho
    · rw [pairRulePos p i hz,h.2.1,ps,principalNegPos,pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
    · rw [pairRuleNeg p i ho,h.2.2.1,ns,principalNegNeg,pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
  by_cases h5:F d.body=lit 5
  · have eb:d.body=allN a b:=by unfold allN;rw [eq2,←h5,eq]
    obtain ⟨ps,ns⟩:=mateAll d a b eb
    rcases h.2.2.2.2.2.1 with hz|ho
    · rw [pairRulePos p i hz,h.2.1,ps,principalAllPos,pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
    · rw [pairRuleNeg p i ho,h.2.2.1,ns,principalAllNeg,pv,fstPair] at stop
      exact False.elim (Equations.nz _ stop)
  have invalid:=formOther (F d.body) (G d.body) h0 h1 h3 h4 h5
  rw [eq] at invalid;exact False.elim (h.1.1 invalid)

/-- Unified local property of actual paired code, any branch input:
terminal true literal or strict descent to another admitted mate state.
No proof search or independent truth oracle occurs in the runtime. -/
theorem mateReduction (d:MateData M)(p i e:M)(h:d.Realizes p):
    (F (pairRule p i)=Z∧member (pairTrueLiteral p e) (seqM p)∧
      ((pairTrueLiteral p e=rawPos (plusM p)∧atomTruth (plusM p) e)∨
      (pairTrueLiteral p e=rawNeg (minusM p)∧¬atomTruth (minusM p) e)))∨
    (F (pairRule p i)≠Z∧∃ w:MateData M,w.Realizes (pairNext p i)∧pairCount (pairNext p i)<ₚpairCount p):=by
  by_cases H:F (pairRule p i)=Z
  · exact .inl ⟨H,(mateTerminal d p i e h H).2.2⟩
  · refine .inr ⟨H,?_⟩
    rcases h.2.2.2.2.2.1 with hz|ho
    · exact ⟨d,matePositive d p i h hz H⟩
    · exact ⟨mateUpdate d p i,mateNegative d p i h ho H⟩
#print axioms mateTerminal
#print axioms mateReduction
end PALogic.Spec.PA.Signed.PairedIdentity

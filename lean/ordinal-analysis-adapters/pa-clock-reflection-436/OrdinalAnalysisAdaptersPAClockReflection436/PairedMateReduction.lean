import OrdinalAnalysisAdaptersPAClockReflection436.PairedMateCode
import OrdinalAnalysisAdaptersPAClockReflection436.PairedIdentitySteps
import OrdinalAnalysisAdaptersPAClockReflection436.SignedAtomic
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.PairedIdentity
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
attribute [local irreducible] formSubPR termSubPR formHeightPR termHeightPR logicalSizePR principalPR

/-- A proof-side witness for the exact two-code execution state. The
runtime depends only on the concrete paired state, not on choosing
this witness by proof search. -/
def MateData.Realizes (d:MateData M)(p:M):Prop:=d.Valid∧plusM p=d.pos∧minusM p=d.neg∧sequentValid p

theorem mateRealizesExact (d:MateData M)(p:M):d.RealizesQF p↔d.Realizes p:=by unfold MateData.RealizesQF MateData.Realizes;rw [mateValidExact]

theorem mateStart (d:MateData M)(h:d.Valid)(w:M)(hp:member (rawPos d.pos) w)(hn:member (rawNeg d.neg) w):
    d.Realizes (pairNodeM Z d.pos d.neg w Z):=by
  obtain ⟨_,ap,bn,_,_⟩:=pairNodeFields (Z:M) d.pos d.neg w Z
  exact ⟨h,ap,bn,startSequent _ _ _ hp hn⟩

theorem matePositive (d:MateData M)(p i:M)(h:d.Realizes p)(ph:phM p=Z)(nz:F (pairRule p i)≠Z):
    d.Realizes (pairNext p i)∧pairCount (pairNext p i)<ₚpairCount p:=by
  have en:=pairNextPos p i ph nz
  obtain ⟨_,ap,bn,_,_⟩:=pairNodeFields (O:M) (plusM p) (minusM p) (consN (F (G (pairRule p i))) (if F (pairRule p i)=lit 2 then consN (G (G (pairRule p i))) (seqM p) else seqM p)) i
  exact ⟨⟨h.1,en.symm ▸ (ap.trans h.2.1),en.symm ▸ (bn.trans h.2.2.1),positiveSequent p i h.2.2.2 ph nz⟩,pairCountPositive p i ph nz⟩

theorem mateNegativeNode (d e:MateData M)(p i w:M)(h:d.Realizes p)(hv:e.Valid)
    (he:pairNext p i=pairNodeM Z e.pos e.neg w Z)(hs:sequentValid (pairNext p i))
    (ph:phM p=O)(desc:at1 logicalSizePR e.body<ₚat1 logicalSizePR d.body):
    e.Realizes (pairNext p i)∧pairCount (pairNext p i)<ₚpairCount p:=by
  obtain ⟨pp,ap,bn,_,_⟩:=pairNodeFields (Z:M) e.pos e.neg w Z
  refine ⟨⟨hv,he.symm ▸ ap,he.symm ▸ bn,hs⟩,?_⟩
  apply pairCountNegative p (pairNext p i) ph (he.symm ▸ pp)
  rw [he,ap,h.2.1,e.sizePos hv,d.sizePos h.1]
  exact desc

/-- Every nonterminal negative step has an explicit new mate witness
and strictly smaller actual numerical logical counter. This proves
synchronization for arbitrary closed equal-value terms, including
quantifiers whose binding names differ from or shadow the substituted
name. -/

theorem mateNegative (d:MateData M)(p i:M)(h:d.Realizes p)(ph:phM p=O)(nz:F (pairRule p i)≠Z):
    (mateUpdate d p i).Realizes (pairNext p i)∧pairCount (pairNext p i)<ₚpairCount p:=by
  let a:=F (G d.body);let b:=G (G d.body)
  have eq:pairN (F d.body) (G d.body)=d.body:=decodePair _
  have eq2:pairN a b=G d.body:=decodePair _
  by_cases h0:F d.body=Z
  · have eb:d.body=pairN (lit 0) (pairN a b):=by rw [eq2,show (lit 0:M)=Z from rfl,←h0,eq]
    have hn:minusM p=pairN (lit 0) (pairN (at2 termSubPR a (pairN d.name d.termNeg)) (at2 termSubPR b (pairN d.name d.termNeg))):=by rw [h.2.2.1,MateData.neg,substN,eb,subAtom 0 _ _ _ (.inl rfl)]
    rw [pairRuleNeg p i ph,hn] at nz
    rw [principalNegLiteral] at nz
    · exact False.elim (nz fstZ)
    all_goals rw [fstPair];intro e;have t:=litInjective 0 _ e;contradiction
  by_cases h1:F d.body=O
  · have eb:d.body=pairN (lit 1) (pairN a b):=by rw [eq2,show (lit 1:M)=O from rfl,←h1,eq]
    have hn:minusM p=pairN (lit 1) (pairN (at2 termSubPR a (pairN d.name d.termNeg)) (at2 termSubPR b (pairN d.name d.termNeg))):=by rw [h.2.2.1,MateData.neg,substN,eb,subAtom 1 _ _ _ (.inr rfl)]
    rw [pairRuleNeg p i ph,hn] at nz
    rw [principalNegLiteral] at nz
    · exact False.elim (nz fstZ)
    all_goals rw [fstPair];intro e;have t:=litInjective 1 _ e;contradiction
  by_cases h3:F d.body=lit 3
  · have eb:d.body=impN a b:=by unfold impN;rw [eq2,←h3,eq]
    have hv:at1 formHeightPR (impN a b)≠Z:=by rw [←eb];exact h.1.1
    obtain ⟨ha,hb,ra,rb⟩:=impBranchValidRank a b hv
    obtain ⟨ps,ns⟩:=mateImp d a b eb
    obtain ⟨next,hs⟩:=pairedImpStep p i _ _ _ _ h.2.2.2 ph (h.2.1.trans ps) (h.2.2.1.trans ns)
    by_cases hi:i=Z
    · rw [ite_eq_left hi] at next
      let e:=(d.withBody a).swap
      have hv:= (d.withBody a).swapValid (d.withBodyValid h.1 a ha)
      have upd:mateUpdate d p i=e:=by rw [mateUpdateRead,ite_eq_right (show phM p≠Z from by rw [ph];exact Equations.nz _),ite_eq_left h3,ite_eq_left hi]
      rw [upd];apply mateNegativeNode d e p i _ h hv next hs ph
      rw [eb];exact ra
    · rw [ite_eq_right hi] at next
      let e:=d.withBody b
      have upd:mateUpdate d p i=e:=by rw [mateUpdateRead,ite_eq_right (show phM p≠Z from by rw [ph];exact Equations.nz _),ite_eq_left h3,ite_eq_right hi]
      rw [upd];apply mateNegativeNode d e p i _ h (d.withBodyValid h.1 b hb) next hs ph
      rw [eb];exact rb
  by_cases h4:F d.body=lit 4
  · let a0:=G d.body
    have eb:d.body=negN a0:=by unfold negN a0;rw [←h4,eq]
    have hv0:at1 formHeightPR (negN a0)≠Z:=by rw [←eb];exact h.1.1
    obtain ⟨ha,ra⟩:=negBranchValidRank a0 hv0
    obtain ⟨ps,ns⟩:=mateNeg d a0 eb
    obtain ⟨next,hs⟩:=pairedNegStep p i _ _ h.2.2.2 ph (h.2.1.trans ps) (h.2.2.1.trans ns)
    let e:=(d.withBody a0).swap
    have hv:=(d.withBody a0).swapValid (d.withBodyValid h.1 _ ha)
    have upd:mateUpdate d p i=e:=by rw [mateUpdateRead,ite_eq_right (show phM p≠Z from by rw [ph];exact Equations.nz _),ite_eq_right h3,ite_eq_left h4]
    rw [upd];apply mateNegativeNode d e p i _ h hv next hs ph
    change at1 logicalSizePR a0<ₚat1 logicalSizePR d.body
    rw [eb];exact ra
  by_cases h5:F d.body=lit 5
  · have eb:d.body=allN a b:=by unfold allN;rw [eq2,←h5,eq]
    obtain ⟨ps,ns⟩:=mateAll d a b eb
    obtain ⟨next,hs⟩:=pairedAllStep p i a _ _ h.2.2.2 ph (h.2.1.trans ps) (h.2.2.1.trans ns)
    obtain ⟨cp,cn⟩:=mateAllChild d h.1 a b (replyM p) eb
    rw [cp,cn] at next
    let e:=d.quantChild a b (replyM p)
    have hv:=quantChildValid d h.1 a b (replyM p) eb
    have upd:mateUpdate d p i=e:=by rw [mateUpdateRead,ite_eq_right (show phM p≠Z from by rw [ph];exact Equations.nz _),ite_eq_right h3,ite_eq_right h4,ite_eq_left h5]
    rw [upd];apply mateNegativeNode d e p i _ h hv next hs ph
    have hv0:at1 formHeightPR (allN a b)≠Z:=by rw [←eb];exact h.1.1
    have hl:=allBranchValidRank a b (replyM p) hv0
    unfold e MateData.quantChild
    by_cases eq:d.name=a
    · rw [ite_eq_left eq];change at1 logicalSizePR b<ₚat1 logicalSizePR d.body
      have vb:at1 formHeightPR b≠Z:=by have hq:=h.1.1;rw [eb,formAll] at hq;exact (uPos _).mp hq
      rw [eb]
      have hlt:=hl.2
      unfold instRaw at hlt
      rw [logicalSizeSub _ _ _ vb] at hlt
      exact hlt
    · rw [ite_eq_right eq];change at1 logicalSizePR (instRaw a b (replyM p))<ₚat1 logicalSizePR d.body
      rw [eb];exact hl.2
  have ho:=formOther (F d.body) (G d.body) h0 h1 h3 h4 h5
  rw [eq] at ho
  exact False.elim (h.1.1 ho)
#print axioms matePositive
#print axioms mateNegative
end PALogic.Spec.PA.Signed.PairedIdentity
